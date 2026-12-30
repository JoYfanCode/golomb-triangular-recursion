import Boundary.SignalBound

/-!
The rule uses only the ordered list of inputs. At a recognized residue
it chooses an endpoint of their range, or rounds inward by at most 15.
Outside the range of interest the clipping still ensures internality.
-/
namespace Boundary
namespace Signal
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def leftCell : Fin 178 := ⟨0,by decide⟩
def inspect (x : Input) (k : Nat) := col x ⟨k%16,by omega⟩

def bot (x : Input) : Nat → Nat
 | 0 => min (x leftCell) (x endCell)
 | k+1 => min (bot x k) (inspect x k)

def top (x : Input) : Nat → Nat
 | 0 => max (x leftCell) (x endCell)
 | k+1 => max (top x k) (inspect x k)

def pick (p b t : Nat) :=
  if p<4 ∨ 16≤p then (if p%2=0 then t else b)
  else if p%2=0 then max b (t-((t+16-tag p)%16))
  else min t (b+((tag p+16-b%16)%16))

def out (p : Nat) (x : Input) := pick p (bot x 16+1) (top x 16+1)
noncomputable def rule (x : Input) := out (decode x) x - 1

variable {b t p r : Nat} {x : Input}

theorem bounds (h : b≤t) : b≤pick p b t ∧ pick p b t≤t := by
  unfold pick
  split <;> split <;> omega

theorem limits (x : Input) (k l u : Nat) (h : ∀ i, l≤x i ∧ x i≤u) :
    l≤bot x k ∧ bot x k≤top x k ∧ top x k≤u := by
  induction k with
  | zero =>
    have := h leftCell
    have := h endCell
    rw [bot,top];omega
  | succ k ih =>
    have a : l≤inspect x k ∧ inspect x k≤u := h _
    rw [bot,top];omega

theorem includes (x : Input) (k : Nat) (i : Cell) (v : i.val<k) :
    bot x k≤col x i ∧ col x i≤top x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bot,top]
    by_cases b : i.val=k
    · have h : inspect x k=col x i := by
        unfold inspect
        congr 1
        exact Fin.ext ((Nat.mod_eq_of_lt (by omega : k<16)).trans b.symm)
      omega
    have := ih (by omega)
    omega

theorem inside (p : Nat) (_h : 1≤b) (l : ∀ i, b≤x i ∧ x i≤t) :
    b+1≤out p x ∧ out p x≤t+1 := by
  have v := limits x 16 b t l
  have := bounds (p:=p) (b:=bot x 16+1) (t:=top x 16+1) (by omega)
  unfold out;omega

theorem internal : Internal rule := by
  intro x l u p b
  have := inside (decode x) p b
  unfold rule
  omega

theorem run {a : Nat → Nat} (law : Solution rule a) {n : Nat} (b : 178<n) :
    a n=out (decode (row 178 a n)) (row 178 a n) := by
  have := (law.bounds internal n (by omega)).1
  have h := law.update n b
  have z (i : Fin 178) : 1≤row 178 a n i ∧ row 178 a n i ≤ n :=
    ⟨(law.bounds internal _ (law.legal n b i).1).1,
      Nat.le_trans (law.bounds internal _ (law.legal n b i).1).2
        (Nat.le_of_lt (law.legal n b i).2)⟩
  have := inside (decode (row 178 a n)) (by decide : 1≤1) z
  unfold rule at h
  omega

theorem any_high (l : p<16) (e : p%2=0) (room : b+15≤t) :
    t≤pick p b t+15 ∧ (p<4 → pick p b t=t) ∧
    (4≤p → pick p b t%16=tag p) := by
  unfold pick
  simp only [if_pos e]
  have z : 4≤p → tag p<16 := alphabet ⟨p,l⟩
  split
  · omega
  next v =>
    have y := z (by omega)
    rw [Nat.max_eq_right (by omega)]
    omega

theorem any_low (l : p<16) (e : p%2=1) (room : b+15≤t) :
    pick p b t≤b+15 ∧ (p<4 → pick p b t=b) ∧
    (4≤p → pick p b t%16=tag p) := by
  unfold pick
  simp only [if_neg (show p%2≠0 by omega)]
  have z : 4≤p → tag p<16 := alphabet ⟨p,l⟩
  split
  · omega
  next v =>
    have y := z (by omega)
    rw [Nat.min_eq_right (by omega)]
    omega

theorem from_high (e : r%2=0) (h : High r t) (u : b*b≤r+400) :
    Track r (pick (r%16) b t) := by
  have w : b≤t-26 := sq_le (by have := h.2;omega)
  have f := any_high (t:=t) (b:=b) (p:=r%16) (by omega) (by omega)
    (by have := h.1;omega)
  refine ⟨f.2.2,fun _ => ⟨high_mono h (by omega),?_⟩,by omega,by omega⟩
  intro l
  rw [f.2.1 l]
  exact h

theorem from_low (e : r%2=1) (h : Low r b) (u : r+400≤t*t) :
    Track r (pick (r%16) b t) := by
  have w : b+16≤t := sq_le (Nat.le_trans h u)
  have f := any_low (t:=t) (b:=b) (p:=r%16) (by omega) (by omega) (by omega)
  refine ⟨f.2.2,by omega,?_,?_⟩
  · intro _
    have z : pick (r%16) b t +1 ≤ b+16 := by omega
    exact Nat.le_trans (Nat.mul_le_mul z z) h
  intro _ l
  rw [f.2.1 l]
  exact h

#print axioms internal
#print axioms run
#print axioms from_high
#print axioms from_low
end Signal
end Boundary
