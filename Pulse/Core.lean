import Init

/-!
One prescribed value in Golomb's triangular recursion. Index 0 is
irrelevant, and the legal-address condition is checked even at the
exceptional step. The usual value there can be compared explicitly.
-/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

def tri : Nat → Nat
 | 0 => 0
 | i+1 => tri i + i+1

theorem tri_ge (i : Nat) : i ≤ tri i := by
  cases i <;> rw [tri] <;> omega

theorem tri_mono (h : i≤j) : tri i≤tri j := by
  induction j with
  | zero => have : i=0 := by omega
            rw [this];omega
  | succ j ih =>
    by_cases v : i≤j
    · have := ih v
      rw [tri];omega
    rw [show i=j+1 by omega];omega

theorem twice (i : Nat) : 2*tri i=i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tri, Nat.succ_mul i (i+1+1), Nat.mul_succ i (i+1)];omega

def next (a : Nat → Nat) (i : Nat) := a (i-a (i-1))+1

structure Law (a : Nat → Nat) (p z : Nat) : Prop where
  start : a 1=1
  bound : ∀ i, 1≤i → 1≤a i ∧ a i≤i
  at_p : a p=z
  step : ∀ n, 2≤n → n≠p → a n=next a n

def seq (p z n : Nat) : Nat :=
  if n≤1 then 1 else if n=p then z else
  next (fun i => if _h : i<n then seq p z i else 1) n
termination_by n

theorem propagates (valid : 1≤z) (l : 2≤n) (e : n≠p) :
    seq p z n=next (seq p z) n := by
  have pos (i : Nat) : 1≤seq p z i := by
    rw [seq]; unfold next; split <;> try omega
    split <;> omega
  have b := pos (n-1)
  conv => lhs;rw [seq,if_neg (by omega),if_neg e]
  simp only [next,dif_pos (show n-1<n by omega),dif_pos (show n-seq p z (n-1)<n by omega)]

theorem canonical (l : 2≤p) (v : 1≤z) (u : z≤p) : Law (seq p z) p z := by
  refine ⟨by rw [seq,if_pos (by decide)],?_,by rw [seq,if_neg (by omega),if_pos rfl],
    fun _ x y => propagates v x y⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro pos
    by_cases sm : i≤1
    · rw [seq,if_pos sm];omega
    by_cases atp : i=p
    · rw [seq,if_neg sm,if_pos atp];omega
    have := ih (i-1) (by omega) (by omega)
    have t := ih (i-seq p z (i-1)) (by omega) (by omega)
    rw [propagates v (by omega) atp,next]
    omega

theorem Law.address (g : Law a p z) (n : Nat) (l : 2≤n) :
    1≤n-a (n-1) ∧ n-a (n-1)<n := by
  have := g.bound (n-1) (by omega)
  omega

theorem Law.unique (g : Law a p z) (f : Law b p z) (i : Nat) (hi : 1≤i) : a i=b i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases sm : i=1
    · rw [sm,g.start,f.start]
    by_cases eq : i=p
    · rw [eq,g.at_p,f.at_p]
    have w := f.address i (by omega)
    rw [g.step i (by omega) eq,f.step i (by omega) eq,next,next,
      ih (i-1) (by omega) (by omega),ih (i-b (i-1)) w.2 w.1]

def count (a : Nat → Nat) (h : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => count a h n + if a (n+1)=h then 1 else 0

def Frequency (a : Nat → Nat) (h x : Nat) : Prop :=
  ∃ n, ∀ i, n≤i → count a h i=x

theorem count_mono (w : i≤j) : count a h i≤count a h j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases ij : i≤j
    · have := ih ij
      rw [count];omega
    rw [show i=j+1 by omega];omega

theorem Frequency.unique {x y : Nat} (u : Frequency a h x) (v : Frequency a h y) : x=y := by
  obtain ⟨i,t⟩ := u
  obtain ⟨j,r⟩ := v
  exact (t (i+j) (by omega)).symm.trans (r _ (by omega))

#print axioms canonical
#print axioms Law.address
#print axioms Law.unique
#print axioms Frequency.unique
end Pulse
