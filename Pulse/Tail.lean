import Pulse.Counts

/-! A single verified row determines every subsequent row, including
the exact total multiplicity of every sufficiently large height. -/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

variable {w : Nat}
def cut (w k : Nat) := tri k-w

structure Start (a : Nat → Nat) (d s w K : Nat) : Prop where
  low : 2≤d
  first : 3≤s
  room : d+2≤K
  head : s<K
  seed : Row a d s K (cut w K)
  step : ∀ i, cut w K<i → a i=next a i
  prefix_lt : ∀ i, 1≤i → i≤cut w K-K → a i<K

theorem shift (b : 1≤K) (r : K≤cut w K) (l : K≤k) :
    cut w (k+1)=cut w k+k+1 := by
  unfold cut at *
  have := tri_mono l
  rw [tri]
  omega

theorem rows (g : Start a d s w K) (k : Nat) (l : K≤k) :
    Row a d s k (cut w k) := by
  have v := g.first
  have t := g.head
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases sm : k<K
    · rw [show k+1=K by omega];exact g.seed
    have le : K≤k := by omega
    rw [shift (by omega) g.seed.1 le]
    apply advance g.low g.first (Nat.le_trans g.room le) (by omega) (ih le)
    have wt := tri_mono le
    exact fun i u => g.step i (by unfold cut at *;omega)

theorem none_before (l : K≤h) (small : ∀ i, 1≤i → i≤n → a i<K) : count a h n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u := small (n+1) (by omega) (by omega)
    rw [count,if_neg (by omega),ih (fun _ x v => small _ x (by omega)),Nat.add_zero]

theorem counts (g : Start a d s w K) (hh : K≤h) (k : Nat) (l : K≤k) :
    count a h (cut w k)=total d s h k := by
  have v := g.first
  have t := g.head
  induction k with
  | zero => omega
  | succ k ih =>
    apply one_more (rows g _ l) (by omega)
    by_cases sm : k<K
    · rw [show k+1=K by omega,none_before hh g.prefix_lt]
      unfold total
      simp only [if_neg (show ¬h≤K-1 by omega),if_neg (show ¬h+1≤K-1 by omega),
        if_neg (show ¬h+d≤K-1 by omega)]
    have le : K≤k := by omega
    rw [shift (by omega) g.seed.1 le,show cut w k+k+1-(k+1)=cut w k by omega,
      Nat.add_sub_cancel]
    exact ih le

theorem frequency (g : Start a d s w K) (hh : K≤h) :
    Frequency a h (h+bit d s h) := by
  have v := g.first
  have t := g.head
  have w' := g.low
  have late (i : Nat) (l : h+d≤i) : count a h (cut w i)=h+bit d s h := by
    rw [counts g hh i (by omega)]
    exact eventual_count (by omega) (by omega) l
  refine ⟨cut w (h+d),?_⟩
  intro i hi
  have b := count_mono (a:=a) (h:=h) hi
  rw [late _ (by omega)] at b
  let k := i+h+d
  have le : i≤cut w k := Nat.le_trans (by unfold k;omega : i≤k) (rows g k (by unfold k;omega)).1
  have u := count_mono (a:=a) (h:=h) le
  rw [late _ (by unfold k;omega)] at u
  omega

theorem drops (g : Start a d s w K) (hh : K≤h) :
    a (cut w h)+d=h ∧ a (cut w h-1)=h := by
  have u := g.room
  have v := g.first
  have b := g.head
  have r := rows g h hh
  have t := r.2 0 (by omega)
  have f := r.2 1 (by omega)
  rw [Nat.sub_zero,show loss d s 0=d by rfl] at t
  rw [loss,if_neg (by decide),bit,if_neg (show ¬Mark d s 1 from fun h => by have := h.1;omega)] at f
  exact ⟨t,f⟩

#print axioms rows
#print axioms counts
#print axioms frequency
#print axioms drops
end Pulse
