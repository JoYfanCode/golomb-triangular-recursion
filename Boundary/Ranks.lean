import Boundary.Probe

/-! A common law for order statistics, fixed quantiles and means with
zero weights. Only the test for attaining the top entry matters. -/
namespace Boundary
namespace Ranks
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m : Nat} {F : Op m} {a : Nat → Nat} {j : Fin m}

def TopAt (F : Op m) (j : Fin m) :=
  ∀ x : Vec m, Ordered x → ∀ u, (∀ r, x r≤u) → (∃ r, x r=u) →
    (F x=u ↔ x j=u)

variable (law : Solution F a) (g : Internal F) (mono : Isotone F) (cond : TopAt F j)
include law g mono cond

theorem thin (k : Nat) (l : 1≤k) (u : k≤j.val+2) :
    a (m+k-1)=k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases sm : k=0
    · subst k
      rw [show m+(0+1)-1=m by omega]
      exact law.initial m (by omega) (Nat.le_refl _)
    have v := ih (by omega) (by omega)
    rw [show m+(k+1)-1=m+k by omega]
    have x : row m a (m+k) j = k := by
      have early := law.initial (m+k-(j.val+1)) (by omega) (by omega)
      unfold row address
      rw [early];exact v
    have q := stairs law g mono
    have right (r : Fin m) : row m a (m+k) r ≤ k := by
      have ok := law.legal (m+k) (by omega) r
      exact Nat.le_trans (q.compare ok.1 (v:=m+k-1) (by omega)).1 (Nat.le_of_eq v)
    have y := row_sorted law g (n:=m+k) (by omega) (fun i l _ => q i l)
    have z := (cond _ y k right ⟨j,x⟩).mpr x
    rw [law.update (m+k) (by omega),z]

theorem exact_steps (k : Nat) (l : 2≤k) :
    (k≤j.val+1 → first a k=m+k-1) ∧
    (j.val+1<k → first a (k+1)=first a k+k) := by
  have hm : 1≤m := by have := j.isLt; omega
  have h := regular hm law g mono
  constructor
  · intro sm
    have e := thin law g mono cond k (by omega) (by omega : k≤j.val+2)
    have := (h.interval l (by omega)).mp e
    have := h.bracket l
    omega
  cases k with
  | zero => omega
  | succ k =>
    intro big
    apply (single_test hm law g mono (by omega : 1≤k)).2
    by_cases end1 : m≤k
    · have range (r : Fin m) : k ≤ probe m k r ∧ probe m k r≤k := by
        unfold probe;split <;> omega
      have := g _ _ _ (by omega) range
      omega
    have bounds (r : Fin m) : k ≤ probe m k r ∧ probe m k r ≤ k+1 := by
      unfold probe;split <;> omega
    have b := g _ _ _ (by omega) bounds
    have full : ∃ r, probe m k r=k+1 :=
      ⟨⟨k,by omega⟩,by unfold probe;dsimp;rw [if_neg (by omega)]⟩
    have t := cond _ (probe_ordered m k (by omega)) (k+1) (fun i => (bounds i).2) full
    have x : probe m k j=k := by unfold probe;rw [if_pos (by omega)]
    omega

theorem rank_law (k : Nat) (l : j.val+1<k) :
    2*first a k+(j.val+1)*j.val=2*m+k*(k-1) := by
  have hm : 1≤m := by have := j.isLt; omega
  have h := regular hm law g mono
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases b : j.val+1=k
    · rw [← b]
      have r : first a (j.val+1+1)=m+j.val+1 := by
        have u := thin law g mono cond (j.val+2) (by omega) (by omega)
        have t := (h.interval (by omega) (by omega)).mp u
        have y := h.bracket (k:=j.val+2) (by omega)
        change first a (j.val+2)=_
        omega
      rw [r,Nat.add_sub_cancel,Nat.succ_mul (j.val+1) (j.val+1),Nat.mul_succ (j.val+1) j.val]
      omega
    have z := ih (by omega)
    rw [(exact_steps law g mono cond k (by omega)).2 (by omega),Nat.add_sub_cancel,Nat.succ_mul k k]
    have e : k*k=k*(k-1)+k := by
      conv => lhs;arg 2;rw [← Nat.sub_add_cancel (show 1≤k by omega)]
      rw [Nat.mul_succ]
    omega

#print axioms thin
#print axioms exact_steps
#print axioms rank_law
end Ranks
end Boundary
