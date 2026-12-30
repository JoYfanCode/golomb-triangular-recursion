import Boundary.Blocks

/-!
For any slow solution, all blocks above the number of branches have their
full triangular length. The shift is determined by the first m blocks.
-/
namespace Boundary
variable {m : Nat} {F : Op m} {a : Nat → Nat} {s k : Nat}
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem Start.short (h : Start a k s) (law : Solution F a) (slow : Slow a)
    (hk : 2≤k) {n : Nat} (l : s≤n) (u : n<s+k) (j : Fin m) (hj : j.val+1<k) :
    row m a n j < k := by
  have t := h.later law hk
  have v := h.atStart
  have z := law.legal n (by omega) j
  apply h.smaller _ z.1
  unfold address
  by_cases b : s ≤ n-(j.val+1)
  · have := (slow.compare h.pos b).1
    omega
  have := (slow.compare (u:=n-(j.val+1)) (v:=s) (by omega) (by omega)).2
  omega

theorem Regular.full (h : Regular m a) (law : Solution F a) (g : Internal F) (hk : m<k) :
    first a (k+1) = first a k+k := by
  have b := h.positive
  have sk := h.starts k (by omega)
  have ss := h.starts (k+1) (by omega)
  have w := h.widths k (by omega)
  have t := sk.later law (by omega)
  by_cases u : first a (k+1)<first a k+k
  · have v (j : Fin m) : 1 ≤ row m a (first a (k+1)) j ∧
        row m a (first a (k+1)) j ≤ k-1 := by
      have := sk.short law h.smooth (by omega) (Nat.le_of_lt w.1) u j (by omega)
      exact ⟨(law.bounds g _ (law.legal _ (by omega) j).1).1,by omega⟩
    have := (g _ _ _ (by decide) v).2
    have := ss.atStart
    have := law.update (first a (k+1)) (by omega)
    omega
  omega

theorem Regular.bracket (h : Regular m a) (hk : 2≤k) :
    m+k-1 ≤ first a k ∧ 2*first a k ≤ 2*m+k*(k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases small : k=1
    · subst k
      change m+2-1 ≤ first a 2 ∧ 2*first a 2 ≤ 2*m+2*(2-1)
      rw [h.two];omega
    have := ih (by omega)
    have := h.widths k (by omega)
    rw [Nat.add_sub_cancel, Nat.succ_mul k k, show k*k=k*(k-1)+k by
      conv => lhs;arg 2; rw [← Nat.sub_add_cancel (show 1≤k by omega)]
      rw [Nat.mul_succ]]
    omega

theorem Regular.tail (h : Regular m a) (law : Solution F a) (g : Internal F) (hk : m<k) :
    2*first a k + m*(m+1) = 2*first a (m+1) + k*(k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.add_sub_cancel, Nat.succ_mul k k]
    by_cases base : k=m
    · subst k;rw [Nat.mul_succ]
    have := ih (by omega)
    rw [h.full law g (by omega), show k*k=k*(k-1)+k by
      conv => lhs;arg 2; rw [← Nat.sub_add_cancel (show 1≤k by omega)]
      rw [Nat.mul_succ]]
    omega

theorem Regular.endpoints (h : Regular m a) :
    2*m ≤ first a (m+1) ∧ 2*first a (m+1) ≤ 2*m+m*(m+1) := by
  have := h.bracket (k:=m+1) (by have := h.positive;omega)
  rw [Nat.add_sub_cancel,Nat.succ_mul m m] at this
  rw [Nat.mul_succ]
  omega

/-- All indices on the tail are classified by one integer, the first index
at which the height is m+1. No evaluation of the infinite tail is required. -/
theorem classify (hm : 1≤m) (law : Solution F a) (g : Internal F) (mono : Isotone F) :
    ∃ B, 2*m≤B ∧ 2*B≤2*m+m*(m+1) ∧
      ∀ k n, m<k → 1≤n → (a n=k ↔ 2*B+k*(k-1) ≤ 2*n+m*(m+1) ∧
         2*n+m*(m+1) < 2*B+k*(k+1)) := by
  have h := regular hm law g mono
  refine ⟨first a (m+1), h.endpoints.1, h.endpoints.2,?_⟩
  intro k n hk hn
  have v := h.tail law g hk
  have w := h.tail law g (k:=k+1) (by omega)
  rw [Nat.add_sub_cancel,Nat.succ_mul k k] at w
  rw [h.interval (by omega) hn,Nat.mul_succ k k]
  omega

#print axioms Regular.full
#print axioms classify
end Boundary
