import Limit.QuarticProfile
import Limit.EulerLimit

/-! A telescoping estimate for the Euler correction on the
    entire subcubic scale d^3*n → 0. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Late
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {m n : ℕ} {d e : ℝ} {F : Op m}

theorem accurate (hm : 1≤m) (dp : 0<d) (tiny : d≤1/1000000)
    (short : d≤radius m 0) (f : Gate d F) (large : 1≤d^2*n) (endpt : d^3*n≤1/256) :
    LegalTo F (seq F) n ∧
    |d*seq F n-d^2*n-Real.log (d^2*n)/2-Real.eulerMascheroniConstant/2| ≤
      800*d^3*n + (3+Real.log (d^2*n)/4)/(d^2*n) := by
  obtain ⟨ok,h⟩ := profile_bound hm dp tiny short f large endpt
  refine ⟨ok,?_⟩
  have b := precise large
  rw [abs_le] at b h ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left large dp.le]

theorem euler (hm : 1≤m) (ep : 0<e) :
    ∃ η T : ℝ, 0<η ∧ 1≤T ∧ ∀ d : ℝ, 0<d → ∀ i : ℕ, 1 ≤ i →
      T≤d^2*i → d^3*i≤η →
      (∃ a, Problem d m i a) ∧
      ∀ a, Problem d m i a →
      |d*a i-d^2*i-Real.log (d^2*i)/2-Real.eulerMascheroniConstant/2|≤e := by
  refine ⟨min (radius m 0) (min (1/1000000) (e/1600)),max 1 ((8/e)^2),
    lt_min (radius_pos m 0) (by positivity),le_max_left _ _,?_⟩
  intro d dp i il tl dl
  obtain ⟨l,u⟩ := max_le_iff.mp tl
  obtain ⟨r,k⟩ := le_min_iff.mp dl
  obtain ⟨small,eps⟩ := le_min_iff.mp k
  have ds := mul_le_mul_of_nonneg_left l dp.le
  have sh : d≤radius m 0 := by linarith
  obtain ⟨w,z,_⟩ := fit_grid hm dp sh
  obtain ⟨v,q⟩ := accurate hm dp (by linarith) sh (arith_gate w dp z) l (by linarith)
  refine ⟨⟨Q d m,(audit _ _).mp ((same dp _ _).mpr v)⟩,?_⟩
  intro A h
  have f := (same dp i A).mp ((audit _ _).mpr h)
  rw [Legality.unique f v i il le_rfl]
  exact q.trans (by linarith [residual ep l u])

#check euler
#print axioms accurate
#print axioms euler
end Crossover.Quartic
