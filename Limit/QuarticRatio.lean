import Limit.QuarticUnified

/-! The ratio tends to one throughout the full subquartic scale. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Late
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {m n i : ℕ} {d e t x : ℝ} {F : Op m}

theorem close_line (ep : 0<e) (l : 1≤t) (r : (8/e)^2≤t)
    (p : d≤e/20000) (q : d^2*t≤e/16000000000)
    (v : |x-profile t|≤5000*(d*t)+4000000000*(d*t)^2) :
    |x-t|≤e*t := by
  obtain ⟨a,b,c⟩ := root_log l
  have tp : 0≤t := by linarith
  have j := Real.sq_sqrt tp
  have f : 8/e ≤ Real.sqrt t := by nlinarith
  rw [div_le_iff₀ ep] at f
  have y := mul_le_mul_of_nonneg_right f (Real.sqrt_nonneg t)
  have w : e*(Real.sqrt t)^2=e*t := by rw [j]
  have z := correction l
  rw [abs_le] at v z ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_right p tp,
    mul_le_mul_of_nonneg_right q tp]

theorem ratio (hm : 1≤m) (ep : 0<e) :
    ∃ η T : ℝ, 0<η ∧ 1≤T ∧ ∀ d : ℝ, 0<d → ∀ i : ℕ, 1 ≤ i →
      T≤d^2*i → d^4*i≤η →
      (∃ a, Problem d m i a) ∧
      ∀ a, Problem d m i a → |(a i:ℝ)/(d*i)-1|≤e := by
  let k := min (radius m 0) (min (1/1000000) (e/20000))
  have kp : 0<k := lt_min (radius_pos m 0) (by positivity)
  refine ⟨min (k^2) (min (1/1000000000000) (e/16000000000)),max 1 ((8/e)^2),
    by positivity,le_max_left _ _,?_⟩
  intro d dp i il tl dl
  obtain ⟨l,u⟩ := max_le_iff.mp tl
  obtain ⟨r,h⟩ := le_min_iff.mp dl
  obtain ⟨stop,q⟩ := le_min_iff.mp h
  have dk : d≤k := by nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg d)]
  obtain ⟨short,more⟩ := le_min_iff.mp dk
  obtain ⟨tiny,p⟩ := le_min_iff.mp more
  obtain ⟨w,z,_⟩ := fit_grid hm dp short
  obtain ⟨v,a⟩ := unified hm dp tiny short (arith_gate w dp z) l stop
  refine ⟨⟨Q d m,(audit _ _).mp ((same dp _ _).mpr v)⟩,?_⟩
  intro A g
  have ip : 0<(i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have eq : (A i:ℝ)/(d*i)-1 = (d*A i-d^2*i)/(d^2*i) := by field_simp;ring
  have f := (same dp i A).mp ((audit _ _).mpr g)
  rw [eq,abs_div,abs_of_pos (by positivity : 0<d^2*i),div_le_iff₀ (by positivity),
    Legality.unique f v i il le_rfl]
  exact close_line ep l u p (by linarith) (by rwa [show d*(d^2*i)=d^3*i by ring])

#check ratio
#print axioms ratio
end Crossover.Quartic
