import Limit.QuarticRatio

/-! A single height estimate for every positive index through the
    fourth-order window, including the initial part near zero. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Late
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {m n i : ℕ} {d : ℝ} {F : Op m}

def neighborhood (m : ℕ) := min (radius m 1) (min (radius m 0) (1/1000000))
def constant (m : ℕ) := max (errorRate m 1) 4000000000

theorem positive (m : ℕ) : 0<neighborhood m ∧ 0<constant m := by
  refine ⟨lt_min (radius_pos m 1) (lt_min (radius_pos m 0) (by norm_num)),?_⟩
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<4000000000) (le_max_right _ _)

theorem compare (hm : 1≤m) (dp : 0<d) (short : d≤neighborhood m)
    (il : 1 ≤ i) (stop : d^4*i≤1/1000000000000) (f : Gate d F) :
    LegalTo F (seq F) i ∧
    |d*seq F i-profile (d^2*i)| ≤ constant m*(d*(1+d^2*i)+(d*(d^2*i))^2) := by
  obtain ⟨r,k⟩ := le_min_iff.mp short
  obtain ⟨a,b⟩ := le_min_iff.mp k
  have p := (positive m).2
  have h : 0≤d^3*i := by positivity
  have z : d*(1+d^2*i)+(d*(d^2*i))^2=d+d^3*i+(d^3*i)^2 := by ring
  rw [z]
  rcases le_total (d^2*i) 1 with l|l
  · have j := scaling_gate f hm dp r il (by exact_mod_cast l)
    refine ⟨j.1,j.2.trans ?_⟩
    exact mul_le_mul (le_max_left _ _) (by linarith [sq_nonneg (d^3*i)]) dp.le p.le
  obtain ⟨ok,w⟩ := unified hm dp b a f l stop
  refine ⟨ok,w.trans ?_⟩
  have t := mul_le_mul_of_nonneg_right (show 4000000000≤constant m from le_max_right _ _)
    (show 0≤d+d^3*i+(d^3*i)^2 by positivity)
  linarith

theorem profile_all (hm : 1≤m) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ d : ℝ, 0<d → d≤ε → ∀ i : ℕ,
    1 ≤ i → d^4*i≤1/1000000000000 →
    ((∃ a, Problem d m i a) ∧ ∀ a, Problem d m i a →
      |d*a i-profile (d^2*i)| ≤ C*(d*(1+d^2*i)+(d*(d^2*i))^2)) ∧
    ∀ M : Vec m → ℝ, Mean M →
      (∃ a, LegalTo (scaled d M) a i) ∧ ∀ a, LegalTo (scaled d M) a i →
      |d*a i-profile (d^2*i)| ≤ C*(d*(1+d^2*i)+(d*(d^2*i))^2) := by
  refine ⟨neighborhood m,constant m,(positive m).1,(positive m).2,?_⟩
  intro d dp short i il stop
  obtain ⟨w,z,_⟩ := fit_grid hm dp (le_min_iff.mp short).1
  obtain ⟨v,q⟩ := compare hm dp short il stop (arith_gate w dp z)
  refine ⟨⟨⟨Q d m,(audit _ _).mp ((same dp _ _).mpr v)⟩,?_⟩,?_⟩
  · intro A h
    have f := (same dp i A).mp ((audit _ _).mpr h)
    rw [Legality.unique f v i il le_rfl]
    exact q
  intro M h
  obtain ⟨r,t⟩ := compare hm dp short il stop (admissible dp h)
  refine ⟨⟨_,r⟩,?_⟩
  intro a ha
  rw [Legality.unique ha r i il le_rfl]
  exact t

#check profile_all
#print axioms profile_all
end Crossover.Quartic
