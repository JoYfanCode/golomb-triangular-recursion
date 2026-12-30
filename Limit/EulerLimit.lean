import Limit.Euler

/-! Epsilon form of the Euler correction for the original recurrence. -/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

variable {e : ℝ}

theorem residual (ep : 0<e) (l : 1≤t) (r : (8/e)^2≤t) :
    (3+Real.log t/4)/t ≤ e/2 := by
  obtain ⟨g,_,q⟩ := root_log l
  have j := Real.sq_sqrt (show 0≤t by linarith)
  have f : 8/e ≤ Real.sqrt t := by nlinarith
  rw [div_le_iff₀ ep] at f
  have a := mul_le_mul_of_nonneg_right f (Real.sqrt_nonneg t)
  have tj : e*(Real.sqrt t)^2=e*t := by rw [j]
  rw [div_le_iff₀ (by linarith : 0<t)]
  linarith

theorem eulerLimit (hm : 1≤m) (ep : 0<e) :
    ∃ η T : ℝ, 0<η ∧ 1≤T ∧ ∀ d : ℝ, 0<d → ∀ i : ℕ, 1 ≤ i →
    T≤d^2*i → d*(d^2*i)^2≤η →
    (∃ a, Problem d m i a) ∧
    ∀ a, Problem d m i a →
      |d*a i-d^2*i-Real.log (d^2*i)/2-Real.eulerMascheroniConstant/2|≤e := by
  obtain ⟨ε,c,V,p,q,v,z⟩ := asymptotic hm
  refine ⟨min ε (min c (e/(2*V))),max 1 ((8/e)^2),
    lt_min p (lt_min q (by positivity)),le_max_left _ _,?_⟩
  intro d dp i il tl dl
  obtain ⟨l,u⟩ := max_le_iff.mp tl
  obtain ⟨a,b⟩ := le_min_iff.mp dl
  obtain ⟨c1,c2⟩ := le_min_iff.mp b
  have p1 := mul_le_mul_of_nonneg_left (show 1≤(d^2*i)^2 by nlinarith) dp.le
  have p2 := mul_le_mul_of_nonneg_left (show d^2*i≤(d^2*i)^2 by nlinarith) dp.le
  obtain ⟨f,g⟩ := z d dp (by linarith) i il l (by linarith)
  refine ⟨f,?_⟩
  intro A h
  have k := g A h
  rw [le_div_iff₀ (by positivity)] at c2
  linarith [residual ep l u]

#check eulerLimit
#print axioms eulerLimit
end Late
end Crossover
