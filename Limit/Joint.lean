import Limit.Cubic

/-!
Large arguments in the double limit. The logarithm is for the
actual orbit whenever d * t^2 stays bounded. The relative error
goes to zero under the weaker condition d * t → 0, t → ∞.
-/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

variable {C e : ℝ}

theorem logEstimate (p : 0<d) (v : 0<C) (h : 1≤t)
    (q : |x-profile t|≤C*d*(1+t^2)) :
    |x-t-Real.log t/2|≤2*C*d*t^2+3 := by
  have b := correction h
  have r : 1≤t^2 := by nlinarith
  have w := mul_le_mul_of_nonneg_left r (mul_pos v p).le
  rw [abs_le] at b q ⊢
  constructor <;> linarith

theorem logarithm (hm : 1≤m) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ d : ℝ, 0<d → d≤ε → ∀ i : ℕ,
    1 ≤ i → 1≤d^2*i → d*(d^2*i)^2 ≤ 1 →
    (∃ a, Problem d m i a) ∧
    ∀ a, Problem d m i a →
      |d*a i-d^2*i-Real.log (d^2*i)/2| ≤ C := by
  obtain ⟨ε,c,V,p,q,v,z⟩ := cubic hm
  refine ⟨min ε (c^2),2*V+3,lt_min p (by positivity),by positivity,?_⟩
  intro d dp ds i il l r
  have a := (le_min_iff.mp ds)
  have w : d^3*i≤c := by
    have hh : (d^3*i)^2 ≤ c^2 := by
      calc
        _ = d*(d*(d^2*i)^2) := by ring
        _ ≤ d*1 := mul_le_mul_of_nonneg_left r dp.le
        _ ≤ c^2 := by simpa using a.2
    nlinarith
  obtain ⟨u,k⟩ := z d dp a.1 i il w
  refine ⟨u,fun f g => (logEstimate dp v l (k f g)).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left r v.le]

theorem root_log (l : 1≤t) : 1≤Real.sqrt t ∧ 0≤Real.log t ∧ Real.log t/2≤Real.sqrt t := by
  have p := Real.sq_sqrt (show 0≤t by linarith)
  have g : 1≤Real.sqrt t := by nlinarith [Real.sqrt_nonneg t]
  have u := Real.log_le_sub_one_of_pos (show 0<Real.sqrt t by linarith)
  have r := Real.log_pow (Real.sqrt t) 2
  rw [p] at r
  norm_num at r
  exact ⟨g,Real.log_nonneg l,by linarith⟩

theorem nearLine (dp : 0<d) (v : 0<C) (u : 0<e) (l : 1≤t)
    (hi : d*t≤e/(4*C)) (lo : (8/e)^2≤t)
    (h : |x-profile t|≤C*d*(1+t^2)) : |x-t|≤e*t := by
  obtain ⟨g,w,r⟩ := root_log l
  have j := Real.sq_sqrt (show 0≤t by linarith)
  have q : 8/e ≤ Real.sqrt t := by nlinarith
  rw [div_le_iff₀ u] at q
  rw [le_div_iff₀ (by positivity)] at hi
  have a := mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg t)
  have b := mul_le_mul_of_nonneg_right hi (show 0≤t by linarith)
  have f := logEstimate dp v l h
  rw [abs_le] at f ⊢
  have jj : e*(Real.sqrt t)^2=e*t := by rw [j]
  constructor <;> linarith

theorem ratio (hm : 1≤m) (ep : 0<e) :
    ∃ η T : ℝ, 0<η ∧ 1≤T ∧ ∀ d : ℝ, 0<d → ∀ i : ℕ, 1 ≤ i →
    T≤d^2*i → d^3*i≤η →
    (∃ a, Problem d m i a) ∧
    ∀ a, Problem d m i a → |(a i:ℝ)/(d*i)-1|≤e := by
  obtain ⟨ε,c,V,p,q,v,z⟩ := cubic hm
  refine ⟨min ε (min c (e/(4*V))),max 1 ((8/e)^2),
    lt_min p (lt_min q (by positivity)),le_max_left _ _,?_⟩
  intro d dp i il tl dl
  obtain ⟨l,u⟩ := max_le_iff.mp tl
  obtain ⟨a,b⟩ := le_min_iff.mp dl
  obtain ⟨c1,c2⟩ := le_min_iff.mp b
  have ds : d≤ε := by nlinarith [mul_le_mul_of_nonneg_left l dp.le]
  obtain ⟨f,g⟩ := z d dp ds i il c1
  refine ⟨f,?_⟩
  intro A h
  have k := nearLine dp v ep l (by linarith : d*(d^2*i)≤e/(4*V)) u (g A h)
  have ip : 0<(i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have eq : (A i:ℝ)/(d*i)-1 = (d*A i-d^2*i)/(d^2*i) := by field_simp;ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0<d^2*i),div_le_iff₀ (by positivity)]
  exact k

#check logarithm
#check ratio
#print axioms logarithm
#print axioms ratio
end Late
end Crossover
