import Limit.Joint
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
The constant term is Euler's constant divided by two. This file
uses the actual constant of Mathlib and gives an explicit error
both for the inverse clock and for the discrete orbit.
-/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

theorem harmonics (k : ℕ) :
    Crossover.harmonic k = ((_root_.harmonic k:ℚ):ℝ) := by
  induction k with
  | zero => simp [Crossover.harmonic]
  | succ k ih =>
    rw [Crossover.harmonic,ih,_root_.harmonic_succ]
    push_cast
    rw [one_div]

theorem harmonics_low {k : ℕ} (p : 0<k) :
    Real.eulerMascheroniConstant + Real.log k ≤ Crossover.harmonic k := by
  have v := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  rw [Real.eulerMascheroniSeq',if_neg (by omega)] at v
  rw [harmonics]
  linarith

theorem harmonics_high (k : ℕ) :
    Crossover.harmonic k ≤ Real.eulerMascheroniConstant + Real.log ((k:ℝ)+1) := by
  have v := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
  rw [Real.eulerMascheroniSeq] at v
  rw [harmonics]
  linarith

theorem defect (p : 0≤x) :
    let k := ⌊x⌋₊
    Crossover.harmonic k ≤ 2*(x-clock x) ∧
    2*(x-clock x) ≤ Crossover.harmonic (k+1) := by
  let k := ⌊x⌋₊
  have u : (k:ℝ)≤x := Nat.floor_le p
  have v : x<(k:ℝ)+1 := Nat.lt_floor_add_one _
  change Crossover.harmonic k ≤ 2*(x-arc k x) ∧ 2*(x-arc k x) ≤ Crossover.harmonic (k+1)
  have f : 2*(x-arc k x)-Crossover.harmonic k =
      (2*(x-k)-(x-k)^2)/((k:ℝ)+1) := by
    rw [arc,breakpoint]
    field_simp
    ring
  have a : 0 ≤ (2*(x-k)-(x-k)^2)/((k:ℝ)+1) := by
    apply div_nonneg _ (by positivity)
    nlinarith
  have b : (2*(x-k)-(x-k)^2)/((k:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (x-k-1)]
  rw [Crossover.harmonic]
  constructor <;> linarith

theorem logScale {v u : ℝ} (p : 0<u) (q : 0<v) :
    (Real.log v-Real.log u)*u ≤ v-u := by
  have a := Real.log_le_sub_one_of_pos (by positivity : 0<v/u)
  rw [Real.log_div q.ne' p.ne',le_sub_iff_add_le,le_div_iff₀ p] at a
  linarith

theorem precise (l : 1≤t) :
    |profile t-t-Real.log t/2-Real.eulerMascheroniConstant/2| ≤
      (3+Real.log t/4)/t := by
  obtain ⟨p,h⟩ := profile_spec (show 0≤t by linarith)
  have a := (coarse p).2
  rw [h] at a
  let k := ⌊profile t⌋₊
  have u : (k:ℝ) ≤ profile t := Nat.floor_le p
  have v : profile t < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have tp : 0<t := by linarith
  have kp : 0<(k:ℝ) := by linarith
  have ko : 0<k := by exact_mod_cast kp
  have kn : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  obtain ⟨z,w⟩ := defect p
  rw [h] at z w
  have d := le_trans (harmonics_low ko) z
  have f := le_trans w (harmonics_high (k+1))
  rw [Nat.cast_succ] at f
  have q := (abs_le.mp (correction l)).2
  have lp := Real.log_nonneg l
  have r := logScale tp (by positivity : 0<(k:ℝ)+1+1)
  have b : (Real.log t-Real.log k)*t ≤ 2 := by
    rcases le_total (Real.log t-Real.log k) 0 with j|j
    · linarith [mul_nonpos_of_nonpos_of_nonneg j tp.le]
    have g := mul_le_mul_of_nonneg_left (show t ≤ 2*(k:ℝ) by linarith) j
    linarith [logScale kp tp]
  rw [le_div_iff₀ tp, show ∀ z : ℝ, |z| * t = |z*t| from fun z => by rw [abs_mul,abs_of_pos tp],abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right d tp.le]
  · linarith [mul_le_mul_of_nonneg_right f tp.le]

theorem asymptotic (hm : 1≤m) :
    ∃ ε c C : ℝ, 0<ε ∧ 0<c ∧ 0<C ∧ ∀ d : ℝ, 0<d → d≤ε → ∀ i : ℕ,
    1 ≤ i → 1≤d^2*i → d^3*i≤c →
    (∃ a, Problem d m i a) ∧
    ∀ a, Problem d m i a →
      |d*a i-d^2*i-Real.log (d^2*i)/2-Real.eulerMascheroniConstant/2| ≤
       C*d*(d^2*i)^2 + (3+Real.log (d^2*i)/4)/(d^2*i) := by
  obtain ⟨ε,c,V,p,q,v,z⟩ := cubic hm
  refine ⟨ε,c,2*V,p,q,by positivity,?_⟩
  intro d dp ds i il l r
  obtain ⟨u,k⟩ := z d dp ds i il r
  refine ⟨u,?_⟩
  intro a ha
  have f := k a ha
  have g := precise l
  have y := mul_le_mul_of_nonneg_left (show 1≤(d^2*i)^2 by nlinarith) (mul_pos v dp).le
  rw [abs_le] at f g ⊢
  constructor <;> linarith

#check asymptotic
#print axioms precise
#print axioms asymptotic
end Late
end Crossover
