import Limit.QuarticEuler

/-! Cancel the translation at a short reference time. The dependence
    on the scale is then linear plus quadratic, uniformly in the gate. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Late
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {m n i : ℕ} {d e s u t x y b : ℝ} {F : Op m}

theorem compare_clocks (hu : 1≤u) (ht : u≤t) (dp : 0<d) (lo : 1/512≤d*u) :
    |(profile t-t)-(profile u-u)| ≤ 6+256*d*t := by
  have up : 0<u := by linarith
  have tp : 0<t := by linarith
  have p := Real.log_le_log up ht
  have a := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr p)
  have f := logScale up tp
  have g : Real.log t - Real.log u ≤ 512*d*t := by
    linarith [mul_le_mul_of_nonneg_left f dp.le, mul_pos dp up]
  have z := correction hu
  have w := correction (hu.trans ht)
  rw [abs_le] at z w ⊢
  constructor <;> linarith

theorem common_shift (dp : 0<d) (hu : 1≤u) (ht : u≤t) (lo : 1/512≤d*u)
    (fit : |x-profile u|≤400*d*(1+u))
    (p : |d*x-(d*u+b)|≤2000000000*d*(d*u)^2)
    (q : |d*y-(d*t+b)|≤2000000000*d*(d*t)^2) :
    |y-profile t|≤5000*(d*t)+4000000000*(d*t)^2 := by
  have z := compare_clocks hu ht dp lo
  have h := mul_le_mul_of_nonneg_left ht dp.le
  have v := mul_le_mul_of_nonneg_left hu dp.le
  have w := pow_le_pow_left₀ (by linarith : 0≤d*u) h 2
  have f : |y-t-(x-u)|≤4000000000*(d*t)^2 := by
    rw [abs_le] at p q ⊢
    constructor <;> apply le_of_mul_le_mul_left _ dp <;>
      linarith [mul_le_mul_of_nonneg_left w dp.le]
  rw [abs_le] at z fit f ⊢
  constructor <;> linarith

theorem reference (dp : 0<d) (tiny : d≤1/1000000) :
    ∃ j : ℕ, 1/512≤d^3*j ∧ d^3*j≤1/256 ∧ 1≤d^2*j := by
  let j := ⌈1/(512*d^3)⌉₊
  have p : 0<512*d^3 := by positivity
  have f : 1/(512*d^3)≤(j:ℝ) := Nat.le_ceil _
  have g : (j:ℝ)<1/(512*d^3)+1 := Nat.ceil_lt_add_one (by positivity)
  have w : (j:ℝ)-1<1/(512*d^3) := by linarith
  rw [div_le_iff₀ p] at f
  rw [lt_div_iff₀ p] at w
  have u : d^3≤d := by linarith [mul_le_mul_of_nonneg_left (show d^2≤1 by nlinarith) dp.le]
  refine ⟨j,by linarith,by linarith,?_⟩
  apply le_of_mul_le_mul_left _ dp
  linarith

theorem unified (hm : 1≤m) (dp : 0<d) (tiny : d≤1/1000000)
    (short : d≤radius m 0) (f : Gate d F) (large : 1≤d^2*n)
    (stop : d^4*n≤1/1000000000000) :
    LegalTo F (seq F) n ∧
    |d*seq F n-profile (d^2*n)| ≤ 5000*(d^3*n)+4000000000*(d^3*n)^2 := by
  by_cases h : d^3*n≤1/256
  · obtain ⟨v,q⟩ := profile_bound hm dp tiny short f large h
    exact ⟨v,by linarith [mul_le_mul_of_nonneg_left large dp.le,sq_nonneg (d^3*n)]⟩
  obtain ⟨B,_,_,z⟩ := interval hm dp tiny short f
  obtain ⟨j,a,c,g⟩ := reference dp tiny
  have ji : (j:ℝ)≤n := le_of_mul_le_mul_left (show d^3*j≤d^3*n by linarith) (by positivity : 0<d^3)
  have f1 := (profile_bound hm dp tiny short f g c).2
  have f2 := (z j (by linarith [mul_le_mul_of_nonneg_left ji (by positivity : 0≤d^4)])).2 a
  obtain ⟨v,t⟩ := z n stop
  have f3 := t (by linarith)
  have gj : d*(d^2*j)=d^3*j := by ring
  have gn : d*(d^2*n)=d^3*n := by ring
  have result := common_shift (b:=B) (y:=d*seq F n) dp g
    (mul_le_mul_of_nonneg_left ji (sq_nonneg d)) (by rwa [gj]) f1
    (by rw [gj,← mul_assoc,← pow_two]; exact f2)
    (by rw [gn,← mul_assoc,← pow_two]; exact f3)
  rw [gn] at result
  exact ⟨v,result⟩

#print axioms common_shift
#print axioms unified
end Crossover.Quartic
