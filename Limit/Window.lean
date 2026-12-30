import Limit.Means
/-! An upper envelope on the log-enhanced cubic time interval.
The estimates in this file do not use any discrete recurrence. -/
noncomputable section
namespace Crossover.Beyond
open Boundary Cross Real
set_option Elab.async false
set_option maxHeartbeats 2700000
variable {m n i : ℕ} {d c x y z S V : ℝ} {F : Op m}

def window (d : ℝ) := -log d+log ((-log d)/32)

def time (c d : ℝ) (i : ℕ) : ℝ := 2*(d^3*i)/c

def ceiling (c z : ℝ) := 8*c*exp z

def Bounds (c d z : ℝ) (a : ℕ) :=
  c/2≤d^2*a ∧ d^2*a+d≤ceiling c z

theorem upper_window (dp : 0<d) (short : d≤exp (-32)) :
    32*d*exp (window d)≤window d := by
  have sm : 32≤-log d := by
    have e := log_le_log dp short
    rw [log_exp] at e
    linarith
  have t : 1≤(-log d)/32 := by linarith
  unfold window
  rw [exp_add,exp_neg,exp_log dp,exp_log (by linarith : 0<(-log d)/32)]
  have l := log_nonneg t
  have eq : 32*d*(d⁻¹*(-log d/32))= -log d := by field_simp;ring
  rw [eq]
  linarith

theorem early_cost (cost : 32*d*exp S≤S) (late : 1≤z) (stop : z≤S) :
    32*d*exp z≤z := by
  have p := exp_pos (S-z)
  have st : S≤z*exp (S-z) := by
    have w := mul_le_mul_of_nonneg_left (add_one_le_exp (S-z)) (by linarith : 0≤z)
    nlinarith
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc,← exp_add,show z+(S-z)=S by ring]
  exact cost.trans st

theorem distance (cp : 0<c) (cost : 32*d*exp S≤S)
    (late : 1≤time c d n) (stop : time c d n≤S) :
    d*ceiling c (time c d n)≤d^3*n/2 := by
  have v := mul_le_mul_of_nonneg_right (early_cost cost late stop) cp.le
  conv at v => rhs;unfold time;rw [div_mul_cancel₀ _ cp.ne']
  unfold ceiling
  linarith

theorem one_tick (cp : 0<c) (prior : y+d≤z) :
    (1+d)*ceiling c y≤ceiling c z := by
  have w : 1+d≤exp d := by linarith [add_one_le_exp d]
  unfold ceiling
  calc
    _ ≤ exp d*(8*c*exp y) := mul_le_mul_of_nonneg_right w (by positivity)
    _ = 8*c*exp (y+d) := by rw [exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr prior) (by positivity)

theorem start_band (cp : 0<c) (dp : 0<d) (sm : d≤c)
    (vp : 0<V) (vc : 10*V*c≤1) (lo : c≤d^3*n) (hi : d^3*n≤2*c)
    (h : |d*i-profile (d^2*n)|≤V*d*(1+(d^2*n)^2)) :
    Bounds c d (time c d n) i := by
  have t := profile_spec (show 0≤d^2*n by positivity)
  have b := Late.coarse t.1
  rw [t.2] at b
  have y := mul_le_mul_of_nonneg_left b.2 dp.le
  have w := mul_le_mul_of_nonneg_left b.1 dp.le
  have e : d*(V*d*(1+(d^2*n)^2))≤c/2 := by
    calc
      _ = V*(d^2+(d^3*n)^2) := by ring
      _ ≤ V*(c^2+(2*c)^2) := by
        apply mul_le_mul_of_nonneg_left _ vp.le
        exact add_le_add (pow_le_pow_left₀ dp.le sm _)
          (pow_le_pow_left₀ (by positivity) hi _)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right vc cp.le]
  have low := mul_le_mul_of_nonneg_left (abs_le.mp h).1 dp.le
  have up := mul_le_mul_of_nonneg_left (abs_le.mp h).2 dp.le
  have p : 0≤time c d n := by unfold time;positivity
  have ec : 1≤exp (time c d n) := one_le_exp_iff.mpr p
  unfold Bounds ceiling
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_left ec cp.le]

#print axioms upper_window
#print axioms distance
#print axioms one_tick
#print axioms start_band
end Crossover.Beyond
