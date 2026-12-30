import Limit.Density

/-! The proportion of decreases among the post-departure positions.
Both the number of terms and the numerator count precisely rows 1 through k+1. -/
noncomputable section
namespace Crossover.Post
open Boundary Cross After
set_option Elab.async false
set_option maxHeartbeats 2800000
variable {m q k : ℕ} {d u x : ℝ}

theorem positions (m q i : ℕ) :
    beginRow m q (i+1)-beginRow m q 1=i*(q+i+1) := by
  have eq : beginRow m q (i+1)=beginRow m q 1+i*(q+i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [beginRow,ih,width]
      ring
  omega

theorem denom (dp : 0<d) (small : d<1/5)
    (low : 1≤x) (up : x≤1+d) (lo : 2≤x+2*u) (hi : x+2*u≤2+2*d) :
    1/2≤u*(x+u+d) ∧ |u*(x+u+d)-3/4|≤9*d/2 := by
  have a : 2/5≤u := by linarith
  have b : 0≤u := by linarith
  have c : u≤1/2+d := by linarith
  have r : 1/2-d≤u := by linarith
  constructor
  · have := mul_le_mul a (by linarith : 7/5≤x+u+d) (by norm_num) b
    linarith
  rw [abs_le]
  constructor
  · have := mul_le_mul r (by linarith : 3/2≤x+u+d) (by norm_num) b
    linarith
  have t := mul_le_mul c (by linarith : x+u+d≤3/2+3*d) (by linarith) (by linarith)
  nlinarith

theorem proportion (dp : 0<d) (small : d<1/5)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2)
    (last : 2≤d*(width q (k+1):ℝ)) :
    |(drops 3 q (fl d) (k+1):ℝ) /
       ((beginRow 3 q (k+2)-beginRow 3 q 1:ℕ):ℝ)-4/27| ≤ 10*d := by
  have num := three dp small lo hi cap last
  have den : 1/2≤d^2*((beginRow 3 q (k+2)-beginRow 3 q 1:ℕ):ℝ) ∧
      |d^2*((beginRow 3 q (k+2)-beginRow 3 q 1:ℕ):ℝ)-3/4|≤9*d/2 := by
    unfold width at cap last
    rw [positions]
    push_cast at cap last ⊢
    have e : d^2*((k+1:ℝ)*(q+(k+1)+1))=
        d*(k+1)*(d*q+d*(k+1)+d) := by ring
    rw [e]
    exact denom dp small hi (by linarith) (by linarith) (by linarith)
  let N := ((beginRow 3 q (k+2)-beginRow 3 q 1:ℕ):ℝ)
  let D := (drops 3 q (fl d) (k+1):ℝ)
  change |D/N-4/27|≤10*d
  change 1/2≤d^2*N ∧ |d^2*N-3/4|≤9*d/2 at den
  change |d^2*D-1/9|≤4*d at num
  have v := den.2
  have w : 0<d^2*N := by linarith [den.1]
  rw [← mul_div_mul_left D N (show d^2≠0 by positivity),abs_le]
  rw [abs_le] at num v
  have cost := mul_le_mul_of_nonneg_left den.1 dp.le
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ w];linarith
  rw [sub_le_iff_le_add,div_le_iff₀ w];linarith

#check proportion
#print axioms positions
#print axioms proportion
end Crossover.Post
