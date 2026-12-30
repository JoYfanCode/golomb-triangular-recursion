import Limit.QuarticPath

/-! The restriction on scaled cubic time for the constant term
    cannot be replaced by boundedness for the full class of means. -/
noncomputable section
namespace Crossover.Quartic.Gaps
open Boundary Cross Late
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {d u : ℝ} {m i k n : ℕ}

theorem match_gap (dp : 0<d) (tiny : d≤1/1000) (lo : 1≤d*u) (hi : d*u≤1+4*d) :
    ∃ n : ℕ, 1≤n ∧ 2/5≤d^3*n ∧ d^3*n≤2 ∧ |profile (d^2*n)-u|≤d^2 := by
  have up : 1≤u := by
    exact le_of_mul_le_mul_left (by linarith : d*1≤d*u) dp
  obtain ⟨a,b⟩ := coarse (show 0≤u by linarith)
  obtain ⟨n,near⟩ := Sharp.nearest dp (show 0≤clock u by linarith)
  rw [abs_le] at near
  have d2 : d^2≤1/1000000 := by nlinarith
  have d3 := mul_le_mul_of_nonneg_left d2 dp.le
  have l : 2/5≤d^3*n := by
    linarith [mul_le_mul_of_nonneg_left near.1 dp.le,mul_le_mul_of_nonneg_left a dp.le]
  have r : d^3*n≤2 := by
    linarith [mul_le_mul_of_nonneg_left near.2 dp.le,mul_le_mul_of_nonneg_left b dp.le]
  have np : 1≤n := by
    by_contra! h
    rw [show n=0 by omega,Nat.cast_zero] at l
    linarith
  have f : 1≤d^2*n := le_of_mul_le_mul_left (by linarith : d*1≤d*(d^2*n)) dp
  refine ⟨n,np,l,r,?_⟩
  let y := profile (d^2*n)
  have yy : 0≤y ∧ clock y=d^2*n := profile_spec (by positivity)
  have yp : 1≤y := by linarith [(coarse yy.1).2]
  change |y-u|≤d^2
  rcases le_total u y with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    have q := rate (by norm_num : (0:ℝ)≤1) up e
    rw [yy.2] at q
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr e)]
  have q := rate (by norm_num : (0:ℝ)≤1) yp e
  rw [yy.2] at q
  linarith

theorem obstruction (j : Fin m) :
    ∃ ε : ℝ, 0<ε ∧ ∀ d : ℝ, 0<d → d≤ε → ∃ n : ℕ, 1≤n ∧ 2/5≤d^3*n ∧ d^3*n≤2 ∧
      (∃ a, LegalTo (scaled d (observe j)) a n) ∧
      ∀ a, LegalTo (scaled d (observe j)) a n →
        1/2-d^2≤|d*a n-profile (d^2*n)| ∧
        2/5≤|d*a n-d^2*n-Real.log (d^2*n)/2-Real.eulerMascheroniConstant/2| := by
  have hm : 1≤m := by have := j.isLt; omega
  refine ⟨min (neighborhood m) (1/2000000000000),lt_min (positive m).1 (by norm_num),?_⟩
  intro d dp p
  obtain ⟨short,tiny⟩ := le_min_iff.mp p
  have small : d≤1/1000 := by linarith
  obtain ⟨u,lo,hi,gap⟩ := choose_gap dp small
  obtain ⟨n,n1,l,r,w⟩ := match_gap dp small lo hi
  have ok : d^4*n≤1/1000000000000 := by linarith [mul_le_mul_of_nonneg_left r dp.le]
  have law := (Quartic.compare hm dp short n1 ok (admissible dp (member j))).1
  refine ⟨n,n1,l,r,⟨_,law⟩,?_⟩
  intro a v
  obtain ⟨k,h⟩ := one_path dp j v n1 (le_refl n)
  have span : 1/2-d^2≤|d*a n-profile (d^2*n)| := by
    rw [h]
    linarith [abs_sub_le (orbit d k) (profile (d^2*n)) u,gap k]
  refine ⟨span,?_⟩
  have f : 6400≤d^2*n := le_of_mul_le_mul_left (by linarith : d*6400≤d*(d^2*n)) dp
  have e : 1≤d^2*n := by linarith
  have q := (precise e).trans
    (residual (by norm_num : (0:ℝ)<1/10) e (by norm_num;exact f))
  have g : d^2≤1/1000000 := by nlinarith
  rw [abs_le] at q
  apply le_of_not_gt
  intro fail
  obtain ⟨neg,upper⟩ := abs_lt.mp fail
  exact not_lt.mpr span (abs_lt.mpr ⟨by linarith,by linarith⟩)

#check obstruction
#print axioms obstruction
end Crossover.Quartic.Gaps
