import Limit.Correction

/-!
Two comparison clocks. The correction d * branch absorbs a possible
jump of the denominator in the lower estimate.
-/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

def branch (v : ℝ) : ℝ := (⌊v⌋₊:ℝ)+1
def jump (d v : ℝ) := v+d*branch v
def raised (d v : ℝ) := clock v + d*branch v

theorem branch_bounds (p : 0 ≤ x) : 0 < branch x ∧ x < branch x ∧ branch x ≤ x+1 :=
  ⟨by unfold branch; positivity,Nat.lt_floor_add_one _,by unfold branch;linarith [Nat.floor_le p]⟩

theorem branch_mono (e : x≤y) : branch x ≤ branch y := by
  unfold branch
  exact add_le_add (Nat.cast_le.mpr (Nat.floor_mono e)) (le_refl _)

theorem clock_mono (p : 0≤x) (e : x≤y) : clock x ≤ clock y := by
  rcases e.eq_or_lt with q|q
  · rw [q]
  exact (strict p q).le

theorem raised_mono (h : 0<d) (p : 0≤x) (e : x≤y) : raised d x ≤ raised d y :=
  add_le_add (clock_mono p e) (mul_le_mul_of_nonneg_left (branch_mono e) h.le)

theorem coarse (p : 0≤x) : x ≤ 2*clock x+1 ∧ clock x≤x := by
  obtain ⟨l,u,b,c⟩ := clock_bounds p
  let k := ⌊x⌋₊
  have v := node_bounds k
  change (k:ℝ) ≤ x at l
  change x < (k:ℝ)+1 at u
  change node k ≤ _ at b
  refine ⟨by linarith,?_⟩
  have w : (x^2-(k:ℝ)^2)/(2*((k:ℝ)+1)) ≤ x-k := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  change node k+(x^2-(k:ℝ)^2)/(2*((k:ℝ)+1)) ≤ x
  linarith

theorem increments (h : 0<d) (p : 0≤x) :
    clock (jump d x) ≤ clock x + d*x + d^2*branch x ∧
    raised d x + d*x ≤ raised d (jump d x) := by
  have r := branch_bounds p
  have z : x ≤ jump d x := le_add_of_nonneg_right (mul_nonneg h.le r.1.le)
  have f := (secant p z).1
  have g := (secant p z).2
  have v := branch_mono z
  have q := branch_bounds (p.trans z)
  change (_ - _)/(2*branch (jump d x)) ≤ _ at f
  change _ ≤ (_ - _)/(2*branch x) at g
  constructor
  · have u : (jump d x ^2-x^2)/(2*branch x) ≤ d*x+d^2*branch x := by
      rw [div_le_iff₀ (by have := r.1;positivity)]
      unfold jump
      nlinarith [sq_nonneg (d*branch x)]
    linarith
  have a : d*branch x + d*x - d*branch (jump d x) ≤
      (jump d x ^2-x^2)/(2*branch (jump d x)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) q.1)]
    have b := mul_nonneg (sub_nonneg.mpr v)
        (sub_nonneg.mpr (le_trans z q.2.1.le))
    have c := mul_nonneg h.le b
    change (d*branch x + d*x - d*branch (jump d x)) * (2*branch (jump d x)) ≤
        (x+d*branch x)^2-x^2
    nlinarith [sq_nonneg (d*branch x)]
  unfold raised
  linarith

theorem local_arc {k : ℕ} (p : 0≤b) (l : b≤x) (v : (k:ℝ)≤x) (u : x≤y) :
    b*(y-x) ≤ (b+1)*(arc k y-arc k x) := by
  rw [arc_diff,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have d : 2*b*((k:ℝ)+1) ≤ (b+1)*(y+x) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right d (sub_nonneg.mpr u)]

theorem rate_aux {a k : ℕ} (p : 0≤b) (l : b≤x) (xa : (a:ℝ)≤x)
    (xu : x≤(a:ℝ)+1) (yk : (k:ℝ)≤y) (u : x≤y) (e : a≤k) :
    b*(y-x) ≤ (b+1)*(arc k y-arc a x) := by
  induction e generalizing y with
  | refl => exact local_arc p l xa u
  | @step k e ih =>
    have h : (a:ℝ)≤k := by exact_mod_cast e
    have v : x≤(k:ℝ)+1 := by linarith
    have g := ih (y:=k+1) (by linarith) v
    rw [arc_right] at g
    have y' := local_arc (k:=k+1) (x:=((k+1:ℕ):ℝ)) p
      (by rw [Nat.cast_succ];linarith) (le_refl _) yk
    rw [arc_left,Nat.cast_succ] at y'
    linarith

theorem rate (p : 0≤b) (l : b≤x) (u : x≤y) :
    b*(y-x) ≤ (b+1)*(clock y-clock x) :=
  rate_aux p l (Nat.floor_le (p.trans l)) (Nat.lt_floor_add_one _).le
    (Nat.floor_le (p.trans (l.trans u))) u (Nat.floor_mono u)

#print axioms increments
#print axioms rate
end Late
end Crossover
