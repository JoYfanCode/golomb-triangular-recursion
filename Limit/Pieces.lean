import Limit.Floor

/-!
The continuous clock is piecewise quadratic. A secant of the clock lies
between the secants from the two extreme denominators. This suffices for
the asymptotic estimate and for inversion. No differentiability or
equidistribution of fractional parts is needed.
-/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

variable {x y : ℝ} {a b k : ℕ}

def node : ℕ → ℝ
  | 0 => 0
  | k+1 => node k + (2*(k:ℝ)+1)/(2*((k:ℝ)+1))

def arc (k : ℕ) (x : ℝ) :=
  node k + (x^2-(k:ℝ)^2)/(2*((k:ℝ)+1))

def clock (x : ℝ) := arc ⌊x⌋₊ x

@[simp] theorem arc_left (k : ℕ) : arc k k = node k := by simp [arc]
theorem arc_right (k : ℕ) : arc k (k+1) = node (k+1) := by
  rw [arc,node]
  rw [show ((k:ℝ)+1)^2-(k:ℝ)^2=2*(k:ℝ)+1 by ring]

@[simp] theorem clock_node (k : ℕ) : clock k = node k := by simp [clock]
@[simp] theorem clock_zero : clock 0 = 0 := by simp [clock,arc,node]

theorem node_bounds (k : ℕ) : (k:ℝ)/2 ≤ node k ∧ node k ≤ k := by
  induction k with
  | zero => simp [node]
  | succ k ih =>
    have v : (1:ℝ)/2 ≤ (2*(k:ℝ)+1)/(2*((k:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    have w : (2*(k:ℝ)+1)/(2*((k:ℝ)+1)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [node,Nat.cast_succ]; constructor <;> linarith

theorem arc_diff (k : ℕ) (x y : ℝ) :
    arc k y-arc k x = (y^2-x^2)/(2*((k:ℝ)+1)) := by
  unfold arc
  ring

def gap (k : ℕ) (x y : ℝ) := (y^2-x^2)/(2*((k:ℝ)+1))

theorem gap_le (e : a≤b) (l : 0≤x) (u : x≤y) : gap b x y ≤ gap a x y := by
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr (by nlinarith : x^2≤y^2)) (by positivity)
  have := Nat.cast_le (α:=ℝ) |>.mpr e
  linarith

theorem gap_add (k : ℕ) (x y z : ℝ) : gap k x z = gap k x y + gap k y z := by
  unfold gap;ring

theorem secant_aux (l : (a:ℝ)≤x) (lu : x≤(a:ℝ)+1) (r : (b:ℝ)≤y)
    (u : x≤y) (e : a≤b) :
    gap b x y ≤ arc b y-arc a x ∧ arc b y-arc a x ≤ gap a x y := by
  induction e generalizing y with
  | refl => rw [arc_diff]; exact ⟨le_rfl,le_rfl⟩
  | @step b e ih =>
    have h : (a:ℝ) ≤ b := by exact_mod_cast e
    have x0 : 0≤x := le_trans (Nat.cast_nonneg _) l
    have xy : x≤(b:ℝ)+1 := by linarith
    rw [Nat.cast_succ] at r
    have old := ih (y:=b+1) (by linarith) xy
    rw [arc_right] at old
    have f : arc (b+1) y-node (b+1) = gap (b+1) (b+1) y := by
      have t := arc_diff (b+1) ((b+1:ℕ):ℝ) y
      rw [arc_left,Nat.cast_succ] at t
      simpa only [gap,Nat.cast_succ] using t
    have v := gap_le (Nat.le_succ b) x0 xy
    have w := gap_le (Nat.le.step e) (le_trans x0 xy) r
    rw [gap_add (b+1) x (b+1) y, gap_add a x (b+1) y]
    constructor <;> linarith

theorem secant (l : 0≤x) (u : x≤y) :
    gap ⌊y⌋₊ x y ≤ clock y-clock x ∧ clock y-clock x ≤ gap ⌊x⌋₊ x y :=
  secant_aux (Nat.floor_le l) (Nat.lt_floor_add_one _).le (Nat.floor_le (l.trans u))
    u (Nat.floor_mono u)

theorem strict (l : 0≤x) (u : x<y) : clock x<clock y := by
  have v := (secant l u.le).1
  have w : 0<gap ⌊y⌋₊ x y :=
    div_pos (by nlinarith) (by positivity)
  exact sub_pos.mp (lt_of_lt_of_le w v)

#print axioms secant
#print axioms strict
end Crossover
