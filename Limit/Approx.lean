import Limit.Pieces

/-! Uniform approximation of the continuous clock by the integer potential. -/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

theorem weight (_h : 0<δ) (i : ℕ) :
    (((i / step (fl δ) i : ℕ) : ℝ)) ≤ (i:ℝ)/((fl δ i:ℝ)+1) ∧
    (i:ℝ)/((fl δ i:ℝ)+1) < ((i / step (fl δ) i : ℕ):ℝ)+1 := by
  have t := Nat.floor_eq_iff (by positivity : 0 ≤ (i:ℝ)/((fl δ i:ℝ)+1))
      (n:=i/step (fl δ) i)
  apply t.mp
  rw [show (fl δ i:ℝ)+1 = (step (fl δ) i:ℝ) by simp [step],
    Nat.floor_div_natCast]
  simp

theorem credit (h : 0<δ) (i : ℕ) :
    let x := δ*(i:ℝ)
    let y := δ*((i+1:ℕ):ℝ)
    let lo := (((i+1) / step (fl δ) (i+1) : ℕ):ℝ)
    let hi := ((i / step (fl δ) i : ℕ):ℝ)
    δ^2*(lo-1) ≤ clock y-clock x ∧ clock y-clock x ≤ δ^2*(hi+2) := by
  dsimp only
  have s := secant (x:=δ*(i:ℝ)) (y:=δ*((i+1:ℕ):ℝ)) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) h.le)
  unfold gap at s
  constructor
  · apply le_trans _ s.1
    have le := (weight h (i+1)).1
    change _ ≤ _ / (2*((fl δ (i+1):ℝ)+1))
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right le 1) (sq_nonneg δ))
    rw [Nat.cast_succ]
    field_simp
    rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α:=ℝ) (fl δ (i+1)))]
  · apply le_trans s.2
    have le := (weight h i).2
    change _ / (2*((fl δ i:ℝ)+1)) ≤ _
    have w : (i:ℝ)/((fl δ i:ℝ)+1)+1 ≤ (↑(i / step (fl δ) i : ℕ):ℝ)+2 := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left w (sq_nonneg δ))
    rw [Nat.cast_succ]
    field_simp
    rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α:=ℝ) (fl δ i))]

theorem clock_estimate_aux (h : 0<δ) (i : ℕ) :
    δ^2*((P (step (fl δ)) i:ℝ) - i) ≤ clock (δ*i) ∧
    clock (δ*i) + δ^2*((i / step (fl δ) i : ℕ):ℝ) ≤ δ^2*((P (step (fl δ)) i:ℝ) + 2*i) := by
  induction i with
  | zero => simp [P]
  | succ i ih =>
    have v := credit h i
    dsimp only at v
    rw [P,Nat.cast_add]
    rw [Nat.cast_succ] at v ⊢
    constructor <;> linarith

theorem clock_estimate (h : 0<δ) (i : ℕ) :
    δ^2*((P (step (fl δ)) i:ℝ) - i) ≤ clock (δ*i) ∧
    clock (δ*i) ≤ δ^2*((P (step (fl δ)) i:ℝ) + 2*i) := by
  have t := clock_estimate_aux h i
  exact ⟨t.1, le_trans (le_add_of_nonneg_right (by positivity)) t.2⟩

#print axioms clock_estimate
end Crossover
