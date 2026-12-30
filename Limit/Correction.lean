import Limit.Profile
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A logarithmic correction for the limiting profile. This is a
statement about the profile, not about n→∞ at a fixed positive delta. -/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

variable {t x : ℝ}

theorem log_cell (h : 0<x) :
    1/(x+1) ≤ Real.log (x+1)-Real.log x ∧
    Real.log (x+1)-Real.log x ≤ 1/x := by
  have b := Real.log_le_sub_one_of_pos (by positivity : 0<(x+1)/x)
  have c := Real.log_le_sub_one_of_pos (by positivity : 0<x/(x+1))
  rw [Real.log_div (by positivity) h.ne',show (x+1)/x-1=1/x by field_simp] at b
  rw [Real.log_div h.ne' (by positivity),show x/(x+1)-1= -(1/(x+1)) by field_simp] at c
  exact ⟨by linarith,b⟩

theorem harmonic_bounds (k : ℕ) :
    Real.log ((k:ℝ)+1) ≤ harmonic k ∧ harmonic k ≤ Real.log ((k:ℝ)+1)+1-1/((k:ℝ)+1) := by
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
    have := log_cell (x:=k+1) (by positivity)
    rw [harmonic,Nat.cast_succ]
    constructor <;> linarith

theorem clock_bounds (l : 0≤x) :
    (⌊x⌋₊:ℝ) ≤ x ∧ x<(⌊x⌋₊:ℝ)+1 ∧ node ⌊x⌋₊ ≤ clock x ∧ clock x<node (⌊x⌋₊+1) := by
  let k := ⌊x⌋₊
  have a : (k:ℝ)≤x := Nat.floor_le l
  have b : x<(k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨a,b,?_,?_⟩
  · rw [← clock_node]
    rcases a.eq_or_lt with e|e
    · exact (congrArg clock e).le
    exact (strict (Nat.cast_nonneg _) e).le
  rw [← clock_node,Nat.cast_succ]
  exact strict l b

theorem correction (h : 1≤t) :
    |profile t - t - Real.log t/2| ≤ 3 := by
  obtain ⟨p,v⟩ := profile_spec (show 0≤t by linarith)
  let k := ⌊profile t⌋₊
  obtain ⟨l,u,b,c⟩ := clock_bounds p
  have upper : (k:ℝ) ≤ 2*t := by
    change node k ≤ _ at b
    linarith [(node_bounds k).1]
  have low : t < (k:ℝ)+1 := by
    change _ < node (k+1) at c
    have := (node_bounds (k+1)).2
    rw [Nat.cast_succ] at this
    linarith
  have p1 : 0<t := by linarith
  have e := Real.log_le_log p1 low.le
  have f := Real.log_le_log (by positivity : 0<(k:ℝ)+1) (by linarith : (k:ℝ)+1≤3*t)
  rw [Real.log_mul (by norm_num) p1.ne'] at f
  have r := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have a := harmonic_bounds k
  change node k ≤ _ at b
  change _ < node (k+1) at c
  change (k:ℝ)≤_ at l
  change _<(k:ℝ)+1 at u
  rw [breakpoint] at b
  rw [breakpoint,harmonic,Nat.cast_succ] at c
  have y : 0≤1/((k:ℝ)+1) := by positivity
  rw [abs_le]
  constructor <;> linarith

#print axioms harmonic_bounds
#print axioms correction
end Crossover
