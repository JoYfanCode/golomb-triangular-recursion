import Limit.Pieces
import Mathlib.Data.Real.Sqrt

/-!
Explicit inversion. The kth breakpoint is k minus half the kth
harmonic number. The unique nonnegative inverse is denoted by profile.
-/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

variable {x y t : ℝ} {k : ℕ}

def harmonic : ℕ → ℝ
  | 0 => 0
  | k+1 => harmonic k + 1/((k:ℝ)+1)

theorem breakpoint (k : ℕ) : node k = k - harmonic k/2 := by
  induction k with
  | zero => simp [node,harmonic]
  | succ k ih =>
    rw [node,harmonic,ih,Nat.cast_succ]
    field_simp
    ring

theorem band (h : 0≤t) : ∃ k, node k ≤ t ∧ t < node (k+1) := by
  obtain ⟨k,e⟩ := exists_nat_gt (2*t)
  have f : t<node k := by linarith [(node_bounds k).1]
  obtain ⟨i,_,v,w⟩ := Boundary.least (fun i => t<node i) f
  cases i with
  | zero => simp [node] at v;linarith
  | succ i => exact ⟨i,le_of_not_gt (w i (by omega)),v⟩

def formula (k : ℕ) (t : ℝ) :=
  Real.sqrt ((k:ℝ)^2 + 2*((k:ℝ)+1)*(t-node k))

theorem formula_spec (l : node k≤t) (r : t<node (k+1)) :
    0≤formula k t ∧ clock (formula k t)=t ∧ ⌊formula k t⌋₊=k := by
  have pos : 0≤formula k t := Real.sqrt_nonneg _
  have s : formula k t ^2 = (k:ℝ)^2+2*((k:ℝ)+1)*(t-node k) :=
    Real.sq_sqrt (by have := sub_nonneg.mpr l; positivity)
  have v : (k:ℝ)≤formula k t := by
    have := mul_nonneg (by positivity : 0≤2*((k:ℝ)+1)) (sub_nonneg.mpr l)
    nlinarith
  rw [node] at r
  have z : t-node k < (2*(k:ℝ)+1)/(2*((k:ℝ)+1)) := by linarith
  rw [lt_div_iff₀ (by positivity)] at z
  have u : formula k t < (k:ℝ)+1 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have idx := (Nat.floor_eq_iff pos).2 ⟨v,u⟩
  refine ⟨pos,?_,idx⟩
  rw [clock,idx,arc,s]
  field_simp

def profile (t : ℝ) := if p : 0≤t then formula (band p).choose t else 0

theorem profile_spec (h : 0≤t) : 0≤profile t ∧ clock (profile t) = t := by
  rw [profile,dif_pos h]
  have v := (band h).choose_spec
  have w := formula_spec v.1 v.2
  exact ⟨w.1,w.2.1⟩

theorem unique (l : 0≤x) (r : 0≤y) (eq : clock x=clock y) : x=y := by
  rcases lt_trichotomy x y with u|u|u
  · have := strict l u;linarith
  · exact u
  have := strict r u;linarith

theorem inverse_formula (h : 0≤t) (l : node k≤t) (r : t<node (k+1)) :
    profile t = formula k t := by
  have x := profile_spec h
  have y := formula_spec l r
  exact unique x.1 y.1 (x.2.trans y.2.1.symm)

theorem at_node (k : ℕ) : profile (node k)=k := by
  have p := profile_spec (show 0≤node k by
    linarith [(node_bounds k).1, Nat.cast_nonneg (α:=ℝ) k])
  exact unique p.1 (Nat.cast_nonneg k) (p.2.trans (clock_node k).symm)

theorem lower_rate (l : 0≤x) (u : x≤y) (r : 1/4≤y) :
    y-x ≤ 10*(clock y-clock x) := by
  have a := (secant l u).1
  have v : y-x ≤ 10*gap ⌊y⌋₊ x y := by
    unfold gap
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have b : 2*((⌊y⌋₊:ℝ)+1) ≤ 10*(y+x) := by
      linarith [Nat.floor_le (l.trans u)]
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr u)]
  linarith

theorem large_time (l : 0≤x) (u : 1/32≤t) :
    |x-profile t| ≤ 10*|clock x-t| := by
  obtain ⟨p,v⟩ := profile_spec (show 0≤t by linarith)
  have b : 1/4 ≤ profile t := by
    by_contra! h
    have u1 := strict p h
    have c : clock (1/4) = 1/32 := by
      have z : ⌊(1/4:ℝ)⌋₊ = 0 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
      rw [clock,z,arc,node]; norm_num
    linarith
  rw [abs_le]
  rcases le_total x (profile t) with e|e
  · have := lower_rate l e b
    constructor <;> linarith [neg_le_abs (clock x-t), abs_nonneg (clock x-t)]
  have := lower_rate p e (b.trans e)
  constructor <;> linarith [le_abs_self (clock x-t),abs_nonneg (clock x-t)]

#print axioms breakpoint
#print axioms inverse_formula
#print axioms large_time
end Crossover
