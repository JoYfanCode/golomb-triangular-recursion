import Cross.Anchor
import Limit.Beyond

/-! The integer chain stays locked up to a fixed multiple of d^(-3).
On its last strip one common vertical translation gives O(d) error. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Cross.Rungs Real
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {d : ℝ} {S Z m i R : ℕ} {z U : ℕ → ℕ}

def τ (d : ℝ) (i : ℕ) := d^3*i
def Y (d : ℝ) (i : ℕ) := d^2*i
def bias (d : ℝ) (z U : ℕ → ℕ) (i : ℕ) := Y d (z i) - τ d (U i)

theorem τ_mono (p : 0<d) {i j : ℕ} (h : i≤j) : τ d i ≤ τ d j :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)
theorem Y_mono {i j : ℕ} (h : i≤j) : Y d i ≤ Y d j :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (sq_nonneg d)

structure Seed (d : ℝ) (z U : ℕ → ℕ) (Z S : ℕ) : Prop where
  pos : 0<d
  tiny : d≤1/1000000
  zlo : 1/8 ≤ d*Z
  zhi : d*Z ≤ 1/4
  bottom : d^2*S ≤ 1/16
  rule : Chain (step (fl d)) z U Z S

namespace Seed
variable (s : Seed d z U Z S)
include s

theorem basic (i : ℕ) : 1/8 ≤ d*z i := s.zlo.trans <|
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.rule.above i)) s.pos.le

theorem step_size (i : ℕ) :
    d*z i ≤ (z (i+1):ℝ)-z i ∧ (z (i+1):ℝ)-z i ≤ d*z i+1 := by
  have p := s.pos
  have low := Nat.lt_floor_add_one (d*(z i:ℝ))
  have hi := Nat.floor_le (by positivity : 0≤d*(z i:ℝ))
  rw [s.rule.nextHeight]
  unfold step fl
  push_cast
  constructor <;> linarith

theorem clock (i : ℕ) : τ d (U (i+1)) = τ d (U i) + d*Y d (z i) := by
  rw [s.rule.tick]
  unfold τ Y
  push_cast
  ring

theorem change (i : ℕ) :
    0 ≤ bias d z U (i+1)-bias d z U i ∧
    bias d z U (i+1)-bias d z U i ≤ d^2 := by
  obtain ⟨l,u⟩ := s.step_size i
  unfold bias
  rw [s.clock]
  unfold Y
  constructor
  · linarith [mul_le_mul_of_nonneg_left l (sq_nonneg d)]
  · linarith [mul_le_mul_of_nonneg_left u (sq_nonneg d)]

theorem positive (i : ℕ) : 0 ≤ bias d z U i := by
  induction i with
  | zero =>
    unfold bias Y τ
    rw [s.rule.height,s.rule.origin]
    linarith [mul_le_mul_of_nonneg_left s.zlo s.pos.le,
      mul_le_mul_of_nonneg_left s.bottom s.pos.le,s.pos]
  | succ i ih => linarith [(s.change i).1]

theorem coarse (i : ℕ) : Y d (z i) ≤ d/4+9*τ d (U i) := by
  have p := s.pos
  induction i with
  | zero =>
    rw [s.rule.height]
    unfold τ Y
    linarith [mul_le_mul_of_nonneg_left s.zhi p.le,
      show 0≤d^3*(U 0:ℝ) by positivity]
  | succ i ih =>
    rw [s.clock]
    have hi : (z (i+1):ℝ)-z i ≤ 9*d*z i := by linarith [(s.step_size i).2,s.basic i]
    unfold Y at *
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg d)]

theorem origin : τ d S ≤ d/16 := by
  unfold τ
  linarith [mul_le_mul_of_nonneg_left s.bottom s.pos.le]

theorem threshold : ∃ R, 1/256 ≤ τ d (U R) ∧ τ d (U R) ≤ 1/256+d ∧
    ∀ i, i<R → τ d (U i)<1/256 := by
  have p := s.pos
  have reach : ∃ i, 1/256 ≤ τ d (U i) := by
    obtain ⟨i,hi⟩ := exists_nat_gt ((1/256)/d^3)
    rw [div_lt_iff₀ (by positivity)] at hi
    have le : i≤U i := by
      clear hi
      induction i with
      | zero => omega
      | succ i ih =>
        rw [s.rule.tick]
        have := s.rule.above i
        have := s.rule.start
        omega
    exact ⟨i,le_trans (by unfold τ;linarith : 1/256≤τ d i) (τ_mono p le)⟩
  let r := Nat.find reach
  have top : 1/256 ≤ τ d (U r) := Nat.find_spec reach
  have low (i : ℕ) (hi : i<r) : τ d (U i)<1/256 :=
    lt_of_not_ge (Nat.find_min reach hi)
  refine ⟨r,top,?_,low⟩
  have small := s.tiny
  have rp : r≠0 := by
    intro e
    rw [e,s.rule.origin] at top
    linarith [s.origin]
  have h := low (r-1) (by omega)
  have f : Y d (z (r-1)) ≤ 1 := by linarith [s.coarse (r-1)]
  have t := s.clock (r-1)
  rw [Nat.sub_add_cancel (by omega : 1≤r)] at t
  linarith [mul_le_mul_of_nonneg_left f p.le]

theorem gap (dm : d*m ≤ 1/64) (stop : τ d (U R) ≤ 1/256+d) :
    Close z Z m R := by
  intro i hi
  have p := s.pos
  have t := (τ_mono p (s.rule.later hi.le)).trans stop
  have v := s.coarse i
  unfold Y at v
  have small := s.tiny
  have step := mul_le_mul_of_nonneg_left (s.step_size i).2 p.le
  have e : (z (i+1):ℝ)+m ≤ z i+Z+1 := by
    apply le_of_mul_le_mul_left _ p
    linarith [s.zlo]
  exact_mod_cast e

end Seed
#print axioms Seed.threshold
#print axioms Seed.gap
end Crossover.Quartic
