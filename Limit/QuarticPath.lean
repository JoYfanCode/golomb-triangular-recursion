import Limit.QuarticMain
import Limit.Sharp

/-! For a projection mean, every value lies on one discrete orbit.
    At a bounded positive cubic time, its gaps obstruct replacing
    d*t → 0 by boundedness in the uniform constant-term estimate. -/
noncomputable section
namespace Crossover.Quartic.Gaps
open Boundary Cross Late
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {d u : ℝ} {m i k n : ℕ}

def observe (j : Fin m) (x : Vec m) : ℝ := x j

theorem member (j : Fin m) : Mean (observe j) := by
  refine ⟨?_,?_⟩
  · intro x l r _ p
    exact ⟨Nat.cast_le.mpr (p j).1,Nat.cast_le.mpr (p j).2⟩
  intro x y _ _ p
  exact Nat.cast_le.mpr (p j)

def orbit (d : ℝ) : ℕ → ℝ
  | 0 => d
  | t+1 => jump d (orbit d t)

theorem one_path (dp : 0<d) (j : Fin m) {a : ℕ → ℕ}
    (law : LegalTo (scaled d (observe j)) a n) (il : 1 ≤ i) (ih : i≤n) :
    ∃ k, d*a i=orbit d k := by
  induction i using Nat.strongRecOn with
  | ind i rec =>
    by_cases sm : i≤m
    · exact ⟨0,by rw [law.initial i il sm,Nat.cast_one,mul_one,orbit]⟩
    have e : m < i := by omega
    obtain ⟨l,r⟩ := law.legal i e ih j
    obtain ⟨k,h⟩ := rec _ r l (by omega)
    refine ⟨k+1,?_⟩
    rw [orbit,← h,law.update _ e ih]
    change d*((⌊(1+d)*(a (address a i j):ℝ)⌋₊+1:ℕ):ℝ)=_
    rw [jump_floor dp]
    unfold jump branch step fl
    push_cast
    ring

theorem rise (dp : 0<d) (i : ℕ) : orbit d i+d≤orbit d (i+1) := by
  rw [orbit]
  unfold jump branch
  linarith [show 0≤d*(⌊orbit d i⌋₊:ℝ) by positivity]

theorem mono (dp : 0<d) : Monotone (orbit d) :=
  monotone_nat_of_le_succ (fun i => (le_add_of_nonneg_right dp.le).trans (rise dp i))

theorem choose_gap (dp : 0<d) (tiny : d≤1/1000) :
    ∃ u : ℝ, 1≤d*u ∧ d*u≤1+4*d ∧ ∀ k, 1/2≤|orbit d k-u| := by
  have large (j : ℕ) : (j:ℝ)*d≤orbit d j := by
    induction j with
    | zero => rw [orbit,Nat.cast_zero,zero_mul];exact dp.le
    | succ i ih => rw [Nat.cast_succ];linarith [rise dp i]
  have reach : ∃ k : ℕ, 1≤d*orbit d k := by
    obtain ⟨k,t⟩ := exists_nat_gt (1/d^2)
    rw [div_lt_iff₀ (by positivity)] at t
    exact ⟨k,by linarith [mul_le_mul_of_nonneg_left (large k) dp.le]⟩
  let k := Nat.find reach
  have ok : 1≤d*orbit d k := Nat.find_spec reach
  have pos : 0<k := by
    by_contra! h
    rw [show k=0 by omega,orbit] at ok
    nlinarith
  have p := Nat.find_min reach (show k-1<k by omega)
  have cut (i : ℕ) (u : ℝ) (h : d*orbit d i≤u) :
      d*orbit d (i+1) ≤ u+d*(u+d) := by
    have l := (mono dp (Nat.zero_le i))
    rw [orbit] at l
    have z := (branch_bounds (dp.le.trans l)).2.2
    have f : d*branch (orbit d i)≤u+d := by
      linarith [mul_le_mul_of_nonneg_left z dp.le]
    rw [orbit]
    unfold jump
    linarith [mul_le_mul_of_nonneg_left f dp.le]
  have b := cut (k-1) 1 (by linarith)
  rw [Nat.sub_add_cancel pos] at b
  have b' := cut k (1+2*d) (by nlinarith)
  have inc : orbit d k+1≤orbit d (k+1) := by
    have l := mono dp (Nat.zero_le k)
    rw [orbit] at l
    have q := (branch_bounds (dp.le.trans l)).2.1
    rw [orbit]
    unfold jump
    linarith [mul_le_mul_of_nonneg_left q.le dp.le]
  refine ⟨orbit d k+1/2,by linarith,by nlinarith,?_⟩
  intro i
  rcases le_or_gt i k with l|l
  · exact le_trans (by linarith [mono dp l]) (neg_le_abs _)
  exact le_trans (by linarith [mono dp (show k+1 ≤ i by omega)]) (le_abs_self _)

#print axioms one_path
#print axioms choose_gap
end Crossover.Quartic.Gaps
