import After.Full
import Limit.Audit

/-! Arithmetic form of the exact theorem, including all quantifiers
in the original finite sum and all positivity checks. -/
noncomputable section
namespace Crossover.Post
open Boundary Cross After
set_option Elab.async false
set_option maxHeartbeats 2700000
variable {m q k : ℕ} {d : ℝ}

theorem less (dp : 0<d) (x y : ℕ) : fl d x<y ↔ d*x<y := by
  unfold fl
  exact Nat.floor_lt (by positivity)

theorem ready (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (lo : d*(q-1)<1) (hi : 1≤d*q) : After.Range m q (fl d) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have gap : 2*m≤q := by
    have e : (2:ℝ)*m-1<q := lt_of_mul_lt_mul_left (small.trans_le hi) dp.le
    have w : (2:ℝ)*m<q+1 := by linarith
    have : 2*m<q+1 := by exact_mod_cast w
    omega
  have q1 : 1≤q := by omega
  have mono (i j : ℕ) (e : i≤j) : fl d i≤fl d j :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) dp.le)
  have band (i : ℕ) : fl d ((q-1)*m+(2*m-1)*i)<m+i := by
    rw [less dp,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub q1,
      Nat.cast_sub (show 1≤2*m by omega)]
    push_cast
    have a := mul_lt_mul_of_pos_right lo mp
    have b := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α:=ℝ) i)
    linarith
  refine ⟨hm,gap,mono,?_,?_,?_,?_,?_⟩
  · simpa using band 0
  · unfold fl
    apply Nat.le_floor
    rw [Nat.cast_mul,← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hi mp.le
  · have u := Nat.mul_le_mul_left q hm
    have p : 1≤fl d q := by
      unfold fl
      apply Nat.le_floor
      simpa using hi
    exact le_trans p (mono _ _ (by omega))
  · intro i i1 _
    have add : (i+1)*m-i≤(2*m-1)*i := by
      have u := Nat.mul_le_mul_right m i1
      rw [Nat.succ_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm m i]
      rw [Nat.one_mul] at u
      omega
    apply lt_of_le_of_lt (mono _ _ add)
    rw [less dp,Nat.cast_mul,Nat.cast_sub (show 1≤2*m by omega)]
    push_cast
    rw [← mul_assoc]
    simpa using mul_lt_mul_of_pos_right small (show 0<(i:ℝ) by positivity)
  intro i _
  have t := Nat.mul_le_mul_left i hm
  have w := Nat.mul_le_mul_left q hm
  have a : width q i*m-(m+i)≤(q-1)*m+(2*m-1)*i := by
    unfold width
    rw [Nat.add_mul,Nat.mul_assoc,Nat.sub_mul,Nat.sub_mul,Nat.mul_assoc,
      Nat.mul_comm m i,Nat.one_mul,Nat.one_mul]
    omega
  have b : width q i*m-(i+1)≤(q-1)*m+(2*m-1)*(i+1) := by
    rw [Nat.mul_succ (2*m-1)]
    unfold width
    rw [Nat.add_mul,Nat.mul_assoc,Nat.sub_mul,Nat.sub_mul,Nat.mul_assoc,
      Nat.mul_comm m i,Nat.one_mul,Nat.one_mul]
    omega
  exact ⟨lt_of_le_of_lt (mono _ _ a) (band i),lt_of_le_of_lt (mono _ _ b) (band (i+1))⟩

theorem exact_rows (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2) :
    Problem d m (stop m q k) (Q d m) ∧
    ∀ a, Problem d m (stop m q k) a → Predicted m q k (fl d) a := by
  have g := ready hm dp small lo hi
  have v : fl d (width q k*m)<2*m := by
    rw [less dp,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
    exact mul_lt_mul_of_pos_right cap (by positivity)
  refine ⟨(audit _ _).mp ((same dp _ _).mpr (prediction g v).1),?_⟩
  intro a law
  exact all_predictions g v ((same dp _ _).mp ((audit _ _).mpr law))

#check exact_rows
#print axioms ready
#print axioms exact_rows
end Crossover.Post
