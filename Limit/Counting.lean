import Limit.Switch
import After.Count

/-! Exact count of drops on every completed segment of the second strip.
A complementary unit defect can disappear in only one row. -/
noncomputable section
namespace Crossover.Post
open Boundary Cross After
set_option Elab.async false
set_option maxHeartbeats 3200000
variable {m q k : ℕ} {d : ℝ}

theorem unique_switch (g : After.Range m q (fl d)) (dp : 0<d) :
    Single m q (limitRows m q d) (fl d) := by
  intro i
  refine ⟨explicit_length g dp i,?_⟩
  intro h
  have b := (unit_iff g dp i).1 h
  have x := pilot g dp
  have u : i<limitRows m q d+1 := by exact_mod_cast b.1.trans_le x.2
  have v : limitRows m q d < i+1 := by
    have e : (limitRows m q d:ℝ)<(i:ℝ)+1 := by linarith
    exact_mod_cast e
  omega

theorem count (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2) :
    let w := limitRows m q d
    drops m q (fl d) (k+1)+Offsets.tri (k+1-w)+omitted w (fl d) m q (k+1) =
      Offsets.tri (k+1)+(k+1) := by
  have g := ready hm dp small lo hi
  have v : fl d (width q k*m)<2*m := by
    rw [less dp,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
    exact mul_lt_mul_of_pos_right cap (by positivity)
  exact sum_exact g v (unique_switch g dp)

def threshold (m : ℕ) : ℝ := (After.size m:ℝ)/(2*m)

theorem weight_half (hm : 2≤m) :
    0≤threshold m ∧ threshold m≤1/2 := by
  have v : After.size m≤m := by unfold After.size;omega
  unfold threshold
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  have l : (After.size m:ℝ)≤m := by exact_mod_cast v
  linarith

theorem switch_error (g : After.Range m q (fl d)) (dp : 0<d)
    (lo : d*(q-1)<1) (hi : 1≤d*q) :
    |d*limitRows m q d-threshold m|≤d := by
  have hm := g.many
  have mp : 0<(m:ℝ) := by positivity
  have x := pilot g dp
  unfold cut at x
  have l := (lt_div_iff₀ (by positivity)).mp x.1
  have u := (div_le_iff₀ (by positivity)).mp x.2
  have y : (After.size m:ℝ)≤(m:ℝ) := by
    exact_mod_cast (show After.size m≤m by unfold After.size;omega)
  have p := mul_le_mul_of_nonneg_left y dp.le
  have v := mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) (After.size m))
  have a := mul_lt_mul_of_pos_right lo mp
  have b := mul_le_mul_of_nonneg_right hi mp.le
  unfold threshold
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

theorem tri_real (n : ℕ) :
    2*(Offsets.tri n:ℝ)=(n:ℝ)^2-n := by
  cases n with
  | zero => simp [Offsets.tri]
  | succ k =>
    have t := Offsets.double_tri (k+1)
    rw [Nat.add_sub_cancel] at t
    have x : 2*(Offsets.tri (k+1):ℝ)=((k:ℝ)+1)*k := by exact_mod_cast t
    rw [x,Nat.cast_add_one];ring

theorem identity_count (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2) :
    let w := limitRows m q d
    let i := k+1
    let u : ℝ := d*i
    let v : ℝ := d*((i-w:ℕ):ℝ)
    let e : ℝ := omitted w (fl d) m q i
    2*d^2*(drops m q (fl d) i:ℝ)=u^2-v^2+d*(u+v)-2*d^2*e := by
  let i := k+1
  let w := limitRows m q d
  have h : (drops m q (fl d) i:ℝ)+Offsets.tri (i-w)+omitted w (fl d) m q i =
      (Offsets.tri i:ℝ)+i := by exact_mod_cast (count hm dp small lo hi cap)
  have e : 2*(drops m q (fl d) i:ℝ)= (i:ℝ)^2-((i-w:ℕ):ℝ)^2+i+
      ((i-w:ℕ):ℝ)-2*omitted w (fl d) m q i := by
    linarith [tri_real i,tri_real (i-w)]
  dsimp only
  rw [mul_comm 2 (d^2),mul_assoc,e]
  ring

#print axioms count
#print axioms switch_error
#print axioms identity_count
end Crossover.Post
