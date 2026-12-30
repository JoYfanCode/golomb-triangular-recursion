import Limit.Counting

/-! A uniform finite estimate for the density of strict decreases.
Its value is positive although the macroscopic profile is increasing. -/
noncomputable section
namespace Crossover.Post
open Boundary Cross After
set_option Elab.async false
set_option maxHeartbeats 3700000
variable {m q k : ℕ} {d u v x y : ℝ}

def area (c u : ℝ) := (u^2-(max 0 (u-c))^2)/2

theorem clip_diff (b : |x-y|≤d) : |max 0 x-max 0 y|≤d := by
  rw [abs_le] at b ⊢
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [max_eq_right hx,max_eq_right hy];exact b
  · rw [max_eq_right hx,max_eq_left hy];constructor <;> linarith
  · rw [max_eq_left hx,max_eq_right hy];constructor <;> linarith
  rw [max_eq_left hx,max_eq_left hy];constructor <;> linarith

theorem square_diff (lo : 0≤x) (hi : x≤1) (lo' : 0≤y) (hi' : y≤1)
    (b : |x-y|≤d) : |x^2-y^2|≤2*d := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg lo lo')]
  calc
    _ ≤ 2*|x-y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by linarith

theorem elapsed (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2) :
    0≤d*((k+1:ℕ):ℝ) ∧ d*((k+1:ℕ):ℝ)≤1 ∧ d≤1/2 := by
  have two : (2:ℝ)≤m := by exact_mod_cast hm
  have du : d≤1/2 := by nlinarith
  unfold width at cap
  push_cast at cap ⊢
  exact ⟨by positivity,by linarith,du⟩

theorem price (x y e : ℝ) (dp : 0<d) (du : d≤1/2)
    (lx : 0≤x) (ux : x≤1) (ly : 0≤y) (uy : y≤1)
    (le : 0≤e) (ue : e≤1) :
    |d*(x+y)-2*d^2*e|≤2*d := by
  have t := mul_le_mul_of_nonneg_left ue (sq_nonneg d)
  have w := mul_nonneg (sq_nonneg d) le
  rw [abs_le]
  constructor <;> nlinarith

theorem density (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2) :
    |d^2*(drops m q (fl d) (k+1):ℝ)-
      area (threshold m) (d*((k+1:ℕ):ℝ))|≤2*d := by
  let i := k+1
  let w := limitRows m q d
  let u : ℝ := d*i
  let v : ℝ := d*((i-w:ℕ):ℝ)
  let e : ℝ := omitted w (fl d) m q i
  have g := ready hm dp small lo hi
  obtain ⟨lu,uu,du⟩ := elapsed hm dp small hi cap
  have b := weight_half hm
  have lv : 0≤v := by unfold v;positivity
  have uv : v≤1 := le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sub_le i w)) dp.le) uu
  have le : 0≤e := by unfold e;positivity
  have ue : e≤1 := by
    unfold e
    exact_mod_cast (show omitted w (fl d) m q i≤1 by unfold omitted;split <;> omega)
  have z : v=max 0 (u-d*w) := by
    unfold v u
    by_cases sm : w ≤ i
    · rw [Nat.cast_sub sm,mul_sub,max_eq_right (by exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sm) dp.le))]
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,mul_zero,
      max_eq_left (by exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) dp.le))]
  have err := switch_error g dp lo hi
  have ne : |v-max 0 (u-threshold m)|≤d := by
    rw [z]
    apply clip_diff
    rw [show u-d*w-(u-threshold m)=-(d*w-threshold m) by ring,abs_neg]
    exact err
  have sq := square_diff lv uv (le_max_left 0 (u-threshold m))
    (max_le (by norm_num) (by change u≤1 at uu;linarith [b.1])) ne
  have ex := price u v e dp du lu uu lv uv le ue
  have f : 2*d^2*(drops m q (fl d) i:ℝ)=u^2-v^2+d*(u+v)-2*d^2*e :=
    identity_count hm dp small lo hi cap
  change |d^2*(drops m q (fl d) i:ℝ)-area (threshold m) u|≤2*d
  unfold area
  rw [abs_le] at ex sq ⊢
  constructor <;> linarith

theorem area_err {c : ℝ} (hc : 0≤c)
    (lu : 0≤u) (uu : u≤1) (lv : 0≤v) (uv : v≤1) (e : |u-v|≤d) :
    |area c u-area c v|≤2*d := by
  have b := square_diff lu uu lv uv e
  have y := square_diff (le_max_left 0 (u-c)) (max_le (by norm_num) (by linarith))
    (le_max_left 0 (v-c)) (max_le (by norm_num) (by linarith))
    (clip_diff (show |u-c-(v-c)|≤d by simpa [sub_sub_sub_cancel_right] using e))
  unfold area
  rw [abs_le] at b y ⊢
  constructor <;> linarith

theorem last_rows (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2)
    (last : 2≤d*(width q (k+1):ℝ)) :
    |d^2*(drops m q (fl d) (k+1):ℝ)-
       (threshold m-(threshold m)^2)/2|≤4*d := by
  have a := density hm dp small lo hi cap
  obtain ⟨lu,uu,_⟩ := elapsed hm dp small hi cap
  have h : |d*((k+1:ℕ):ℝ)-(1/2)|≤d := by
    unfold width at cap last
    push_cast at cap last ⊢
    rw [abs_le]
    constructor <;> linarith
  have c := weight_half hm
  have t := area_err c.1 lu uu (by norm_num) (by norm_num) h
  have s : area (threshold m) (1/2)=(threshold m-(threshold m)^2)/2 := by
    rw [area,max_eq_right (by linarith [c.2])];ring
  rw [s] at t
  rw [abs_le] at a t ⊢
  constructor <;> linarith

theorem three (dp : 0<d) (small : d<1/5)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2)
    (last : 2≤d*(width q (k+1):ℝ)) :
    |d^2*(drops 3 q (fl d) (k+1):ℝ)-1/9|≤4*d := by
  have c := last_rows (m:=3) (by decide) dp (by norm_num;linarith) lo hi cap last
  have z : threshold 3=1/3 := by norm_num [threshold,After.size]
  rw [z] at c
  norm_num at c ⊢
  exact c

#print axioms density
#print axioms last_rows
#print axioms three
end Crossover.Post
