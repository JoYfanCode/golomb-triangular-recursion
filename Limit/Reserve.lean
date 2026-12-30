import Limit.Floor

/-! A polynomial error envelope for continuation from the chain. -/
noncomputable section
namespace Crossover.Quartic
set_option Elab.async false
set_option maxHeartbeats 3200000
variable {d s t x y h v : ℝ}

def a0 : ℝ := 1/1024
def κ : ℝ := 1000000000
def factor (d x : ℝ) := κ*d*x
def poly (d x : ℝ) := κ*d*x^2*(1+10*factor d x)
def err (d s : ℝ) := poly d (s-a0)

theorem a0_pos : 0 < a0 := by unfold a0; norm_num
theorem k_pos : 0 < κ := by unfold κ; norm_num

theorem err_mono (dp : 0<d) (lo : a0≤s) (e : s≤t) : err d s ≤ err d t := by
  have p := k_pos
  have z : 0≤s-a0 := by linarith
  have z' : 0≤t-a0 := by linarith
  unfold err poly factor
  gcongr

theorem err_size (dp : 0<d) (base : 1/512≤s) (cap : d*s≤1/1000000000000) :
    10*d ≤ err d s ∧ err d s ≤ s/256 ∧
    err d s ≤ 2*factor d (s-a0)*(s-a0) := by
  have p := k_pos
  let x := s-a0
  have lo : a0 ≤ x := by unfold x a0;linarith
  have xp := lt_of_lt_of_le a0_pos lo
  have tiny : factor d x ≤ 1/1000 := by
    unfold factor κ x a0
    linarith
  have pos : 0 < factor d x := by unfold factor;positivity
  have form : err d s = x*factor d x*(1+10*factor d x) := by
    change poly d x=_
    unfold poly factor;ring
  have first : 10*d ≤ x*factor d x := by
    have lx : 1≤1024*x := by
      rw [mul_comm]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<1024)).mp lo
    have big := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by norm_num) lx) dp.le
    unfold factor κ
    linarith only [big,dp]
  have t := mul_le_mul_of_nonneg_left (show 1+10*factor d x≤2 by linarith)
    (mul_nonneg xp.le pos.le)
  rw [form]
  constructor
  · exact first.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have sx : x≤s := sub_le_self _ a0_pos.le
  have small := mul_le_mul_of_nonneg_left (show 1000*factor d x≤1 by linarith) xp.le
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<256)]
    linarith only [small,t,sx,xp]
  · change _ ≤ 2*factor d x*x
    linarith only [t]

theorem slope (dp : 0<d) (xp : 0<x) (hp : 0≤h) (small : h≤100*d*x)
    (low : 1000*d≤factor d x) (hi : factor d x≤1/1000) :
    κ*d*h*x*(2+29*factor d x) ≤ poly d x-poly d (x-h) := by
  have p := k_pos
  have a : h ≤ x*factor d x/10 := by
    linarith [mul_le_mul_of_nonneg_right low xp.le]
  have z := mul_le_mul_of_nonneg_left hi hp
  have delta : 0≤ x*factor d x - h - 30*factor d x*h + 10*κ*d*h^2 := by
    linarith [show 0≤10*κ*d*h^2 by positivity]
  have rem := mul_nonneg (show 0≤κ*d*h by positivity) delta
  unfold poly factor at *
  linarith

theorem gain (dp : 0<d) (xp : a0≤x) (hp : 0≤h) (small : h≤100*d*x)
    (hi : factor d x≤1/1000)
    (large : d*(x*(1-2*factor d x)+a0/2) ≤ h) :
    2*d*poly d x+d^2*(2*x+4) ≤ poly d x-poly d (x-h) := by
  have p := k_pos
  have x0 := lt_of_lt_of_le a0_pos xp
  have low : 1000*d≤factor d x := by
    have := mul_le_mul_of_nonneg_left xp dp.le
    unfold a0 at this
    unfold factor κ
    linarith
  have vs : 0≤factor d x := by linarith
  have base : 2*x+4≤κ*x*a0 := by
    unfold κ a0
    unfold a0 at xp
    linarith
  have k : 2*(1+10*factor d x) ≤ (1-2*factor d x)*(2+29*factor d x) := by
    linarith [mul_le_mul_of_nonneg_left hi vs]
  have chk : 2*x*(1+10*factor d x)+a0 ≤
      (x*(1-2*factor d x)+a0/2)*(2+29*factor d x) := by
    linarith [mul_le_mul_of_nonneg_left k x0.le,mul_nonneg a0_pos.le vs]
  have h1 := mul_le_mul_of_nonneg_left chk dp.le
  have h2 := mul_le_mul_of_nonneg_right large (by positivity : 0≤2+29*factor d x)
  have h3 : d*(2*x*(1+10*factor d x)+a0) ≤ h*(2+29*factor d x) := by linarith
  apply le_trans _ (slope dp x0 hp small low hi)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0≤κ*d*x by positivity)
  have h5 := mul_le_mul_of_nonneg_left base (sq_nonneg d)
  unfold poly
  linarith

theorem reserve (dp : 0<d) (tiny : d≤1/1000000) (base : 1/256≤s)
    (cap : d*s≤1/1000000000000) (lo : s-d^2-err d s ≤ y)
    (up : y≤s+1/16+err d s) :
    1/512≤s-d*y ∧ s-d*y<s ∧
    (1+d)*err d (s-d*y) + d*err d s + d^2*(2*s+3) ≤ err d s := by
  have x : a0≤s-a0 := by unfold a0;linarith
  obtain ⟨_,u,f⟩ := err_size dp (by linarith : 1/512≤s) cap
  have dt : d^2≤a0/2 := by
    unfold a0
    linarith [mul_self_le_mul_self dp.le tiny]
  have yp : 0 < y := by unfold a0 at dt;linarith
  have sm : y≤100*(s-a0) := by unfold a0;linarith
  have stop : d*y ≤ s/2 := by
    have a := mul_le_mul_of_nonneg_left sm dp.le
    have b := mul_le_mul_of_nonneg_right tiny (show 0≤s-a0 by linarith [a0_pos])
    unfold a0 at *
    linarith
  have pos := mul_pos dp yp
  have lb : s-a0-(d*y) = (s-d*y)-a0 := by ring
  have high : factor d (s-a0)≤1/1000 := by unfold factor κ a0;linarith
  have large : (s-a0)*(1-2*factor d (s-a0))+a0/2 ≤ y := by linarith
  have a := gain dp x pos.le (by linarith [mul_le_mul_of_nonneg_left sm dp.le])
    high (mul_le_mul_of_nonneg_left large dp.le)
  rw [lb] at a
  change 2*d*err d s+d^2*(2*(s-a0)+4) ≤ err d s-err d (s-d*y) at a
  have mono := err_mono dp (show a0≤s-d*y by unfold a0;linarith)
    (show s-d*y≤s by linarith)
  have v := mul_le_mul_of_nonneg_left mono dp.le
  have dt' := mul_le_mul_of_nonneg_left (show 2*a0≤1 by unfold a0;norm_num) (sq_nonneg d)
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms err_size
#print axioms reserve
end Crossover.Quartic
