import Limit.Clocks
import Limit.Allowance
/-! A call compares a lag height and the older height selected by it.
Both can fluctuate. The clock estimates pay for their full separation. -/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

structure Band (d μ t x : ℝ) : Prop where
  pos : 0≤x
  upper : clock x ≤ t + budget μ t
  lower : t ≤ raised d x + budget μ t

structure Near (μ t x : ℝ) : Prop where
  pos : t/2 ≤ x
  cap : x≤3*t
  bottom : t-2*budget μ t≤x
  top : clock x≤t+budget μ t
  bottomTime : t≤clock x+budget μ t+14*unit μ t

theorem LateTime.bounds (h : LateTime d μ t) (u0 : u≤t) (l : t-u≤3*(d*t))
    (p : Band d μ u x) : Near μ t x := by
  have t0 := h.initial
  have dp := h.pos
  have d0 := h.space.1
  have old := budget_mono d0.le u0
  obtain ⟨a,_,b,r,c,_⟩ := h.size
  obtain ⟨v,w⟩ := coarse p.pos
  have y := p.upper
  have z := p.lower
  have cap : x≤3*t := by linarith
  have charge : d*branch x ≤ 4*(d*t) := by
    have := (branch_bounds p.pos).2.2
    exact le_trans (mul_le_mul_of_nonneg_left (show branch x≤4*t by linarith) dp.le)
      (by linarith)
  unfold raised at z
  have dt : 0≤d*t := mul_nonneg dp.le h.space.2.1.le
  constructor <;> linarith

theorem LateTime.close (h : LateTime d μ t) (a : Near μ t x) (b : Near μ t y) :
    y-x≤2*budget μ t+32*unit μ t := by
  have t0 := h.initial
  obtain ⟨p,_,_,_,_,f⟩ := h.size
  by_cases e : x≤y
  · have r := rate (by linarith : 0≤t/2) a.pos e
    have w : clock y-clock x ≤ 2*budget μ t+14*unit μ t := by
      linarith [b.top,a.bottomTime]
    have z := mul_le_mul_of_nonneg_left w (show 0≤t/2+1 by linarith)
    have v := mul_le_mul_of_nonneg_right t0 p.le
    apply le_of_mul_le_mul_left _ (show 0<t/2 by linarith)
    linarith
  have := basic h.space.1.le t
  linarith [h.space.1]

theorem LateTime.sample {v : ℝ} (h : LateTime d μ t) (v0 : v≤t) (lag : t-v≤3*(d*t))
    (a : Band d μ v x) (time : u+d*x=t) (b : Band d μ u y) :
    Band d μ t (jump d y) := by
  have t0 := h.initial
  have dp := h.pos
  have c := h.bounds v0 lag a
  have low := c.bottom
  have cap := c.cap
  have q := mul_le_mul_of_nonneg_left cap dp.le
  have z := mul_nonneg dp.le a.pos
  have u0 : 128≤u := by nlinarith [h.space.2.2.1]
  have r := h.bounds (show u≤t by linarith) (by linarith) b
  have e := h.gain u0 time low cap
  have x1 := mul_le_mul_of_nonneg_left (h.close c r) dp.le
  have y1 := mul_le_mul_of_nonneg_left (h.close r c) dp.le
  have charge : d^2*branch y ≤ d*(8*unit μ t) := by
    have bh : branch y≤4*t := by linarith [(branch_bounds b.pos).2.2,r.cap]
    have := mul_le_mul_of_nonneg_left bh dp.le
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [h.size.2.2.1]) dp.le
  have e0 := mul_pos dp h.size.1
  obtain ⟨g,i⟩ := increments dp b.pos
  refine ⟨add_nonneg b.pos (mul_nonneg dp.le (branch_bounds b.pos).1.le),?_,?_⟩
  · linarith [b.upper]
  · linarith [b.lower]

#print axioms LateTime.sample
end Late
end Crossover
