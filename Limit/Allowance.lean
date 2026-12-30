import Limit.Pieces

/-!
The error allowance on scaled time grows quadratically with a small
cubic correction. For a late call its increase pays for the separation
of the two sampled heights. The cubic term matters for that inequality.
-/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

def span (t : ℝ) := max (t-64) 64
def first (μ t : ℝ) := μ * span t
def unit (μ t : ℝ) := first μ t + 100 * first μ t ^ 2
def budget (μ t : ℝ) := span t * unit μ t

structure LateTime (d μ t : ℝ) : Prop where
  pos : 0<d
  small : d≤μ
  initial : 512≤t
  last : 10000*μ*t≤1

theorem basic (l : 0≤μ) (t : ℝ) : μ ≤ budget μ t := by
  have v : 64≤span t := le_max_right _ _
  have f : μ≤first μ t := by unfold first;nlinarith
  have := sq_nonneg (first μ t)
  unfold budget unit
  nlinarith [mul_nonneg (by linarith : 0≤span t-1)
    (by linarith : 0≤first μ t+100*first μ t^2)]

theorem budget_mono (l : 0≤μ) (e : x≤y) : budget μ x ≤ budget μ y := by
  have a : 0≤span x := le_trans (by norm_num) (le_max_right _ _)
  have b : span x≤span y := max_le_max (by linarith) le_rfl
  have q : 0≤first μ x := mul_nonneg l a
  have r : first μ x≤first μ y := mul_le_mul_of_nonneg_left b l
  have w : 0≤unit μ x := by unfold unit;positivity
  have z : unit μ x ≤ unit μ y := by unfold unit;nlinarith
  exact mul_le_mul b z w (a.trans b)

theorem LateTime.space (h : LateTime d μ t) :
    0<μ ∧ 0<t ∧ 10000*d≤1 ∧ span t=t-64 ∧ t≤2*span t ∧
    0<first μ t ∧ 10000*first μ t≤1 ∧ d≤first μ t := by
  obtain ⟨p,q,r,s⟩ := h
  have a : 0<μ := lt_of_lt_of_le p q
  have w : span t=t-64 := max_eq_left (by linarith)
  unfold first
  rw [w]
  refine ⟨a,by linarith,?_,rfl,by linarith,?_,?_,?_⟩ <;> nlinarith

theorem LateTime.size (h : LateTime d μ t) :
    0<unit μ t ∧ unit μ t≤2*first μ t ∧
    d*t≤2*unit μ t ∧ 128*(d*t)≤budget μ t ∧ 5000*budget μ t ≤ t ∧
    budget μ t ≤ t*unit μ t := by
  obtain ⟨l,p,_,e,v,f,r,s⟩ := h.space
  have t0 := h.initial
  have a : 0<unit μ t := by unfold unit;positivity
  have b : unit μ t≤2*first μ t := by unfold unit;nlinarith
  have c : d*t≤2*unit μ t := by
    have := mul_le_mul_of_nonneg_left v h.pos.le
    have := mul_le_mul_of_nonneg_right h.small (by linarith : 0≤span t)
    unfold unit first
    nlinarith [sq_nonneg (μ*span t)]
  unfold budget
  refine ⟨a,b,c,?_,?_,?_⟩ <;> rw [e] <;> nlinarith

theorem gain_algebra {z r s : ℝ} (p : 0<s) (ss : 10000*s≤1)
    (q : 0≤r) (f : s=μ*z) (h : μ*r≤4*s^2) (l : 0<μ) :
    r*(2*s+250*s^2) ≤ z*(μ*z+100*(μ*z)^2) -
       (z-r)*(μ*(z-r)+100*(μ*(z-r))^2) := by
  have a : μ*r*(1+300*s)≤8*s^2 := by
    have := mul_le_mul_of_nonneg_left (show 1+300*s≤2 by linarith) (mul_nonneg l.le q)
    linarith
  have b : 2*s+250*s^2 ≤ 2*s+300*s^2-μ*r*(1+300*s)+100*(μ*r)^2 := by
    nlinarith [sq_nonneg (μ*r)]
  have w := mul_le_mul_of_nonneg_left b q
  rw [f] at w ⊢
  linarith

theorem gain_price {z X s : ℝ} (z0 : 0≤z) (p : 0<s) (ss : 10000*s≤1)
    (x : z+64-2*(z*(s+100*s^2))≤X) :
    2*(z*(s+100*s^2))+48*(s+100*s^2) ≤ X*(2*s+250*s^2) := by
  have a : s+100*s^2 ≤ 2*s := by nlinarith
  have b : 2*s+250*s^2 ≤ 3*s := by nlinarith
  have c := mul_le_mul a b (by positivity) (by positivity)
  have e := mul_le_mul_of_nonneg_left c z0
  have r := mul_le_mul_of_nonneg_right x (by positivity : 0≤2*s+250*s^2)
  have q := mul_nonneg z0 (sq_nonneg s)
  linarith [sq_nonneg s]

theorem LateTime.gain (h : LateTime d μ t) (u0 : 128≤u) (delay : u+d*x=t)
    (low : t-2*budget μ t ≤ x) (hi : x≤3*t) :
    budget μ u + d*(2*budget μ t+48*unit μ t) ≤ budget μ t := by
  obtain ⟨l,t0,_,e,v,f,r,s⟩ := h.space
  have dp := h.pos
  have c := h.size
  have z : 0≤span t := by linarith
  have eq : span u=span t-d*x := by rw [e,span,max_eq_left (by linarith)];linarith
  have a : x≤4*span t := by have := h.initial;linarith
  have v1 : μ*(d*x) ≤ 4*first μ t^2 := by
    have w := mul_le_mul_of_nonneg_left a (mul_nonneg l.le dp.le)
    have b := mul_le_mul_of_nonneg_right s f.le
    unfold first at *
    linarith
  have xl : 0≤x := by linarith [c.2.2.2.2.1]
  have w := gain_algebra f r (mul_nonneg dp.le xl) (show first μ t=μ*span t from rfl) v1 l
  have p := gain_price z f r (X:=x) (by
    change span t+64-2*budget μ t≤x
    linarith)
  have q := mul_le_mul_of_nonneg_left p dp.le
  change d*(2*budget μ t+48*unit μ t) ≤ _ at q
  have z' : d*x*(2*first μ t+250*first μ t^2) ≤ budget μ t-budget μ u := by
    unfold budget unit first at *
    rw [eq]; exact w
  linarith

#print axioms LateTime.gain
end Late
end Crossover
