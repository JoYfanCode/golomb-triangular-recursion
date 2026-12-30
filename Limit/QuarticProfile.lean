import Limit.QuarticLog

/-! The increment error along the common chain telescopes. It costs
    one endpoint height, instead of an integral of past errors. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Cross.Rungs Late
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {d : ℝ} {S Z m i R n : ℕ} {z U : ℕ → ℕ} {F : Op m}
namespace Seed
variable (s : Seed d z U Z S)
include s

theorem jump_eq (i : ℕ) : d*z (i+1) = jump d (d*z i) := by
  rw [s.rule.nextHeight]
  unfold jump branch step fl
  push_cast
  ring

theorem arc_sum (first : |Crossover.clock (d*Z)-d^2*S| ≤ d) (i : ℕ) :
    Crossover.clock (d*z i) ≤ d^2*U i + d + d*(d*z i) ∧
    d^2*U i ≤ raised d (d*z i) + d := by
  have p := s.pos
  induction i with
  | zero =>
    rw [s.rule.origin,s.rule.height]
    obtain ⟨l,r⟩ := abs_le.mp first
    unfold raised
    have := (branch_bounds (by positivity : 0≤d*Z)).1
    constructor <;> linarith [show 0≤d*(d*Z) by positivity,
      show 0≤d*branch (d*Z) by positivity]
  | succ i ih =>
    obtain ⟨a,b⟩ := increments p (by positivity : 0≤d*z i)
    rw [s.rule.tick,s.jump_eq,Nat.cast_add]
    constructor
    · have h : d*jump d (d*z i) = d*(d*z i)+d^2*branch (d*z i) := by unfold jump;ring
      linarith [ih.1]
    linarith [ih.2]

theorem shadow_error (first : |Crossover.clock (d*Z)-d^2*S| ≤ d)
    {a : ℕ} (h : Trap z U Z n a) :
    |Crossover.clock (d*a)-d^2*n| ≤ 40*d*(1+d^2*n) := by
  have p := s.pos
  obtain ⟨⟨k,lk,tk⟩,r,lr,tr⟩ := h
  have al := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lk) p.le
  have au := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lr) p.le
  have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr tr) (sq_nonneg d)
  have size := s.coarse r
  have tx := mul_le_mul_of_nonneg_left t p.le
  unfold Y τ at size
  have z0 : 0≤d^3*n := by positivity
  have small : d*(d*z r) ≤ d/4 + 9*d^3*n := by linarith
  have price : d*(d*z k) ≤ d/4 + 9*d^3*n := by
    linarith [mul_le_mul_of_nonneg_left (al.trans au) p.le]
  rw [abs_le]
  constructor
  · have eq := s.rule.tick (k+1)
    rw [s.rule.tick k] at eq
    have t1 : n≤U k+z k+z (k+1) := by rw [← eq]; exact (show n≤U (k+2) by omega)
    have t2 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t1) (sq_nonneg d)
    push_cast at t2
    have grow : d*z (k+1) ≤ 2*(d*z k)+1 := by
      have b := mul_le_mul_of_nonneg_left (s.step_size k).2 p.le
      have e := mul_le_mul_of_nonneg_right (show d≤1 by linarith [s.tiny])
        (by positivity : 0≤d*z k)
      linarith [s.tiny]
    have v := (s.arc_sum first k).2
    unfold raised at v
    have u := (branch_bounds (by positivity : 0≤d*z k)).2.2
    have m1 := clock_mono (by positivity) al
    linarith [mul_le_mul_of_nonneg_left grow p.le,mul_le_mul_of_nonneg_left u p.le]
  linarith [(s.arc_sum first r).1,clock_mono (by positivity) au]

end Seed

theorem start_error (hm : 1≤m) (dp : 0<d) (short : d≤radius m 0)
    (gate : Gate d F) (early : S≤256*(grid d*grid d))
    (a : Opening F (16*grid d) S) :
    |Crossover.clock (d*((16*grid d:ℕ):ℝ))-d^2*S| ≤ d := by
  obtain ⟨w,h,_⟩ := fit_grid hm dp short
  have u := (floored dp w.space.2.2.1 h).rate
  have g0 := internal hm u gate.pinched
  have law := canonical g0
  have reg := regular hm law g0 (ordered _ gate.monotone)
  have sh := shadow w u gate.pinched gate.monotone a.pos (by omega)
  have h0 := a.strip S le_rfl (by have := a.room;omega)
  have eq := early_error w reg law g0 a.pos
  rw [← sh,h0] at eq
  have l := w.space.2.1
  have v := w.delays
  have l1 : 2*S ≤ 16*grid d*(16*grid d)+18*grid d := by
    rw [Nat.mul_succ] at eq
    omega
  have l2 : 16*grid d*(16*grid d) ≤ 2*S+18*grid d := by
    rw [Nat.mul_succ,Nat.mul_succ m] at eq
    omega
  have f1 : 2*(S:ℝ) ≤ 16*grid d*(16*grid d:ℝ)+18*grid d := by exact_mod_cast l1
  have f2 : (16:ℝ)*grid d*(16*grid d:ℝ) ≤ 2*S+18*grid d := by exact_mod_cast l2
  have small : d*((16*grid d:ℕ):ℝ)<1 := by push_cast;linarith
  have z : ⌊d*((16*grid d:ℕ):ℝ)⌋₊=0 := (Nat.floor_eq_iff (by positivity)).2
    (by push_cast at *;constructor <;> first | positivity | linarith)
  rw [clock,z,arc,node,abs_le]
  push_cast
  have b := mul_le_mul_of_nonneg_left h dp.le
  constructor <;> linarith [mul_le_mul_of_nonneg_left f1 (sq_nonneg d),
    mul_le_mul_of_nonneg_left f2 (sq_nonneg d)]

theorem profile_bound (hm : 1≤m) (dp : 0<d) (tiny : d≤1/1000000)
    (short : d≤radius m 0) (f : Gate d F) (large : 1≤d^2*n) (endpt : d^3*n≤1/256) :
    LegalTo F (seq F) n ∧ |d*seq F n-profile (d^2*n)| ≤ 400*d*(1+d^2*n) := by
  obtain ⟨w,h,l⟩ := fit_grid hm dp short
  have u := floored dp w.space.2.2.1 h
  obtain ⟨z,U,S,t,a,r⟩ := exists_chain w u.rate f.pinched f.monotone
  have dm : d*m≤1/64 := by
    have le : (m:ℝ)≤grid d := by exact_mod_cast w.space.2.1
    linarith [mul_le_mul_of_nonneg_left le dp.le]
  have good : Seed d z U (16*grid d) S := by
    refine ⟨dp,tiny,?_,?_,?_,r⟩
    · push_cast;linarith
    · push_cast;linarith
    have t' : (S:ℝ) ≤ 256*((grid d:ℝ)*grid d) := by exact_mod_cast t
    have b := mul_self_le_mul_self (by positivity) h
    linarith [mul_le_mul_of_nonneg_left t' (sq_nonneg d)]
  obtain ⟨R,x,y,_⟩ := good.threshold
  have low : S≤n := by
    have v : (S:ℝ) ≤ n := le_of_mul_le_mul_left
      (show d^2*S≤d^2*n by linarith [good.bottom]) (sq_pos_of_pos dp)
    exact_mod_cast v
  have high : n≤U R := by
    have v : (n:ℝ) ≤ U R := le_of_mul_le_mul_left (endpt.trans x) (by positivity : 0<d^3)
    exact_mod_cast v
  have c := good.gap dm y
  have law := r.legal hm f.pinched a c
  have old := good.shadow_error (start_error hm dp short f t a) (r.bracket hm f.pinched a c low high)
  refine ⟨⟨law.initial,fun i l a => law.legal i l (a.trans high),
    fun i l a => law.update i l (a.trans high)⟩,?_⟩
  linarith [large_time (by positivity : 0≤d*seq F n) (show 1/32≤d^2*n by linarith)]

#print axioms Seed.shadow_error
#print axioms start_error
#print axioms profile_bound
end Crossover.Quartic
