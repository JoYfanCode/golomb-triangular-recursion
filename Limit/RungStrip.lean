import Limit.RungSize

/-! A common translated linear approximation on the last locked interval. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Cross.Rungs Real
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {d : ℝ} {S Z m i R n : ℕ} {z U : ℕ → ℕ} {F : Op m}
namespace Seed
variable (s : Seed d z U Z S)
include s

theorem monotone {i j : ℕ} (h : i≤j) : bias d z U i ≤ bias d z U j := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b]
    exact (ih (by omega)).trans (sub_nonneg.mp (s.change j).1)

theorem distance {i j : ℕ} (h : i≤j) (lo : 1/1024 ≤ τ d (U i)) :
    bias d z U j - bias d z U i ≤ 1024*d*(τ d (U j)-τ d (U i)) := by
  induction j with
  | zero => rw [show i=0 by omega];simp
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b];simp
    have le : i≤j := by omega
    have low := lo.trans (τ_mono s.pos (s.rule.later le))
    have L : 1/1024 ≤ Y d (z j) :=
      low.trans (sub_nonneg.mp (s.positive j))
    have d1 := mul_le_mul_of_nonneg_left L (sq_nonneg d)
    rw [s.clock]
    linarith [ih le,(s.change j).2]

theorem height (top : τ d (U R) ≤ 1/256+d) (h : i≤R) :
    Y d (z i) ≤ 1/16 := by
  have t := (τ_mono s.pos (s.rule.later h)).trans top
  linarith [s.tiny,s.coarse i]

theorem strip (top : τ d (U R) ≤ 1/256+d) (endpt : n≤U R)
    (lo : 1/512 ≤ τ d n) {a : ℕ} (h : Trap z U Z n a) :
    |Y d a - (τ d n + bias d z U R)| ≤ 10*d := by
  obtain ⟨⟨k,lk,tk⟩,r,lr,tr⟩ := h
  have p := s.pos
  have tiny := s.tiny
  have y (i : ℕ) : Y d (z i) = τ d (U i)+bias d z U i := by unfold bias;ring
  rw [abs_le]
  constructor
  · by_cases b : R ≤ k
    · have h1 := (Y_mono (d:=d) (s.rule.rising b)).trans (Y_mono lk)
      linarith [τ_mono p endpt,y R]
    have h1 := s.clock k
    have h2 := s.clock (k+1)
    have h3 := mul_le_mul_of_nonneg_left (s.height top (show k≤R by omega)) p.le
    have h4 := mul_le_mul_of_nonneg_left (s.height top (show k+1≤R by omega)) p.le
    have h5 := τ_mono p (show n≤U (k+1+1) from (show n≤U (k+2) by omega))
    have keep : τ d n ≤ τ d (U k)+d := by linarith
    have start : 1/1024 ≤ τ d (U k) := by linarith
    have h6 : τ d (U R)-τ d (U k) ≤ 1/128 := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 p.le
    have h8 := s.distance (show k≤R by omega) start
    linarith [Y_mono (d:=d) lk,y k]
  have e : r≤R := by
    apply Nat.le_of_not_gt
    intro hlt
    have := s.rule.later (show R+1≤r from hlt)
    rw [s.rule.tick] at this
    have := s.rule.above R
    have := s.rule.start
    omega
  linarith [Y_mono (d:=d) lr,τ_mono p tr,y r,s.monotone e]

theorem common (hm : 1≤m) (dm : d*m≤1/64) (f : Gate d F) (a : Opening F Z S) :
    ∃ B : ℝ, 0≤B ∧ B≤1/16 ∧
    ∀ n : ℕ, τ d n ≤ 1/256 →
      LegalTo F (seq F) n ∧ (1/512≤τ d n → |Y d (seq F n) - (τ d n+B)|≤10*d) := by
  obtain ⟨R,r1,r2,_⟩ := s.threshold
  have c := s.gap dm r2
  have law := s.rule.legal hm f.pinched a c
  have p := s.pos
  have high : bias d z U R ≤ 1/16 := by
    have y := s.height r2 (le_refl R)
    have t : 0≤τ d (U R) := by unfold τ; positivity
    unfold bias
    linarith
  refine ⟨_,s.positive R,high,?_⟩
  intro n hn
  have e : n≤U R := by
    have v : (n:ℝ)≤U R := le_of_mul_le_mul_left (hn.trans r1) (by positivity : 0<d^3)
    exact_mod_cast v
  refine ⟨⟨law.initial,fun i l t => law.legal i l (t.trans e),
      fun i l t => law.update i l (t.trans e)⟩,?_⟩
  intro lo
  have ns : S≤n := by
    by_contra! h
    have := (τ_mono p h.le).trans s.origin
    linarith [s.tiny]
  exact s.strip r2 e lo (s.rule.bracket hm f.pinched a c ns e)

end Seed

theorem anchors (hm : 1≤m) (dp : 0<d) (tiny : d≤1/1000000)
    (short : d≤radius m 0) (f : Gate d F) :
    ∃ B : ℝ, 0≤B ∧ B≤1/16 ∧
    ∀ n : ℕ, τ d n ≤ 1/256 →
      LegalTo F (seq F) n ∧ (1/512≤τ d n → |Y d (seq F n) - (τ d n+B)|≤10*d) := by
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
  exact good.common hm dm f a

#print axioms Seed.strip
#print axioms anchors
end Crossover.Quartic
