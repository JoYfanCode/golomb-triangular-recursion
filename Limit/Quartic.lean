import Limit.AdvanceChain

/-! A uniform window of order d^(-4), and a height estimate
    with one translation over its later part. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Real
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {d B : ℝ} {m n i : ℕ} {F : Op m}

structure Data (d B : ℝ) (F : Op m) : Prop extends Frame d B m where
  hm : 1≤m
  gate : Gate d F
  anchor : ∀ i : ℕ, τ d i ≤ 1/256 →
      LegalTo F (seq F) i ∧ (1/512≤τ d i → |Y d (seq F i) - (τ d i+B)|≤10*d)

theorem data (hm : 1≤m) (dp : 0<d) (tiny : d≤1/1000000)
    (short : d≤radius m 0) (f : Gate d F) : ∃ B, Data d B F := by
  obtain ⟨B,l,u,b⟩ := anchors hm dp tiny short f
  obtain ⟨w,h,_⟩ := fit_grid hm dp short
  have le : (m:ℝ)≤grid d := by exact_mod_cast w.space.2.1
  have dm : d*m≤1 := by linarith [mul_le_mul_of_nonneg_left le dp.le]
  exact ⟨B,⟨⟨dp,tiny,dm,l,u⟩,hm,f,b⟩⟩

namespace Data
variable (f : Data d B F)
include f

theorem tight (base : 1/512≤τ d n) (cap : d*τ d n ≤ 1/1000000000000) :
    Tight d B (τ d n) (Y d (seq F n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : τ d n≤1/256
    · exact ((f.anchor n small).2 base).trans (err_size f.pos base cap).1
    exact (move f.hm f.toFrame f.gate (le_of_not_ge small) cap
      (fun i l a => ih _ l a ((mul_le_mul_of_nonneg_left
        (τ_mono f.pos l.le) f.pos.le).trans cap))).2

theorem legal (cap : d*τ d n≤1/1000000000000) : LegalTo F (seq F) n := by
  refine ⟨fun i _ e => seq_init i e,?_,fun i hi _ => seq_update i hi⟩
  intro i big e
  have c := (mul_le_mul_of_nonneg_left (τ_mono f.pos e) f.pos.le).trans cap
  by_cases small : τ d i≤1/256
  · exact (f.anchor i small).1.legal i big le_rfl
  exact (move f.hm f.toFrame f.gate (le_of_not_ge small) c
    (fun j l a => f.tight a ((mul_le_mul_of_nonneg_left
      (τ_mono f.pos l.le) f.pos.le).trans c))).1

theorem band {c : ℝ} (cp : 1≤c) (base : c≤d^3*n) (top : d^3*n≤2*c)
    (cost : 2*d*c≤1/1000000000000) :
    Beyond.Bounds c d (Beyond.time c d n) (seq F n) := by
  have p := f.pos
  have lo : c≤τ d n := base
  have hi : τ d n≤2*c := top
  have first : 1/512≤τ d n := by linarith
  have cap : d*τ d n≤1/1000000000000 := by
    linarith [mul_le_mul_of_nonneg_left hi p.le]
  have estimate := abs_le.mp (f.tight first cap)
  have size := (err_size p first cap).2.1
  have cost' : 1≤exp (Beyond.time c d n) := by
    have cp' : 0<c := by linarith
    apply one_le_exp_iff.mpr
    unfold Beyond.time;positivity
  have ce := mul_le_mul_of_nonneg_left cost' (show 0≤c by linarith)
  unfold Y at estimate
  unfold Beyond.Bounds Beyond.ceiling
  constructor
  · linarith [f.lo]
  linarith [f.hi,f.tiny]

end Data

theorem interval (hm : 1≤m) (dp : 0<d) (tiny : d≤1/1000000)
    (short : d≤radius m 0) (f : Gate d F) :
    ∃ B : ℝ, 0≤B ∧ B≤1/16 ∧ ∀ n : ℕ, d^4*n≤1/1000000000000 →
    LegalTo F (seq F) n ∧ (1/512≤d^3*n →
    |d^2*seq F n - (d^3*n+B)| ≤ 2000000000*d*(d^3*n)^2) := by
  obtain ⟨B,g⟩ := data hm dp tiny short f
  refine ⟨B,g.lo,g.hi,?_⟩
  intro n hn
  have cap : d*τ d n ≤ 1/1000000000000 := by unfold τ;linarith
  refine ⟨g.legal cap,?_⟩
  intro t
  have b := (err_size dp (show 1/512≤τ d n from t) cap).2.2
  have v := le_trans (g.tight t cap) b
  apply le_trans v
  have l : (τ d n-a0)^2 ≤ (τ d n)^2 := by
    apply pow_le_pow_left₀
    · change 0 ≤ d^3*(n:ℝ)-a0
      unfold a0; linarith
    · linarith [a0_pos]
  unfold factor κ
  have e := mul_le_mul_of_nonneg_left l dp.le
  unfold τ at *
  linarith

#print axioms Data.band
#print axioms interval
end Crossover.Quartic
