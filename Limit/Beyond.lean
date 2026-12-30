import Limit.BandStep

/-! A logarithmic extension, including the second logarithm.
Legality is stated at every n up to the displayed bound. -/
noncomputable section
namespace Crossover.Beyond
open Boundary Cross Real
set_option Elab.async false
set_option maxHeartbeats 2700000
variable {m n i : ℕ} {d c x y z S V : ℝ} {F : Op m}

def base (m : ℕ) := Late.reach m/2
def radius (m : ℕ) :=
  min (Late.small m) (min (exp (-32)) (base m/((m:ℝ)+1)))

theorem parameters (m : ℕ) :
    0<base m ∧ 0<radius m ∧ 10*(40*Late.magnitude m)*base m≤1 := by
  obtain ⟨s,r,e⟩ := Late.positive m
  have b : 0<base m := by unfold base;positivity
  refine ⟨b,lt_min s (lt_min (exp_pos _) (by positivity)),?_⟩
  have p : 0<Late.magnitude m := by linarith
  unfold base Late.reach
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem data_small (dp : 0<d) (short : d≤radius m) :
    d≤Late.small m ∧ d≤base m ∧ d^3*m≤base m ∧ 32*d*exp (window d)≤window d := by
  obtain ⟨sm,l⟩ := le_min_iff.mp short
  obtain ⟨u,v⟩ := le_min_iff.mp l
  rw [le_div_iff₀ (by positivity : 0<(m:ℝ)+1)] at v
  have h : d≤1 := u.trans (exp_le_one_iff.mpr (by norm_num))
  have dm := mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) m)
  have w : d^3≤d := by
    have := pow_le_pow_left₀ dp.le h 2
    nlinarith
  refine ⟨sm,by linarith,?_,upper_window dp u⟩
  linarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) m)]

theorem sustain (hm : 1≤m) (dp : 0<d) (short : d≤radius m) (g : Gate d F)
    (stop : time (base m) d n≤window d) (lo : base m≤d^3*n) :
    Bounds (base m) d (time (base m) d n) (seq F n) := by
  obtain ⟨sm,b,inputs,cost⟩ := data_small dp short
  obtain ⟨cp,_,vc⟩ := parameters m
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : d^3*n≤2*base m
    · have h : 1≤n := by
        by_contra! h
        rw [show n=0 by omega,Nat.cast_zero,mul_zero] at lo
        linarith
      have reach : d^3*n≤Late.reach m := by unfold base at small;linarith
      exact start_band cp dp b (Late.positive m).2.2 vc lo small
        (Late.longer_gate g hm dp sm h reach).2
    exact (one_step hm cp dp g (le_of_not_ge small) inputs cost stop
      (fun i l a => ih i l ((time_mono cp dp l.le).trans stop) a)).2

theorem legal (hm : 1≤m) (dp : 0<d) (short : d≤radius m) (g : Gate d F)
    (stop : time (base m) d n≤window d) :
    LegalTo F (seq F) n := by
  obtain ⟨sm,_,inputs,cost⟩ := data_small dp short
  have cp := (parameters m).1
  refine ⟨fun i _ e => seq_init i e,?_,fun i h _ => seq_update i h⟩
  intro i big e
  have s := (time_mono cp dp e).trans stop
  by_cases small : d^3*i≤2*base m
  · have reach : d^3*i≤Late.reach m := by unfold base at small;linarith
    exact (Late.longer_gate g hm dp sm (by omega) reach).1.legal i big le_rfl
  exact (one_step hm cp dp g (le_of_not_ge small) inputs cost s
    (fun j l a => sustain hm dp short g ((time_mono cp dp l.le).trans s) a)).1

theorem extended (hm : 1≤m) :
    ∃ ε b : ℝ, 0<ε ∧ 0<b ∧ ∀ d : ℝ, 0<d → d≤ε → ∀ n : ℕ,
    d^3*n≤b*(-log d+log ((-log d)/32)) →
    (∃ a, Problem d m n a) ∧
    ∀ M : Vec m → ℝ, Mean M → ∃ a, LegalTo (scaled d M) a n := by
  have cp := (parameters m).1
  refine ⟨radius m,base m/2,(parameters m).2.1,by positivity,?_⟩
  intro d dp short i t
  have stop : time (base m) d i≤window d := by
    unfold time window
    rw [div_le_iff₀ cp];linarith
  obtain ⟨w,z,_⟩ := fit_grid hm dp (le_min_iff.mp (data_small dp short).1).1
  refine ⟨⟨Q d m,(audit _ _).mp ((same dp _ _).mpr
    (legal hm dp short (arith_gate w dp z) stop))⟩,?_⟩
  exact fun M h => ⟨seq (scaled d M),legal hm dp short (admissible dp h) stop⟩

#check extended
#print axioms sustain
#print axioms legal
#print axioms extended
end Crossover.Beyond
