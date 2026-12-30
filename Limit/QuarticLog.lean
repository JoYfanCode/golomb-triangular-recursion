import Limit.Quartic

/-! A logarithmic continuation from the translated quartic window.
    The extra interval carries an address guarantee only. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Real
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {d B c : ℝ} {m n i : ℕ} {F : Op m}
open Beyond

namespace Data
variable (f : Data d B F)
include f

theorem input_cost (cp : 1≤c) : d^3*m≤c := by
  have p := f.pos
  have := mul_le_mul_of_nonneg_left f.lags (sq_nonneg d)
  linarith [mul_self_le_mul_self p.le f.tiny]

theorem sustain (cp : 1≤c) (cost : 2*d*c≤1/1000000000000) (sm : d≤exp (-32))
    (stop : time c d n≤window d) (lo : c≤d^3*n) :
    Bounds c d (time c d n) (seq F n) := by
  have pos : 0<c := by linarith
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : d^3*n≤2*c
    · exact f.band cp lo small cost
    exact (one_step f.hm pos f.pos f.gate (le_of_not_ge small) (f.input_cost cp)
      (upper_window f.pos sm) stop
      (fun i l a => ih i l ((time_mono pos f.pos l.le).trans stop) a)).2

theorem longer (cp : 1≤c) (cost : 2*d*c≤1/1000000000000) (sm : d≤exp (-32))
    (stop : time c d n≤window d) : LegalTo F (seq F) n := by
  refine ⟨fun i _ e => seq_init i e,?_,fun i hi _ => seq_update i hi⟩
  have pos : 0<c := by linarith
  intro i big e
  have s := (time_mono pos f.pos e).trans stop
  by_cases small : d^3*i≤2*c
  · have cap : d*τ d i≤1/1000000000000 := by
      unfold τ;linarith [mul_le_mul_of_nonneg_left small f.pos.le]
    exact (f.legal cap).legal i big le_rfl
  exact (one_step f.hm pos f.pos f.gate (le_of_not_ge small) (f.input_cost cp)
    (upper_window f.pos sm) s
    (fun j l a => f.sustain cp cost sm ((time_mono pos f.pos l.le).trans s) a)).1

end Data

def limitSize (m : ℕ) := min (Crossover.radius m 0) (min (exp (-32)) (1/2000000000000))

theorem main_gate (hm : 1≤m) (dp : 0<d) (short : d≤limitSize m) (g : Gate d F)
    (t : 4000000000000*d^4*n≤-log d+log ((-log d)/32)) :
    LegalTo F (seq F) n := by
  obtain ⟨sm,r⟩ := le_min_iff.mp short
  obtain ⟨small,tiny⟩ := le_min_iff.mp r
  obtain ⟨B,h⟩ := data hm dp (by linarith) sm g
  let c := 1/(2000000000000*d)
  have cp : 1≤c := by
    unfold c
    rw [le_div_iff₀ (by positivity)]
    linarith
  have cost : 2*d*c≤1/1000000000000 := by
    unfold c
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine h.longer cp cost small ?_
  unfold time window c
  rw [div_div_eq_mul_div,div_one]
  linarith

theorem main (hm : 1≤m) :
    ∃ ε : ℝ, 0<ε ∧ ∀ d : ℝ, 0<d → d≤ε → ∀ n : ℕ,
    4000000000000*d^4*n≤-log d+log ((-log d)/32) →
    (∃ a, Problem d m n a) ∧
    ∀ M : Vec m → ℝ, Mean M → ∃ a, LegalTo (scaled d M) a n := by
  have pos : 0 < Crossover.radius m 0 := radius_pos m 0
  refine ⟨limitSize m,lt_min pos (lt_min (exp_pos _) (by norm_num)),?_⟩
  intro d dp short i t
  obtain ⟨w,z,_⟩ := fit_grid hm dp (le_min_iff.mp short).1
  refine ⟨⟨Q d m,(audit _ _).mp ((same dp _ _).mpr
    (main_gate hm dp short (arith_gate w dp z) t))⟩,?_⟩
  exact fun M h => ⟨seq (scaled d M),main_gate hm dp short (admissible dp h) t⟩

#check main
#print axioms Data.longer
#print axioms main_gate
#print axioms main
end Crossover.Quartic
