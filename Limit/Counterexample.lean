import Boundary.SignalTail
import Limit.Product
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! No leading constant exists for the constructed example. For every
internal rule any such constant must be sqrt(2). -/
noncomputable section
namespace Boundary
namespace Speed
open Filter
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {m n : ℕ} {a : ℕ → ℕ} {F : Op m}
variable {x y z b u v e : ℝ}

open Topology

theorem limit_value (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (lim : Tendsto (ratio a) atTop (𝓝 x)) : x=Real.sqrt 2 := by
  have y := product hm law g
  unfold lower upper at y
  have nn : 0≤liminf (ratio a) atTop :=
    le_liminf_of_le (ceiling hm law g).isCoboundedUnder_ge
      (Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (spec i).1)
  rw [lim.liminf_eq,lim.limsup_eq] at y
  rw [lim.liminf_eq] at nn
  rw [← y,← sq,Real.sqrt_sq nn]

theorem impossible {v x z : ℝ} (p : 0≤v) (q : v<2*x) (b : 4*z≤v*v) (h : x^2=z) : False := by
  nlinarith

theorem oscillatory :
    ∃ G : Op 178, Internal G ∧ (∃ a, Solution G a) ∧
      ∀ a, Solution G a →
        lower a ≤ 1 ∧ 2≤upper a ∧ lower a * upper a=2 ∧
        ¬ ∃ x : ℝ, Tendsto (ratio a) atTop (𝓝 x) := by
  obtain ⟨G,inside,w,h⟩ := Signal.separation_at_infinity
  refine ⟨G,inside,w,?_⟩
  intro a law
  have u : 2≤upper a := by
    by_contra! e
    have z := eventually_lt_of_limsup_lt (show limsup (ratio a) atTop < 2 from e)
      (ceiling (by decide) law inside)
    obtain ⟨N,t⟩ := eventually_atTop.1 z
    let i := 2*N+260
    have hi : 259 ≤ i := by unfold i;omega
    have q := t i (by unfold i;omega)
    rw [ratio,div_lt_iff₀ (pos (by omega))] at q
    have b : 4*(i:ℝ)≤(a i:ℝ)*a i := by
      exact_mod_cast (h a law i hi).1 (by unfold i;omega)
    exact impossible (Nat.cast_nonneg _) q b (spec i).2
  have p := product (by decide) law inside
  have l : lower a ≤ 1 := by nlinarith
  refine ⟨l,u,p,?_⟩
  rintro ⟨x,lim⟩
  unfold lower at l
  unfold upper at u
  rw [lim.liminf_eq] at l
  rw [lim.limsup_eq] at u
  linarith

#check limit_value
#check oscillatory
#print axioms limit_value
#print axioms oscillatory
end Speed
end Boundary
