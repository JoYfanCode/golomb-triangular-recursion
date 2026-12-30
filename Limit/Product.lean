import Limit.Transfer

/-!
A reciprocal identity for the lower and upper accumulation values.
The normalization here is sqrt(n), so the product is 2.
-/
noncomputable section
namespace Boundary
namespace Speed
open Filter
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {m n : ℕ} {a : ℕ → ℕ} {F : Op m}
variable {x y z b u v e : ℝ}

def upper (a : ℕ → ℕ) := limsup (ratio a) atTop
def lower (a : ℕ → ℕ) := liminf (ratio a) atTop

theorem floorBound (a : ℕ → ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (ratio a) :=
  ⟨0,show ∀ᶠ i in atTop, 0≤ratio a i from Eventually.of_forall
    (fun i => div_nonneg (Nat.cast_nonneg _) (spec i).1)⟩

theorem ceiling (hm : 1≤m) (law : Solution F a) (g : Internal F) :
    IsBoundedUnder (· ≤ ·) atTop (ratio a) := by
  let k := 6*(3*m+1)
  refine ⟨Real.sqrt (k:ℝ),show ∀ᶠ n in atTop, ratio a n ≤ Real.sqrt (k:ℝ) from ?_⟩
  apply eventually_atTop.2
  refine ⟨1,fun n h => ?_⟩
  have b : (a n:ℝ)*(a n:ℝ) ≤ k*(n:ℝ) := by
    exact_mod_cast (Barrier.growth hm law g n h).2
  rw [ratio,div_le_iff₀ (pos h)]
  have l := Real.sqrt_le_sqrt b
  rw [Real.sqrt_mul (Nat.cast_nonneg k)] at l
  simpa only [← sq,Real.sqrt_sq (Nat.cast_nonneg (a n))] using l

theorem lowerTransfer (cap : IsBoundedUnder (· ≤ ·) atTop (ratio a))
    (p : 0<b) {C : ℝ} (h : ∀ i, 1 ≤ i → u*root i ≤ b*a i+C) :
    u ≤ b*lower a := by
  by_contra! e
  have l : lower a<u/b := by rw [lt_div_iff₀ p];linarith
  obtain ⟨v,j,k⟩ := exists_between l
  have pos' : 0<u-b*v := by rw [lt_div_iff₀ p] at k;linarith
  obtain ⟨N,t⟩ := eventually_big (C/(u-b*v))
  have ev : ∀ᶠ i in atTop, v ≤ ratio a i := by
    refine eventually_atTop.2 ⟨N+1,fun i r => ?_⟩
    have d := t i (by omega)
    rw [div_le_iff₀ pos'] at d
    rw [ratio,le_div_iff₀ (pos (by omega))]
    apply le_of_mul_le_mul_left _ p
    linarith [h i (by omega)]
  exact (not_lt_of_ge (le_liminf_of_le cap.isCoboundedUnder_ge ev)) j

theorem upperTransfer (p : 0<b) {C : ℝ} (h : ∀ i, 1 ≤ i → b*a i ≤ u*root i+C) :
    b*upper a ≤ u := by
  by_contra! e
  have l : u/b<upper a := by rw [div_lt_iff₀ p];linarith
  obtain ⟨v,j,k⟩ := exists_between l
  have pos' : 0<b*v-u := by rw [div_lt_iff₀ p] at j;linarith
  obtain ⟨N,t⟩ := eventually_big (C/(b*v-u))
  have ev : ∀ᶠ i in atTop, ratio a i≤v := by
    refine eventually_atTop.2 ⟨N+1,fun i r => ?_⟩
    have d := t i (by omega)
    rw [div_le_iff₀ pos'] at d
    rw [ratio,div_le_iff₀ (pos (by omega))]
    apply le_of_mul_le_mul_left _ p
    linarith [h i (by omega)]
  exact (not_lt_of_ge (limsup_le_of_le (floorBound a).isCoboundedUnder_le ev)) k

theorem product (hm : 1≤m) (law : Solution F a) (g : Internal F) :
    lower a * upper a = 2 := by
  have cap := ceiling hm law g
  have nonneg : 0≤lower a := le_liminf_of_le cap.isCoboundedUnder_ge
    (Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (spec i).1)
  have both : lower a ≤ upper a := liminf_le_limsup cap (floorBound a)
  have hi (x : ℝ) (u : upper a<x) : 2≤x*lower a := by
    by_contra! b
    have p : 0<x := by linarith
    have z := eventually_lt_of_limsup_lt (show limsup (ratio a) atTop < x from u) cap
    obtain ⟨C,h⟩ := below hm law g p (show 0<(2-x*lower a)/2 by linarith) z
    linarith [lowerTransfer cap p h]
  have low : 0<lower a := by
    by_contra! v
    have f : lower a=0 := by linarith
    have b := hi (upper a+1) (by linarith)
    rw [f] at b
    linarith
  have up : 0<upper a := low.trans_le both
  apply le_antisymm
  · by_contra! v
    have b : 2/upper a<lower a := by rw [div_lt_iff₀ up];linarith
    obtain ⟨w,h,l⟩ := exists_between b
    have p : 0<w := (show 0<2/upper a by positivity).trans h
    rw [div_lt_iff₀ up] at h
    have z := eventually_lt_of_lt_liminf (show w<liminf (ratio a) atTop from l) (floorBound a)
    obtain ⟨C,r⟩ := above hm law g p (show 0<(w*upper a-2)/2 by linarith) z
    linarith [upperTransfer p r]
  · by_contra! v
    have b : upper a<2/lower a := by rw [lt_div_iff₀ low];linarith
    obtain ⟨w,h,l⟩ := exists_between b
    rw [lt_div_iff₀ low] at l
    linarith [hi w h]

#check product
#print axioms lowerTransfer
#print axioms upperTransfer
#print axioms product
end Speed
end Boundary
