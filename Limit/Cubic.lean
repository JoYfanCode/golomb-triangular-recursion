import Limit.Induction
/-!
Cubic survival and a uniform bound for the position of the moving front.
The constants can depend on the number of delays. No value is taken
from a numerical experiment.
-/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

variable {F : Op m}

theorem legal (g : Gate d F) (s : Setup m d μ) (l : 10000*μ*(d^2*n)≤1) :
    LegalTo F (seq F) n := by
  refine ⟨fun i _ k => seq_init i k,?_,fun i hi _ => seq_update i hi⟩
  intro i hi le j
  have q := s.pos.le.trans s.small
  have lim : 10000*μ*(d^2*((i-(j.val+1):ℕ):ℝ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show i-(j.val+1)≤n by omega)) (sq_nonneg d)) (by positivity)) l
  have u := (check g s (by omega) lim).1
  have p : 1 ≤ seq F (i-(j.val+1)) := seq_pos _ _
  unfold address
  omega

theorem estimate (h : LateTime d μ t) (v : Band d μ t x) :
    |x-profile t| ≤ 40*μ*t^2 := by
  have l := h.initial
  have a := (h.bounds le_rfl (by nlinarith [h.initial,h.pos]) v).cap
  have q := (branch_bounds v.pos).2.2
  have b : d*branch x ≤ 4*(d*t) := by
    have := mul_le_mul_of_nonneg_left (show branch x≤4*t by linarith) h.pos.le
    linarith
  have z := v.lower
  unfold raised at z
  have o := v.upper
  have p := basic h.space.1.le t
  have r := h.size.2.2.2.1
  have g : |clock x-t|≤2*budget μ t := by
    rw [abs_le]
    constructor <;> linarith [h.space.1]
  have spanle : span t≤t := max_le (by linarith) (by linarith)
  have w := mul_le_mul_of_nonneg_left spanle h.space.1.le
  have old := h.size.2.1
  unfold first at old
  have yy := h.size.2.2.2.2.2
  have f := mul_le_mul_of_nonneg_left w h.space.2.1.le
  have k := mul_le_mul_of_nonneg_left old h.space.2.1.le
  linarith [large_time v.pos (by linarith : 1/32≤t)]

def magnitude (m : ℕ) := 1 + Crossover.cost 512 + errorRate m 512
def small (m : ℕ) := min (radius m 512) (1/((m:ℝ)+64))
def reach (m : ℕ) := 1/(10000*magnitude m)

theorem mag (m : ℕ) :
    1 ≤ magnitude m ∧ Crossover.cost 512 ≤ magnitude m ∧ errorRate m 512 ≤ magnitude m := by
  have r := cost_pos 512
  unfold magnitude errorRate
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) m]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem positive (m : ℕ) : 0<small m ∧ 0<reach m ∧ 0<40*magnitude m := by
  have p : 0<magnitude m := by linarith [(mag m).1]
  refine ⟨lt_min (radius_pos m 512) (by positivity),?_,by positivity⟩
  unfold reach
  positivity

theorem enter (hm : 1≤m) (dp : 0<d) (short : d≤small m)
    (last : d^3*n ≤ reach m) :
    Setup m d (magnitude m*d) ∧ 10000*(magnitude m*d)*(d^2*n) ≤ 1 := by
  obtain ⟨s1,s2⟩ := le_min_iff.mp short
  rw [le_div_iff₀ (by positivity)] at s2
  have f := mag m
  have q := mul_le_mul_of_nonneg_right f.1 dp.le
  have u := mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) m)
  have pc := (positive m).2.2
  unfold reach at last
  rw [le_div_iff₀ (by linarith)] at last
  refine ⟨⟨hm,dp,by linarith,by linarith,by norm_num;linarith,s1,
    mul_le_mul_of_nonneg_right f.2.1 dp.le⟩,by linarith⟩

theorem longer_gate (g : Gate d F) (hm : 1≤m) (dp : 0<d) (short : d≤small m)
    (p : 1≤n) (last : d^3*n≤reach m) :
    LegalTo F (seq F) n ∧
    |d*seq F n-profile (d^2*n)| ≤ (40*magnitude m)*d*(1+(d^2*n)^2) := by
  obtain ⟨s,z⟩ := enter hm dp short last
  have w := (positive m).2.2
  have w0 := mul_pos w dp
  have v := mul_nonneg w0.le (sq_nonneg (d^2*n))
  refine ⟨legal g s z,?_⟩
  rcases le_total (d^2*n) 512 with e|e
  · have a := (scaling_gate g hm dp s.start p (by norm_num;exact e)).2
    have b := mul_le_mul_of_nonneg_right (mag m).2.2 dp.le
    linarith
  have y := estimate ⟨dp,s.small,e,z⟩ (check g s p z).2
  linarith

theorem universal (hm : 1≤m) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ i : ℕ, 1 ≤ i → δ^3*i ≤ c →
      ∀ F : Op m, Gate δ F →
      (∃ a, LegalTo F a i) ∧
      ∀ a, LegalTo F a i →
      |δ*a i-profile (δ^2*i)| ≤ C*δ*(1+(δ^2*i)^2) := by
  have p := positive m
  refine ⟨small m,reach m,40*magnitude m,p.1,p.2.1,p.2.2,?_⟩
  intro d h s i l u F g
  obtain ⟨v,q⟩ := longer_gate g hm h s l u
  refine ⟨⟨seq F,v⟩,?_⟩
  intro a ha
  rw [Legality.unique ha v i l (by omega)]
  exact q

theorem longer (hm : 1≤m) (dp : 0<d) (short : d≤small m)
    (p : 1≤n) (last : d^3*n≤reach m) :
    Problem d m n (Q d m) ∧
    |d*Q d m n-profile (d^2*n)| ≤ (40*magnitude m)*d*(1+(d^2*n)^2) := by
  obtain ⟨w,z,_⟩ := fit_grid hm dp (le_min_iff.mp short).1
  obtain ⟨v,t⟩ := longer_gate (arith_gate w dp z) hm dp short p last
  exact ⟨(audit _ _).mp ((same dp _ _).mpr v),t⟩

theorem cubic (hm : 1≤m) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ i : ℕ, 1 ≤ i → δ^3*i ≤ c →
      (∃ a, Problem δ m i a) ∧
      ∀ a, Problem δ m i a →
      |δ*a i-profile (δ^2*i)| ≤ C*δ*(1+(δ^2*i)^2) := by
  have p := positive m
  refine ⟨small m,reach m,40*magnitude m,p.1,p.2.1,p.2.2,?_⟩
  intro d h s i l u
  obtain ⟨g,q⟩ := longer hm h s l u
  refine ⟨⟨Q d m,g⟩,?_⟩
  intro a ha
  have f := (same h i a).mp ((audit _ _).mpr ha)
  have v := (same h i (Q d m)).mp ((audit _ _).mpr g)
  rw [Legality.unique f v i l (by omega)]
  exact q

#check cubic
#check universal
#print axioms universal
#print axioms legal
#print axioms longer
#print axioms cubic
end Late
end Crossover
