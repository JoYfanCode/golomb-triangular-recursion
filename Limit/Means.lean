import Limit.Cubic

/-!
Arbitrary internal means. Only the integer inputs are ever queried.
Even the ordering condition is needed only for sorted tuples in the
opening part of the proof. The constants are independent of the mean.
-/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

variable {M : Vec m → ℝ}

structure Mean (M : Vec m → ℝ) : Prop where
  internal : ∀ x : Vec m, ∀ l u : ℕ, 1≤l → (∀ j, l≤x j ∧ x j≤u) →
    (l:ℝ) ≤ M x ∧ M x ≤ (u:ℝ)
  sorted : ∀ x y, Ordered x → Ordered y → (∀ j, x j≤y j) → M x≤M y

def scaled (δ : ℝ) (M : Vec m → ℝ) : Op m :=
  fun x => ⌊(1+δ)*M x⌋₊

theorem jump_floor (h : 0<δ) (l : ℕ) :
    ⌊(1+δ)*(l:ℝ)⌋₊+1 = l+step (fl δ) l := by
  unfold step fl
  rw [add_mul,one_mul,add_comm (l:ℝ),Nat.floor_add_natCast (by positivity)]
  omega

theorem admissible (h : 0<δ) (a : Mean M) : Gate δ (scaled δ M) := by
  have p : 0≤1+δ := by linarith
  constructor
  · intro x l u lo b
    have d := a.internal x l u lo b
    rw [← jump_floor h,← jump_floor h]
    exact ⟨Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left d.1 p)) 1,
      Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left d.2 p)) 1⟩
  intro x y w z v
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (a.sorted x y w z v) p)

theorem all_means (hm : 1≤m) :
    ∃ ε c C : ℝ, 0<ε ∧ 0<c ∧ 0<C ∧
    ∀ d : ℝ, 0<d → d≤ε → ∀ i : ℕ, 1 ≤ i → d^3*i≤c →
    ∀ M : Vec m → ℝ, Mean M →
      (∃ a, LegalTo (scaled d M) a i) ∧
      ∀ a, LegalTo (scaled d M) a i →
      |d*a i-profile (d^2*i)| ≤ C*d*(1+(d^2*i)^2) := by
  obtain ⟨ε,c,C,e,p,q,s⟩ := Late.universal hm
  exact ⟨ε,c,C,e,p,q,fun _ h l _ i u _ w => s _ h l _ i u _ (admissible h w)⟩

/-- Selection of one of the m delays, including the first or the last. -/
theorem coordinate (j : Fin m) : Mean (fun x : Vec m => (x j:ℝ)) := by
  refine ⟨fun _ _ _ _ b => ⟨Nat.cast_le.mpr (b j).1,Nat.cast_le.mpr (b j).2⟩,?_⟩
  exact fun _ _ _ _ w => Nat.cast_le.mpr (w j)

#check all_means
#print axioms admissible
#print axioms all_means
#print axioms coordinate
end Crossover
