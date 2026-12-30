import Cross.Arithmetic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The exact arithmetic mean of the original recurrence, for real delta. -/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

def fl (δ : ℝ) (i : ℕ) := ⌊δ*i⌋₊

def Q (δ : ℝ) (m : ℕ) := seq (arith m (fl δ))

theorem floored (h : 0<δ) (l : 1≤L) (s : 64*(L:ℝ)*δ≤1) :
    FloorLaw L (fl δ) := by
  refine ⟨l,?_,?_,?_⟩
  · intro i j e
    unfold fl
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) h.le)
  · intro i
    have d : 64*(L:ℝ)*(fl δ i:ℝ) ≤ i := by
      calc
        _ ≤ 64*(L:ℝ)*(δ*i) := by
          apply mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤δ*i))
          positivity
        _ = (64*(L:ℝ)*δ)*i := by ring
        _ ≤ i := by simpa using mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) i)
    exact_mod_cast d
  intro i d pos
  have v : (d:ℝ)≠0 := by positivity
  unfold fl
  rw [← Nat.floor_div_natCast,Nat.cast_mul,← mul_assoc,mul_div_cancel_right₀ _ v]

theorem exact_mean (h : 0<δ) (x : Vec m) :
    arith m (fl δ) x = ⌊(1+δ)*(total x:ℝ)/m⌋₊ := by
  unfold arith fl
  rw [Nat.floor_div_natCast,add_mul,one_mul,add_comm (total x:ℝ),
    Nat.floor_add_natCast (by positivity),Nat.add_comm]

/-- Every input is read at a positive strictly earlier index. -/
def Original (δ : ℝ) (m N : ℕ) (a : ℕ → ℕ) :=
  (∀ i, 1≤i → i≤m → a i=1) ∧
  ∀ n, m<n → n≤N →
    (∀ j : Fin m, 1≤n-a (n-(j.val+1)) ∧ n-a (n-(j.val+1))<n) ∧
    a n = 1 + ⌊(1+δ)*(total (fun j : Fin m => a (n-a (n-(j.val+1)))):ℝ)/m⌋₊

theorem same (h : 0<δ) (N : ℕ) (a : ℕ → ℕ) :
    Original δ m N a ↔ LegalTo (arith m (fl δ)) a N := by
  constructor
  · intro p
    refine ⟨p.1,fun n i j => (p.2 n i j).1,?_⟩
    intro n e t
    rw [exact_mean h,Nat.add_comm]
    exact (p.2 n e t).2
  intro p
  refine ⟨p.initial,?_⟩
  intro n e t
  refine ⟨p.legal n e t,?_⟩
  rw [p.update n e t,exact_mean h, Nat.add_comm]
  rfl

theorem real_discrete (w : Window m L A T) (h : 0<δ) (s : 64*(L:ℝ)*δ≤1) :
    Original δ m (T*(L*L)) (Q δ m) ∧
    ∀ n, 1≤n → n≤T*(L*L) → Q δ m n≤A*L ∧
        P (step (fl δ)) (Q δ m n) ≤ n+256*(A*2^T)*L ∧
        n ≤ P (step (fl δ)) (Q δ m n)+256*(A*2^T)*L := by
  rw [same h]
  exact arithmetic w (floored h w.space.2.2.1 s)

#print axioms exact_mean
#print axioms same
#print axioms real_discrete
end Crossover
