import Limit.Scale
import Mathlib.Algebra.BigOperators.Fin

/-! Audit the statement directly against the arithmetic-mean version.
All three levels of subscripting are required to stay in the positive
index set. The expression for m=3 is recorded separately as a check. -/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

variable {n : ℕ}

theorem total_sum (x : Vec m) : total x = ∑ j : Fin m, x j := by
  induction m with
  | zero => simp [total]
  | succ k ih =>
    rw [total,Fin.sum_univ_succ,ih,Nat.add_comm]

def Problem (δ : ℝ) (m N : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ m → a i = 1) ∧
  ∀ t, m < t → t ≤ N →
  (∀ j : Fin m, 1 ≤ t-(j.val+1) ∧ t-(j.val+1)<t ∧
    1 ≤ t-a (t-(j.val+1)) ∧ t-a (t-(j.val+1))<t) ∧
  a t = 1 + ⌊(1+δ)/m * ((∑ j : Fin m, a (t-a (t-(j.val+1))) : ℕ):ℝ)⌋₊

theorem audit (N : ℕ) (a : ℕ → ℕ) : Original δ m N a ↔ Problem δ m N a := by
  have eq (t : ℕ) :
      (1+δ)*(total (fun j : Fin m => a (t-a (t-(j.val+1)))):ℝ)/m =
        (1+δ)/m * ((∑ j : Fin m, a (t-a (t-(j.val+1))) : ℕ):ℝ) := by
    rw [total_sum];ring
  constructor
  · intro p
    refine ⟨p.1,?_⟩
    intro t l u
    obtain ⟨s,b⟩ := p.2 t l u
    rw [eq t] at b
    exact ⟨fun j => ⟨by omega,by omega,s j⟩,b⟩
  intro p
  refine ⟨p.1,?_⟩
  intro t l u
  obtain ⟨s,b⟩ := p.2 t l u
  rw [eq t]
  exact ⟨fun j => (s j).2.2,b⟩

theorem main (hm : 1 ≤ m) (B : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ ε → ∀ i : ℕ, 1 ≤ i → d^2*i ≤ (B:ℝ) →
       (∃ a, Problem d m i a) ∧
       ∀ a, Problem d m i a → |d*a i-profile (d^2*i)| ≤ C*d := by
  obtain ⟨e,c,p,q,r⟩ := all_scales hm B
  refine ⟨e,c,p,q,?_⟩
  intro d l u i lo hi
  obtain ⟨s,v⟩ := r d l u i lo hi
  refine ⟨⟨Q d m,(audit _ _).mp s⟩,?_⟩
  intro a ha
  have f := (same l i a).mp ((audit _ _).mpr ha)
  have g := (same l i (Q d m)).mp s
  rw [Legality.unique f g i lo (by omega)]
  exact v

theorem three (a : ℕ → ℕ) (N : ℕ) (h : Problem (1/4) 3 N a)
    (lo : 4 ≤ n) (hi : n ≤ N) :
    a n = 1 + 5*(a (n-a (n-1))+a (n-a (n-2))+a (n-a (n-3)))/12 := by
  have v := (same (by norm_num : (0:ℝ)<1/4) N a).mp ((audit _ _).mpr h)
  have e : fl (1/4) = rat 1 4 := by
    funext j
    rw [fl,rat,Nat.one_mul,show (1:ℝ)/4*j=(j:ℝ)/(4:ℕ) by push_cast;ring,
        Nat.floor_div_natCast]
    simp
  rw [v.update n lo hi,e,rat_exact 1 4 (by decide)]
  change (5*(0+a (n-a (n-3))+a (n-a (n-2))+a (n-a (n-1))))/12 + 1 = _
  omega

#check main
#print axioms audit
#print axioms main
#print axioms three
end Crossover
