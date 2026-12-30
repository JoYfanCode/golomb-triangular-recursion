import Limit.Post

/-! The fractional and complementary parts from the actual arithmetic
mean, away from at most three positions of each row. -/
noncomputable section
namespace Crossover.Post
open Boundary Cross After
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {m q k n r : ℕ} {d : ℝ} {a : ℕ → ℕ}

def input (m n : ℕ) (d : ℝ) (a : ℕ → ℕ) : ℝ :=
  (1+d)/m * ((∑ j : Fin m, a (n-a (n-(j.val+1))) : ℕ):ℝ)

def fractional (x : ℝ) : ℝ := x-(⌊x⌋₊:ℝ)

theorem identity {N : ℕ} (hm : 1≤m)
    (law : Problem d m N a) (late : m<n) (upper : n≤N)
    (same : ∀ j : Fin m, row m a n j+2=a n) :
    fractional (input m n d a) = d*((a n:ℝ)-2)-1 := by
  have eq : a n=1+⌊input m n d a⌋₊ := (law.2 n late upper).2
  have cast : (a n:ℝ)=1+(⌊input m n d a⌋₊:ℝ) := by exact_mod_cast eq
  have constant : row m a n=fun _ => a n-2 := by funext j;have := same j;omega
  have val : input m n d a=(1+d)*((a n:ℝ)-2) := by
    change (1+d)/m*((∑ j : Fin m, row m a n j : ℕ):ℝ) = _
    have a2 : 2≤a n := by have := same (back hm);omega
    rw [← total_sum,constant,total_const,Nat.cast_mul,Nat.cast_sub a2,Nat.cast_ofNat]
    have pm : (m:ℝ)≠0 := by positivity
    field_simp
    ring
  unfold fractional
  linarith

theorem residual (hm : 2≤m) (dp : 0<d) (small : d*(2*m-1)<1)
    (lo : d*(q-1)<1) (hi : 1≤d*q) (cap : d*(width q k:ℝ)<2)
    (law : Problem d m (stop m q k) a)
    (hr : r<width q (k+1)) (reg : RegularOffset (extent (fl d) m q k) r) :
    let n := beginRow m q (k+1)+r
    fractional (input m n d a) = d*((a n:ℝ)-2)-1 ∧
    1-fractional (input m n d a)=2-d*((a n:ℝ)-2) := by
  have g := ready hm dp small lo hi
  have gap := g.gap
  have b := (exact_rows hm dp small lo hi cap).2 a law
  have e := identity (by omega : 1≤m) law (n:=beginRow m q (k+1)+r)
    (by rw [beginRow];unfold width;omega)
    (by unfold stop;omega) (b.2 r hr reg)
  exact ⟨e,by rw [e];ring⟩

#print axioms identity
#print axioms residual
end Crossover.Post
