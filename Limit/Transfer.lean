import Limit.Velocity

/-! Uniform affine bounds in the square-root coordinate. -/
noncomputable section
namespace Boundary
namespace Speed
open Filter
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {m n : ℕ} {a : ℕ → ℕ} {F : Op m}
variable {x y z b u v e : ℝ}

theorem below (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (u0 : 0<u) (e0 : 0<e) (hi : ∀ᶠ n in atTop, ratio a n < u) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (2-e)*root n ≤ u*a n+C := by
  obtain ⟨N,t⟩ := eventually_atTop.1 hi
  obtain ⟨B,h⟩ := eventually_big (u/e)
  let T := N+B+m+1
  refine ⟨2*root T,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    by_cases sm : n≤T
    · have h0 := mul_nonneg u0.le (Nat.cast_nonneg (α:=ℝ) (a n))
      linarith [mono sm,mul_nonneg e0.le (spec n).1]
    have hn : m<n := by unfold T at sm;omega
    obtain ⟨j,w⟩ := first_branch hm law g hn
    have old := law.legal n hn j
    have q := ih _ old.2 old.1
    have approx := t (n-(j.val+1)) (by unfold T at sm;omega)
    rw [ratio,div_lt_iff₀ (pos (by omega))] at approx
    have d := mul_le_mul_of_nonneg_left (mono (n:=n) (Nat.sub_le n (j.val+1))) u0.le
    have b := h n (by unfold T at sm;omega)
    rw [div_le_iff₀ e0] at b
    have z := from_above (u:=u) (e:=e) (pos h1) (spec _).1 (mono old.2.le)
      (by rw [equation law hn];linarith) (by linarith)
    have z1 : (a (address a n j):ℝ)+1≤a n := by exact_mod_cast w
    linarith [mul_le_mul_of_nonneg_left z1 u0.le]

theorem above (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (v0 : 0<v) (e0 : 0<e) (lo : ∀ᶠ n in atTop, v < ratio a n) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → v*a n ≤ (2+e)*root n+C := by
  obtain ⟨N,t⟩ := eventually_atTop.1 lo
  obtain ⟨B,h⟩ := eventually_big ((2+e)*root m/e)
  let T := N+B+m+1
  refine ⟨v*T,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    by_cases sm : n≤T
    · have c := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
        ((law.bounds g n h1).2.trans sm)) v0.le
      linarith [mul_nonneg (by linarith : 0≤2+e) (spec n).1]
    have hn : m<n := by unfold T at sm;omega
    obtain ⟨j,w⟩ := last_branch hm law g hn
    have old := law.legal n hn j
    have q := ih _ old.2 old.1
    have approx := t (n-(j.val+1)) (by unfold T at sm;omega)
    rw [ratio,lt_div_iff₀ (pos (by omega))] at approx
    have b := h n (by unfold T at sm;omega)
    rw [div_le_iff₀ e0] at b
    have y := mul_le_mul_of_nonneg_left (recent hn j) (by linarith : 0≤2+e)
    have z := from_below (y:=root (address a n j)) (pos h1) v0 e0
      (z:=root (n-(j.val+1))) (by rw [equation law hn];exact approx.le) (by linarith)
    have z1 : (a n:ℝ) ≤ a (address a n j)+1 := by exact_mod_cast w
    linarith [mul_le_mul_of_nonneg_left z1 v0.le]

#print axioms below
#print axioms above
end Speed
end Boundary
