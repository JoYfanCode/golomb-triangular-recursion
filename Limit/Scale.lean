import Limit.Profile
import Limit.Uniform

/-!
The uniform O(delta) estimate in scaled height, including the origin,
implies an O(1) bound in the original integer height for fixed B.
-/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

variable {n B : ℕ} {F : Op m}

theorem early_natural (g : Gate δ F) (w : Window m L A T) (h : 0<δ) (hs : 64*(L:ℝ)*δ≤1)
    (lo : 1≤n) (q : n ≤ 512*(L*L)) :
    let a := seq F n
    2*n ≤ a*(a+1)+2*m ∧ a*(a+1) ≤ 2*n+2*a+m*(m+1) := by
  let f := floored h w.space.2.2.1 hs
  have b := g.pinched
  have iso := g.monotone
  have p := Cross.internal w.positive f.rate b
  have sol := canonical p
  have r := regular w.positive sol p (Cross.ordered _ iso)
  dsimp only
  rw [Cross.shadow w f.rate b iso lo q]
  exact Cross.early_error w r sol p lo

theorem sqrt_bound {x u z : ℝ} (p : 0≤x) (q : 0≤u) (r : 0≤z)
    (l : 2*z ≤ x*(x+1)+2*u) (b : x*(x+1) ≤ 2*z+2*x+u*(u+1)) :
    |x-Real.sqrt (2*z)| ≤ u+2 := by
  have sq := Real.sq_sqrt (by positivity : 0≤2*z)
  have nn := Real.sqrt_nonneg (2*z)
  rw [abs_le]
  constructor
  · have t : 2*z ≤ (x+(u+2))^2 := by nlinarith
    nlinarith
  · by_contra! h
    have d : 0<x-(u+2) := by linarith
    have s := mul_lt_mul_of_pos_right (show Real.sqrt (2*z)<x-(u+2) by linarith) d
    have f := mul_le_mul_of_nonneg_left (show Real.sqrt (2*z)≤x-(u+2) by linarith) nn
    nlinarith [mul_nonneg d.le q]

theorem near_origin (g : Gate δ F) (w : Window m L A T) (h : 0<δ) (hs : 64*(L:ℝ)*δ≤1)
    (r : 1≤128*(L:ℝ)*δ) (lo : 1≤n) (q : δ^2*n≤1/32) :
    |δ*seq F n - profile (δ^2*n)| ≤ ((m:ℝ)+2)*δ := by
  have u := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) r
  have f : (n:ℝ)≤512*((L:ℝ)*L) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
    linarith
  have v := early_natural g w h hs lo (by exact_mod_cast f)
  let a := seq F n
  have v1 : 2*(n:ℝ)≤(a:ℝ)*(a+1)+2*m := by exact_mod_cast v.1
  have v2 : (a:ℝ)*(a+1)≤2*(n:ℝ)+2*a+m*((m:ℝ)+1) := by exact_mod_cast v.2
  have e := sqrt_bound (by positivity) (by positivity) (by positivity) v1 v2
  have z : profile (δ^2*n) = δ*Real.sqrt (2*(n:ℝ)) := by
    rw [inverse_formula (k:=0) (by positivity) (by rw [node];positivity)
      (by rw [node,node]; norm_num;linarith)]
    unfold formula
    rw [node,Nat.cast_zero]
    have b : 0≤δ*Real.sqrt (2*(n:ℝ)) := by positivity
    have p : (0:ℝ)^2+2*(0+1)*(δ^2*n-0)=(δ*Real.sqrt (2*(n:ℝ)))^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring
    rw [p,Real.sqrt_sq b]
  rw [z, ← mul_sub, abs_mul,abs_of_pos h,mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left e h.le

def errorRate (m B : ℕ) := (m:ℝ)+2+10*cost B

theorem scaling_gate (g : Gate δ F) (hm : 1≤m) (h : 0<δ) (hs : δ≤radius m B)
    (lo : 1≤n) (hi : δ^2*n ≤ (B:ℝ)) :
    LegalTo F (seq F) n ∧
    |δ*seq F n - profile (δ^2*n)| ≤ errorRate m B*δ := by
  have v := uniform_gate g hm h hs lo hi
  refine ⟨v.1,?_⟩
  have ch := mul_pos (cost_pos B) h
  have mp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h.le
  unfold errorRate
  rcases le_total (δ^2*n) (1/32) with small|large
  · obtain ⟨w,z,r⟩ := fit_grid hm h hs
    have a := near_origin g w h z r lo small
    linarith
  have a := large_time (show 0≤δ*seq F n by positivity) large
  linarith [v.2]

theorem scaling (hm : 1≤m) (h : 0<δ) (hs : δ≤radius m B)
    (lo : 1≤n) (hi : δ^2*n ≤ (B:ℝ)) :
    Original δ m n (Q δ m) ∧
    |δ*Q δ m n - profile (δ^2*n)| ≤ errorRate m B*δ := by
  obtain ⟨w,z,_⟩ := fit_grid hm h hs
  have q := scaling_gate (arith_gate w h z) hm h hs lo hi
  exact ⟨(same h _ _).mpr q.1,q.2⟩

theorem all_scales (hm : 1≤m) (B : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ ε → ∀ i : ℕ, 1 ≤ i → d^2*i ≤ (B:ℝ) →
       Original d m i (Q d m) ∧ |d*Q d m i-profile (d^2*i)| ≤ C*d := by
  refine ⟨radius m B,errorRate m B,radius_pos m B,?_,fun _ l u _ i j => scaling hm l u i j⟩
  unfold errorRate
  linarith [cost_pos B,Nat.cast_nonneg (α:=ℝ) m]

#check all_scales
#print axioms near_origin
#print axioms scaling_gate
#print axioms scaling
#print axioms all_scales
end Crossover
