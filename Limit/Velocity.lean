import Boundary.Growth
import Limit.Profile
import Mathlib.Order.LiminfLimsup

/-!
Comparison in the sqrt(n) coordinate at criticality. A one-sided bound
on the height controls all the possible decreases of the coordinate
when passing to a parent. This reverses upper and lower bounds.
-/
noncomputable section
namespace Boundary
namespace Speed
open Filter
set_option Elab.async false
set_option maxHeartbeats 2200000
variable {m n : ℕ} {a : ℕ → ℕ} {F : Op m}
variable {x y z b u v e : ℝ}

def root (n : ℕ) := Real.sqrt (n:ℝ)
def ratio (a : ℕ → ℕ) (n : ℕ) := (a n:ℝ)/root n

theorem spec (n : ℕ) : 0≤root n ∧ root n ^ 2 = n :=
  ⟨Real.sqrt_nonneg _,Real.sq_sqrt (Nat.cast_nonneg _)⟩

theorem mono {i : ℕ} (p : i≤n) : root i ≤ root n :=
  Real.sqrt_le_sqrt (Nat.cast_le.mpr p)

theorem pos (p : 1≤n) : 0<root n := by
  unfold root
  have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  positivity

theorem eventually_big (B : ℝ) : ∃ N : ℕ, ∀ n, N≤n → B≤root n := by
  obtain ⟨N,l⟩ := exists_nat_gt (B^2)
  exact ⟨N,fun n h => by nlinarith [(spec n).1,(spec n).2,Nat.cast_le (α:=ℝ) |>.mpr h]⟩

theorem from_above (p : 0<x) (q : 0≤y) (d : y≤x) (h : x^2-y^2≤u*x)
    (room : u≤e*x) : (2-e)*(x-y)≤u := by
  have s : x-y ≤ u := by
    apply le_of_mul_le_mul_right _ p
    nlinarith [mul_nonneg q (sub_nonneg.mpr d)]
  have r : (2-e)*x≤x+y := by linarith
  apply le_of_mul_le_mul_right _ p
  linarith [mul_le_mul_of_nonneg_right r (sub_nonneg.mpr d)]

theorem from_below (p : 0<x) (v0 : 0<v) (e0 : 0<e)
    (h : v*z≤x^2-y^2) (room : 2*x≤(2+e)*z) : v≤(2+e)*(x-y) := by
  have w : v*z ≤ (x-y)*(2*x) := by nlinarith [sq_nonneg (x-y)]
  have b := mul_le_mul_of_nonneg_left room v0.le
  have c := mul_le_mul_of_nonneg_left w (show 0≤2+e by linarith)
  apply le_of_mul_le_mul_right _ p
  linarith

theorem first_branch (hm : 1≤m) (law : Solution F a) (g : Internal F) (hn : m<n) :
    ∃ j : Fin m, a (address a n j)+1≤a n := by
  let r := row m a n
  obtain ⟨j,l⟩ := Cross.min_index hm r
  have w (i : Fin m) : r j≤r i ∧ r i≤n :=
    ⟨l i,(law.bounds g _ (law.legal n hn i).1).2.trans (law.legal n hn i).2.le⟩
  have b : 1≤r j := (law.bounds g _ (law.legal n hn j).1).1
  refine ⟨j,?_⟩
  rw [law.update n hn]
  exact Nat.add_le_add_right (g r _ _ b w).1 _

theorem last_branch (hm : 1≤m) (law : Solution F a) (g : Internal F) (hn : m<n) :
    ∃ j : Fin m, a n ≤ a (address a n j)+1 := by
  let r := row m a n
  have ub (i : Fin m) : r i≤n :=
    (law.bounds g _ (law.legal n hn i).1).2.trans (law.legal n hn i).2.le
  obtain ⟨j,l⟩ := Cross.max_index hm r ub
  have w (i : Fin m) : 1≤r i ∧ r i≤r j :=
    ⟨(law.bounds g _ (law.legal n hn i).1).1,l i⟩
  refine ⟨j,?_⟩
  rw [law.update n hn]
  exact Nat.add_le_add_right (g r _ _ (by decide) w).2 _

theorem equation (law : Solution F a) (hn : m<n) (j : Fin m) :
    root n ^ 2 - root (address a n j) ^ 2 = a (n-(j.val+1)) := by
  have v := law.legal n hn j
  rw [(spec _).2,(spec _).2,address,Nat.cast_sub (by unfold address at v;omega)]
  ring

theorem recent (_hn : m<n) (j : Fin m) :
    root n ≤ root (n-(j.val+1))+root m := by
  have b : (n:ℝ) ≤ ((n-(j.val+1):ℕ):ℝ)+m := by exact_mod_cast (show n≤n-(j.val+1)+m by omega)
  nlinarith [(spec n).2,(spec (n-(j.val+1))).2,(spec m).2,(spec m).1,
    (spec (n-(j.val+1))).1,mul_nonneg (spec (n-(j.val+1))).1 (spec m).1]

#print axioms first_branch
#print axioms last_branch
#print axioms equation
end Speed
end Boundary
