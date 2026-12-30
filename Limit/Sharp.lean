import Limit.Clocks

/-! No integer sequence can improve the uniform height error to o(1),
even if the observation interval starts after the crossover. -/
noncomputable section
namespace Crossover
namespace Sharp
open Late
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {d A B u v x y t : ℝ} {a : ℕ → ℕ}

theorem nearest (dp : 0<d) (p : 0≤t) :
    ∃ n : ℕ, |d^2*n-t|≤d^2/2 := by
  let z := t/d^2+1/2
  have v : 0≤z := by unfold z;positivity
  refine ⟨⌊z⌋₊,?_⟩
  have r := Nat.floor_le v
  have s := Nat.lt_floor_add_one z
  have v' : (⌊z⌋₊:ℝ)-1/2≤t/d^2 := by unfold z at r;linarith
  have w' : t/d^2≤(⌊z⌋₊:ℝ)+1/2 := by unfold z at s;linarith
  rw [le_div_iff₀ (by positivity)] at v'
  rw [div_le_iff₀ (by positivity)] at w'
  rw [abs_le]
  constructor <;> linarith

theorem half (dp : 0<d) (p : 0≤u) :
    ∃ k : ℕ, u+d/2 ≤ d*(k+1/2 : ℝ) ∧ d*(k+1/2 : ℝ) ≤ u+3*d/2 := by
  have v := Nat.floor_le (show 0≤u/d by positivity)
  have w := Nat.lt_floor_add_one (u/d)
  rw [le_div_iff₀ dp] at v
  rw [div_lt_iff₀ dp] at w
  refine ⟨⌊u/d⌋₊+1,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

theorem apart (dp : 0<d) (k r : ℕ) : d/2 ≤ |d*r-d*(k+1/2 : ℝ)| := by
  rcases Nat.lt_or_ge k r with e|e
  · have l : (k:ℝ)+1≤r := by exact_mod_cast e
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left l dp.le]
  have l : (r:ℝ)≤k := by exact_mod_cast e
  apply le_trans _ (neg_le_abs _)
  linarith [mul_le_mul_of_nonneg_left l dp.le]

theorem margins (ap : 0<A) (dp : 0<d) (sm : (A+1)*d≤A) (bound : A≤x)
    (wide : x+d/2≤y) : clock x+d^2/2≤clock y := by
  have z := rate ap.le bound (show x≤y by linarith)
  have h := mul_le_mul_of_nonneg_left (show d/2≤y-x by linarith) ap.le
  apply le_of_mul_le_mul_left _ (show 0<A+1 by linarith)
  linarith [mul_le_mul_of_nonneg_right sm dp.le]

theorem locate (ap : 0<A) (dp : 0<d) (sm : (A+1)*d≤A) (uv : u+2*d≤v)
    (au : A≤u) (l : clock u=A) (r : clock v=B) :
    ∃ k n : ℕ, 1≤n ∧ A≤d^2*n ∧ d^2*n≤B ∧
       A*|profile (d^2*n)-d*(k+1/2 : ℝ)| ≤ (A+1)*(d^2/2) := by
  obtain ⟨k,kl,ku⟩ := half dp (show 0≤u by linarith)
  let x := d*(k+1/2 : ℝ)
  have left : u+d/2≤x := kl
  have right : x+d/2≤v := by unfold x;linarith
  have x0 : A≤x := by linarith
  have t := margins ap dp sm au left
  have s := margins ap dp sm x0 right
  obtain ⟨n,near⟩ := nearest dp (show 0≤clock x by nlinarith)
  rw [abs_le] at near
  have lo : A≤d^2*n := by linarith
  have hi : d^2*n≤B := by linarith
  have np : 1≤n := by
    by_contra! h
    rw [show n=0 by omega,Nat.cast_zero] at lo
    linarith
  refine ⟨k,n,np,lo,hi,?_⟩
  let y := profile (d^2*n)
  have yy : 0≤y ∧ clock y=d^2*n := profile_spec (by positivity)
  have y0 : A≤y := by linarith [(coarse yy.1).2]
  change A*|y-x| ≤ _
  rcases le_total x y with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    have q := rate ap.le x0 e
    rw [yy.2] at q
    linarith [mul_le_mul_of_nonneg_left near.2 (show 0≤A+1 by linarith)]
  rw [abs_of_nonpos (sub_nonpos.mpr e)]
  have q := rate ap.le y0 e
  rw [yy.2] at q
  linarith [mul_le_mul_of_nonneg_left near.1 (show 0≤A+1 by linarith)]

#print axioms nearest
#print axioms locate

theorem unavoidable (ap : 0<A) (hi : A<B) :
    ∃ ε : ℝ, 0<ε ∧ ∀ d : ℝ, 0<d → d≤ε → ∃ n : ℕ, 1≤n ∧ A≤d^2*n ∧ d^2*n≤B ∧
       ∀ z : ℕ, 1/2-(A+1)*d/(2*A) ≤ |(z:ℝ)-profile (d^2*n)/d| := by
  obtain ⟨p,r⟩ := profile_spec ap.le
  obtain ⟨q,s⟩ := profile_spec (show 0≤B by linarith)
  have au : A≤profile A := by linarith [(coarse p).2]
  have span : profile A<profile B := by
    by_contra! h
    linarith [clock_mono q h]
  refine ⟨min (A/(A+1)) ((profile B-profile A)/2),lt_min (by positivity) (by linarith),?_⟩
  intro d dp sm
  obtain ⟨aa,bb⟩ := le_min_iff.mp sm
  rw [le_div_iff₀ (by linarith : 0<A+1)] at aa
  obtain ⟨k,n,np,lo,up,near⟩ := locate ap dp (by linarith) (by linarith) au r s
  refine ⟨n,np,lo,up,?_⟩
  intro z
  let y := profile (d^2*n)
  have lower := apart dp k z
  have triangle := abs_sub_le (d*z) y (d*(k+1/2 : ℝ))
  have gap : d/2 ≤ |d*z-y|+|y-d*(k+1/2 : ℝ)| := lower.trans triangle
  have final : A*(d/2) ≤ A*|d*z-y|+(A+1)*(d^2/2) := by
    unfold y at *
    linarith [mul_le_mul_of_nonneg_left gap ap.le]
  have eq : |(z:ℝ)-y/d| = |d*z-y|/d := by
    have f : (z:ℝ)-y/d=(d*z-y)/d := by field_simp;ring
    rw [f,abs_div,abs_of_pos dp]
  change _ ≤ |(z:ℝ)-y/d|
  rw [eq,le_div_iff₀ dp]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith

#check unavoidable
#print axioms unavoidable
end Sharp
end Crossover
