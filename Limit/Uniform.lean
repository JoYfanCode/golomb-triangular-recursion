import Limit.Approx

/-!
For each fixed bound B on delta^2 times the index, a single pair
of numbers (radius, constant) works for the entire initial segment.
-/
noncomputable section
namespace Crossover
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {m L A T : ℕ} {δ : ℝ}

variable {B n : ℕ}

def Width (B : ℕ) := 16384*B
def Peak (B : ℕ) := Width B + 64
def Size (m B : ℕ) := m*m+256*Peak B*2^(Width B)+1
def radius (m B : ℕ) : ℝ := 1/(64*(Size m B:ℝ))
def cost (B : ℕ) : ℝ := (256*((Peak B:ℝ)*2^(Width B)) + 2*(Peak B:ℝ))
def grid (δ : ℝ) := ⌊1/(64*δ)⌋₊

theorem radius_pos (m B : ℕ) : 0<radius m B := by
  have w : 0<Size m B := Nat.succ_pos _
  unfold radius
  positivity

theorem cost_pos (B : ℕ) : 0<cost B := by
  have p : 0<Peak B := by unfold Peak;omega
  unfold cost
  positivity

theorem fit_grid (hm : 1≤m) (h : 0<δ) (hs : δ≤radius m B) :
    Window m (grid δ) (Peak B) (Width B) ∧
    64*(grid δ:ℝ)*δ≤1 ∧ 1≤128*(grid δ:ℝ)*δ := by
  have pos : 0<Size m B := Nat.succ_pos _
  have small : Size m B≤grid δ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    unfold radius at hs
    rw [le_div_iff₀ (by positivity)] at hs
    linarith
  have good : Window m (grid δ) (Peak B) (Width B) := by
    refine ⟨hm,?_,le_rfl,?_⟩ <;> unfold Size at small <;> omega
  have old : (grid δ:ℝ) ≤ 1/(64*δ) := Nat.floor_le (by positivity)
  have past : 1/(64*δ) < (grid δ:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at old
  rw [div_lt_iff₀ (by positivity)] at past
  have above : (1:ℝ)≤grid δ := by exact_mod_cast good.space.2.2.1
  exact ⟨good,by linarith,by nlinarith⟩

theorem fit_horizon (h : 0<δ) (r : 1≤128*(L:ℝ)*δ) (hn : δ^2*n≤(B:ℝ)) :
    n≤Width B*(L*L) := by
  have p := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) r
  have q := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) B)
  have s : (n:ℝ)≤(16384*(B:ℝ))*((L:ℝ)*L) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
    linarith
  unfold Width
  exact_mod_cast s

structure Gate (d : ℝ) (F : Op m) : Prop where
  pinched : Pinched F (step (fl d))
  monotone : Isotone F

variable {F : Op m}

theorem arith_gate (w : Window m L A T) (h : 0<δ) (hs : 64*(L:ℝ)*δ≤1) :
    Gate δ (arith m (fl δ)) := by
  have p := floored h w.space.2.2.1 hs
  exact ⟨p.pinched w.positive,fun _ _ _ _ e => p.compare e⟩

theorem clock_error (g : Gate δ F) (h : 0<δ) (w : Window m L A T) (small : 64*(L:ℝ)*δ≤1)
    (lo : 1≤n) (hi : n≤T*(L*L)) :
    |clock (δ*seq F n)-δ^2*n| ≤ (256*((A:ℝ)*2^T) + 2*(A:ℝ))*δ := by
  obtain ⟨v,p,q⟩ := (Cross.crossover w (floored h w.space.2.2.1 small).rate g.pinched g.monotone).2 n lo hi
  let a := seq F n
  let S := (P (step (fl δ)) a:ℝ)
  let W := (256:ℝ)*((A:ℝ)*2^T)
  have v' : (a:ℝ) ≤ A*(L:ℝ) := by unfold a;exact_mod_cast v
  have p' : S ≤ (n:ℝ)+W*L := by unfold S W a;exact_mod_cast p
  have q' : (n:ℝ) ≤ S+W*L := by unfold S W a;exact_mod_cast q
  have a0 := Nat.cast_nonneg (α:=ℝ) a
  have R : 0≤W+2*(A:ℝ) := by unfold W;positivity
  have z : ((L:ℝ)*δ)≤1 := by linarith
  have Z := mul_le_mul_of_nonneg_left z (mul_nonneg R h.le)
  have d := clock_estimate h a
  change δ^2*(S-a) ≤ clock (δ*a) ∧ clock (δ*a) ≤ δ^2*(S+2*a) at d
  change |clock (δ*a)-δ^2*n| ≤ (W+2*(A:ℝ))*δ
  rw [abs_le]
  have lt1 := mul_le_mul_of_nonneg_left p' (sq_nonneg δ)
  have lt2 := mul_le_mul_of_nonneg_left q' (sq_nonneg δ)
  have lt3 := mul_le_mul_of_nonneg_left v' (sq_nonneg δ)
  have lt4 := mul_nonneg (sq_nonneg δ) a0
  constructor <;> linarith

theorem uniform_gate (g : Gate δ F) (hm : 1≤m) (h : 0<δ) (hs : δ≤radius m B)
    (lo : 1≤n) (hi : δ^2*n ≤ (B:ℝ)) :
    LegalTo F (seq F) n ∧ |clock (δ*seq F n)-δ^2*n| ≤ cost B*δ := by
  obtain ⟨w,z,r⟩ := fit_grid hm h hs
  have b := fit_horizon h r hi
  have sol := (Cross.crossover w (floored h w.space.2.2.1 z).rate g.pinched g.monotone).1
  exact ⟨⟨sol.initial,fun i l u => sol.legal i l (u.trans b),
    fun i l u => sol.update i l (u.trans b)⟩,clock_error g h w z lo b⟩

theorem uniform (hm : 1≤m) (h : 0<δ) (hs : δ≤radius m B)
    (lo : 1≤n) (hi : δ^2*n ≤ (B:ℝ)) :
    Original δ m n (Q δ m) ∧
    |clock (δ*Q δ m n)-δ^2*n| ≤ cost B*δ := by
  obtain ⟨w,z,_⟩ := fit_grid hm h hs
  have q := uniform_gate (arith_gate w h z) hm h hs lo hi
  exact ⟨(same h _ _).mpr q.1,q.2⟩

#print axioms fit_grid
#print axioms uniform_gate
#print axioms uniform
end Crossover
