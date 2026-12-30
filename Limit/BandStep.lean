import Limit.Window
import Mathlib.Data.Finset.Max

/-! A legal delay on the longer interval stays in the already controlled band. -/
noncomputable section
namespace Crossover.Beyond
open Boundary Cross Real
set_option Elab.async false
set_option maxHeartbeats 2700000
variable {m n i : ℕ} {d c x y z S V : ℝ} {F : Op m}

theorem time_mono (cp : 0<c) (dp : 0<d) (h : i≤n) :
    time c d i≤time c d n := by
  unfold time
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)) (by norm_num)) cp.le

theorem bounded_input (hm : 1≤m) (dp : 0<d) (g : Gate d F) {v : Vec m}
    (pos : ∀ j, 1≤v j) :
    ∃ l u : Fin m, v l≤F v+1 ∧ ((F v+1:ℕ):ℝ)≤(1+d)*v u+1 := by
  obtain ⟨l,p⟩ := min_index hm v
  obtain ⟨u,_,t⟩ := Finset.exists_max_image Finset.univ v
    ⟨back hm,Finset.mem_univ _⟩
  have w := g.pinched v (v l) (v u) (pos l) (fun j => ⟨p j,t j (Finset.mem_univ _)⟩)
  refine ⟨l,u,by omega,?_⟩
  have b := w.2
  rw [← jump_floor dp] at b
  have e : ((F v+1:ℕ):ℝ)≤(⌊(1+d)*(v u:ℝ)⌋₊:ℝ)+1 := by exact_mod_cast b
  exact e.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)

theorem read_band (cp : 0<c) (dp : 0<d) (late : 2*c≤d^3*n)
    (cost : 32*d*exp S≤S) (stop : time c d n≤S) (i1 : 1 ≤ i)
    (lo : c/2≤d^2*i) (hi : d^2*i+d≤ceiling c (time c d n)) :
    1≤n-i ∧ n-i<n ∧ c≤d^3*((n-i:ℕ):ℝ) ∧ time c d (n-i)+d≤time c d n := by
  have w : 1≤time c d n := by unfold time;rw [le_div_iff₀ cp];linarith
  have p := distance cp cost w stop
  have u : d^3*i≤d^3*n/2 := by
    linarith [mul_le_mul_of_nonneg_left hi dp.le,sq_nonneg d]
  have lt : (i:ℝ)<n := lt_of_mul_lt_mul_left
    (by linarith : d^3*i<d^3*n) (by positivity)
  have v : i<n := by exact_mod_cast lt
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Nat.cast_sub v.le]
    linarith
  unfold time
  rw [Nat.cast_sub v.le,← le_sub_iff_add_le',div_sub_div_same,le_div_iff₀ cp]
  linarith [mul_le_mul_of_nonneg_left lo dp.le]

theorem one_step (hm : 1≤m) (cp : 0<c) (dp : 0<d) (g : Gate d F)
    (late : 2*c≤d^3*n) (inputs : d^3*m≤c)
    (cost : 32*d*exp S≤S) (stop : time c d n≤S)
    (ih : ∀ i, i<n → c≤d^3*i → Bounds c d (time c d i) (seq F i)) :
    (∀ j : Fin m, 1≤address (seq F) n j ∧ address (seq F) n j<n) ∧
    Bounds c d (time c d n) (seq F n) := by
  have mn : m<n := by
    have r : (m:ℝ)<n := lt_of_mul_lt_mul_left
      (by linarith : d^3*m<d^3*n) (by positivity)
    exact_mod_cast r
  have reads (j : Fin m) :
      (1≤address (seq F) n j ∧ address (seq F) n j<n) ∧
      c≤d^3*(address (seq F) n j:ℝ) ∧
      time c d (address (seq F) n j)+d≤time c d n := by
    let r := n-(j.val+1)
    have small : r<n := by unfold r;omega
    have early : c≤d^3*r := by
      have l := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (show j.val+1≤m by omega) : ((j.val+1:ℕ):ℝ)≤m) (show 0≤d^3 by positivity)
      unfold r
      rw [Nat.cast_sub (by omega : j.val+1≤n)]
      linarith
    have w := ih _ small early
    have z : ceiling c (time c d r)≤ceiling c (time c d n) := by
      unfold ceiling
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (time_mono cp dp small.le)) (by positivity)
    have a := read_band cp dp late cost stop (seq_pos F r) w.1 (w.2.trans z)
    exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩
  refine ⟨fun j => (reads j).1,?_⟩
  have ok (j : Fin m) := ih _ (reads j).1.2 (reads j).2.1
  obtain ⟨l,u,a,b⟩ := bounded_input hm dp g (v:=row m (seq F) n) (fun _ => seq_pos _ _)
  rw [seq_update n mn]
  constructor
  · exact (ok l).1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (sq_nonneg d))
  apply le_trans _ (one_tick cp (reads u).2.2)
  have t := mul_le_mul_of_nonneg_left (ok u).2 (by positivity : 0≤1+d)
  unfold row at b ⊢
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg d)]

#print axioms bounded_input
#print axioms read_band
#print axioms one_step
end Crossover.Beyond
