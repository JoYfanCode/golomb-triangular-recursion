import Cross.Potential
/-!
The time horizon T*L^2 is divided into bands of L steps.
Within a group of L bands the error allowance grows arithmetically.
-/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

theorem divmono {k i j : Nat} (h : i≤j) : i/k≤j/k := by
  by_cases z : k=0
  · simp [z]
  exact (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_trans (Nat.div_mul_le_self i k) h)

def purse (L A : Nat) : Nat → Nat
 | 0 => 128*A*L
 | q+1 => purse L A q + (128*A)*2^(q/L)

def E (L A n : Nat) := purse L A (n/L)
def scale (A L n : Nat) := A*2^(n/L/L)

theorem purse_mono (e : y≤z) : purse L A y ≤ purse L A z := by
  induction e with
  | refl => exact Nat.le_refl _
  | step h ih => rw [purse];exact Nat.le_trans ih (Nat.le_add_right _ _)
theorem error_mono (e : y≤z) : E L A y ≤ E L A z := purse_mono (divmono e)

theorem purse_partial (size : 1≤L) (A k r : Nat) (hr : r≤L) :
    purse L A (L*k+r) = purse L A (L*k)+(128*A)*2^k*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have d : (L*k+r)/L = k := by
      rw [Nat.mul_comm L k, Nat.add_comm, Nat.add_mul_div_right _ _ size,
          Nat.div_eq_of_lt (by omega),Nat.zero_add]
    rw [← Nat.add_assoc, purse, d, ih (by omega), Nat.mul_succ ((128*A)*2^k) r]
    omega

theorem purse_full (size : 1≤L) (A k : Nat) :
    purse L A (L*k) = (128*A)*2^k*L := by
  induction k with
  | zero => simp [purse]
  | succ k ih =>
    rw [Nat.mul_succ L k, purse_partial size _ _ _ (by omega), ih, Nat.pow_succ,
        ← Nat.mul_assoc (128*A),Nat.mul_right_comm _ 2 L]
    omega

theorem error_upper (size : 1≤L) (A n : Nat) :
    E L A n ≤ 256 * (scale A L n*L) := by
  let q := n/L
  have t := purse_partial size A (q/L) (q%L) (Nat.le_of_lt (Nat.mod_lt q size))
  rw [Nat.div_add_mod, purse_full size] at t
  have b := Nat.mul_le_mul_left ((128*A)*2^(q/L)) (Nat.le_of_lt (Nat.mod_lt q size))
  change purse L A q ≤ 256*(A*2^(q/L)*L)
  rw [t]
  have e : (128*A)*2^(q/L)*L = 128*(A*2^(q/L)*L) := by simp only [Nat.mul_assoc]
  omega

theorem error_lower (L A n : Nat) : 128*A*L ≤ E L A n :=
  purse_mono (Nat.zero_le (n/L))

theorem error_pay (size : 1≤L) (A : Nat) (h : y+L≤z) :
    E L A y + 64*scale A L z ≤ E L A z := by
  have d := divmono (k:=L) h
  rw [Nat.add_div_right _ size] at d
  have := Nat.zero_le (y/L)
  let q := z/L-1
  have e : z/L=q+1 := by unfold q;omega
  have step : (q+1)/L ≤ q/L+1 := by
    have := divmono (k:=L) (show q+1≤q+L by omega)
    rw [Nat.add_div_right q size] at this
    exact this
  have p := Nat.pow_le_pow_right (by decide : 0<2) step
  rw [Nat.pow_succ] at p
  have w := Nat.mul_le_mul_left (64*A) p
  rw [← Nat.mul_assoc (64*A) (2^(q/L)), Nat.mul_right_comm _ _ 2,
      Nat.mul_right_comm 64 A 2,show 64*2=128 by decide] at w
  have b := purse_mono (L:=L) (A:=A) (y:=y/L) (z:=q) (by omega)
  unfold E scale
  rw [e,purse,← Nat.mul_assoc 64]
  omega

theorem Window.uniform (h : Window m L A T) {n : Nat} (hn : n≤T*(L*L)) :
    A ≤ scale A L n ∧ E L A n ≤ 256*(A*2^T)*L ∧ E L A n ≤ L*L := by
  have z := h.space
  have l := Nat.mul_le_mul_left A (show 1≤2^(n/L/L) from Nat.two_pow_pos _)
  have f := Nat.mul_pos z.2.2.1 z.2.2.1
  have d : n/L/L ≤ T := by
    rw [Nat.div_div_eq_div_mul]
    have := divmono (k:=L*L) hn
    rw [Nat.mul_div_cancel _ f] at this
    exact this
  have e := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide : 0<2) d)
  have u := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 256 e)
  have c := Nat.mul_le_mul_right L h.wide
  have r := error_upper z.2.2.1 A n
  unfold scale at *
  rw [← Nat.mul_assoc 256] at r
  rw [Nat.mul_assoc 256 A] at c
  omega

#print axioms error_pay
#print axioms Window.uniform
end Cross
