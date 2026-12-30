import Boundary.Tail
/-!
The potential follows integer levels, including the discontinuities in
the floor. All inequalities in the discrete argument are in Nat.
-/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

structure Rate (L : Nat) (g : Nat → Nat) : Prop where
  size : 1≤L
  positive : ∀ i, 1 ≤ g i
  ordered : ∀ i j, i≤j → g i ≤ g j
  small : ∀ i, 64*L*(g i-1) ≤ i

structure Window (m L A T : Nat) : Prop where
  positive : 1≤m
  delays : m*m≤L
  room : T+64≤A
  wide : 256*A*2^T ≤ L

theorem Window.space (h : Window m L A T) :
    1 ≤ m ∧ m ≤ L ∧ 1 ≤ L ∧ 64 ≤ A ∧ A ≤ L := by
  have p := h.positive
  have q := h.delays
  have r := h.room
  have w := h.wide
  have x := Nat.mul_le_mul_left m p
  have z := Nat.mul_le_mul_left (256*A) (show 1≤2^T from Nat.two_pow_pos _)
  omega

def P (g : Nat → Nat) : Nat → Nat
 | 0 => 0
 | i+1 => P g i + (i+1)/g (i+1)

theorem P_mono (e : y≤z) : P g y ≤ P g z := by
  induction e with
  | refl => exact Nat.le_refl _
  | step h ih => rw [P];exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem Rate.flat (h : Rate L g) (e : y<64*L) : g y = 1 := by
  have r := h.small y
  have := h.positive y
  by_cases b : 1≤g y-1
  · have := Nat.mul_le_mul_left (64*L) b
    omega
  omega

theorem triangle (h : Rate L g) (e : y<64*L) : 2*P g y = y*(y+1) := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have := ih (by omega)
    rw [P,h.flat e,Nat.div_one,Nat.succ_mul y (y+1+1),Nat.mul_succ y (y+1)]
    omega

theorem Rate.steep (h : Rate L g) (e : 24*L ≤ y) : 16*L ≤ y / g y := by
  apply (Nat.le_div_iff_mul_le (h.positive _)).2
  have t := h.small y
  have p := h.positive y
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc 64] at t
  rw [Nat.mul_assoc 16]
  omega

theorem steep (h : Rate L g) (lo : 24*L ≤ y) (hi : y≤z) :
    P g y + 16*L*(z-y) ≤ P g z := by
  induction hi with
  | refl => simp
  | @step z e ih =>
    have eq : y≤z := e
    have := h.steep (y:=z+1) (by omega)
    rw [P, show z.succ-y=z-y+1 by omega,Nat.mul_succ]
    omega

theorem Rate.ceiling (h : Rate L g) (ha : 64≤A) (hi : y ≤ A*L) : g y≤A := by
  have hp := h.size
  have b := h.small y
  by_cases e : A < g y
  · have X := Nat.mul_le_mul_left (64*L) (show A≤g y-1 by omega)
    rw [Nat.mul_assoc,Nat.mul_comm L A] at X
    have := Nat.mul_pos (show 0<A by omega) hp
    omega
  omega

theorem P_head {u : Nat} (h : y≤u) :
    P g y ≤ P g (y-A) + u*A := by
  have all (r : Nat) (l : r ≤ y) :
      P g y ≤ P g r+u*(y-r) := by
    induction y with
    | zero => have : r=0 := by omega
              rw [this];omega
    | succ y ih =>
      by_cases last : r=y+1
      · rw [last];omega
      have := ih (by omega) (by omega)
      have := Nat.div_le_self (y+1) (g (y+1))
      rw [P, show y+1-r=y-r+1 by omega, Nat.mul_succ]
      omega
  have := all (y-A) (by omega)
  have := Nat.mul_le_mul_left u (show y-(y-A)≤A by omega)
  omega

#print axioms triangle
#print axioms steep
end Cross
