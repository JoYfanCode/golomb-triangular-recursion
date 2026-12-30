import Cross.Potential
/-!
The forward change in P is bounded from above. Its translate by A has a
matching lower bound. This avoids charging a large error when a step
goes across a jump of g.
-/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

theorem upper_increment (h : Rate L g) (y : Nat) :
    P g (y+g y) ≤ P g y + y + g y := by
  let G := g y
  let W := (y+G)/G
  have b (r : Nat) (u : r≤G) : P g (y+r) ≤ P g y + r*W := by
    induction r with
    | zero => simp
    | succ r ih =>
      have old := ih (by omega)
      have x := h.ordered y (y+r+1) (by omega)
      have rgt : (y+r+1)/g (y+r+1) ≤ W := by
        apply (Nat.le_div_iff_mul_le (h.positive y)).2
        have v := Nat.div_mul_le_self (y+r+1) (g (y+r+1))
        have t := Nat.mul_le_mul_left ((y+r+1)/g (y+r+1)) x
        change _ ≤ y+G
        unfold G at *
        omega
      rw [← Nat.add_assoc, P, Nat.succ_mul]
      omega
  have x := b G (Nat.le_refl _)
  have w : G*W ≤ y+G := Nat.mul_div_le (y+G) G
  unfold G at *
  omega

theorem lower_increment (h : Rate L g) (hi : g y≤A) (big : A≤y) :
    P g (y-A) + y ≤ P g (y+g y-A) + 2*A := by
  let G := g y
  let W := (y-A)/G
  have b (r : Nat) (u : r≤G) : P g (y-A) + r*W ≤ P g (y-A+r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have old := ih (by omega)
      have v : y-A+r+1 ≤ y := by unfold G at *;omega
      have x := h.ordered _ _ v
      have rgt : W ≤ (y-A+r+1)/g (y-A+r+1) := by
        apply (Nat.le_div_iff_mul_le (h.positive _)).2
        have z : W*g y≤y-A := Nat.div_mul_le_self _ _
        have := Nat.mul_le_mul_left W x
        omega
      rw [← Nat.add_assoc (y-A) r 1,P,Nat.succ_mul]
      omega
  have x := b G (Nat.le_refl _)
  have w : y-A < G*W+G := by
    have := Nat.mod_add_div (y-A) G
    have := Nat.mod_lt (y-A) (h.positive y)
    unfold W G at *
    omega
  unfold G at *
  rw [show y+g y-A=y-A+g y by omega]
  omega

#print axioms upper_increment
#print axioms lower_increment
end Cross
