import Cross.Shift
import Cross.Budget

/-! The two bounds on the potential are propagated from an arbitrary
stored value to a new one. The two old samples can be in either order. -/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

def Fits (g : Nat → Nat) (L A n v : Nat) :=
  P g v ≤ n + E L A n ∧ n ≤ P g (v-A) + E L A n

theorem Fits.plain {n : Nat} (h : Fits g L A n y) :
    P g y ≤ n + E L A n ∧ n ≤ P g y + E L A n := by
  have := P_mono (g:=g) (Nat.sub_le y A)
  unfold Fits at h;omega

theorem close (h : Rate L g) {x z w : Nat} (xl : 24*L≤x) (_zl : 24*L≤z)
    (bound : P g z ≤ P g x+16*L*w) : z≤x+w := by
  by_cases b : x≤z
  · have := steep h xl b
    have q : z-x≤w := Nat.le_of_mul_le_mul_left (by omega : 16*L*(z-x) ≤ 16*L*w)
      (by have := h.size; omega)
    omega
  omega

theorem matched (h : Rate L g) (w : Window m L A T) {n j b t : Nat}
    (hn : n≤T*(L*L)) (jhi : j≤m) (blo : 24*L≤b) (bhi : b≤A*L)
    (time : t+b=n) (v : Fits g L A (n-j) b)
    (ylo : 24*L≤y) (u : Fits g L A t y) :
    b ≤ y+33*scale A L n ∧ y ≤ b+33*scale A L n := by
  have mv := v.plain
  have mu := u.plain
  have r := w.space
  have t1 := error_mono (L:=L) (A:=A) (Nat.sub_le n j)
  have t2 := error_mono (L:=L) (A:=A) (show t≤n by omega)
  have r1 := error_upper h.size A n
  have r2 := Nat.mul_le_mul_right L (w.uniform hn).1
  have pay : b + 2*E L A n ≤ 16*L*(33*scale A L n) := by
    rw [Nat.mul_mul_mul_comm 16 L 33 _, Nat.mul_comm L (scale A L n),
        show 16*33=528 by decide]
    omega
  exact ⟨close h ylo blo (by omega),close h blo ylo (by omega)⟩

theorem Fits.step (h : Rate L g) (w : Window m L A T) {n j b t : Nat}
    (hn : n≤T*(L*L)) (jhi : j≤m) (blo : 24*L≤b) (bhi : b≤A*L)
    (time : t+b=n) (v : Fits g L A (n-j) b)
    (ylo : 24*L≤y) (yhi : y≤A*L) (u : Fits g L A t y) :
    Fits g L A n (y+g y) := by
  have r := w.space
  have c := h.ceiling r.2.2.2.1 yhi
  have a := (w.uniform hn).1
  have d := matched h w hn jhi blo bhi time v ylo u
  have p := error_pay h.size A (y:=t) (z:=n) (by omega)
  have iu := upper_increment h y
  have il := lower_increment h c (by omega)
  unfold Fits at *
  omega

theorem cap (h : Rate L g) (w : Window m L A T) {n : Nat} (hn : n≤T*(L*L))
    (ok : Fits g L A n y) : y≤A*L := by
  have r := w.space
  by_cases b : A*L≤y
  · have d := Nat.mul_le_mul_right L (show T+64≤A from w.room)
    rw [Nat.add_mul] at d
    have u := steep h (y:=24*L) (z:=y) (by omega) (by omega)
    have v := Nat.mul_le_mul_left (16*L) (show T*L+L ≤ y-24*L by omega)
    rw [Nat.mul_assoc 16,Nat.mul_add L,Nat.mul_left_comm L T] at v
    have q := (w.uniform hn).2.2
    have := Nat.mul_pos r.2.2.1 r.2.2.1
    have := ok.1
    rw [Nat.mul_assoc 16] at u
    rw [Nat.mul_assoc 16] at v
    omega
  omega

#print axioms Fits.step
#print axioms cap
end Cross
