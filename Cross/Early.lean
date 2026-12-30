import Cross.Propagate
/-! A capped operator supplies the early staircase. The constants for
the initial strip allow nonstandard block lengths below height m+1. -/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

variable {a : Nat → Nat}

theorem square_const (c L : Nat) :
    c*L*(c*L-1) = c*c*(L*L)-c*L := by
  rw [Nat.mul_sub,Nat.mul_mul_mul_comm,Nat.mul_one]

theorem big_start (w : Window m L A T) (h : Regular m a)
    (law : Solution F a) (g0 : Internal F) :
    512*(L*L) < first a (40*L) := by
  have b := w.space
  have t := h.tail law g0 (k:=40*L) (by omega)
  rw [square_const,Nat.mul_succ m,show 40*40=1600 by decide] at t
  have e := w.delays
  have := Nat.mul_le_mul_left L (show 1≤L by omega)
  omega

theorem early_height (w : Window m L A T) (h : Regular m a)
    (law : Solution F a) (g0 : Internal F) {n : Nat}
    (p : 1≤n) (q : n ≤ 512*(L*L)) :
    a n<40*L ∧ (384*(L*L) ≤ n → 24*L≤a n) := by
  have r := w.space
  have hi := big_start w h law g0
  refine ⟨(h.starts (40*L) (by omega)).smaller n p (by omega),?_⟩
  intro u
  have b := h.bracket (k:=24*L) (by omega)
  rw [square_const, show 24*24=576 by decide] at b
  have := Nat.mul_le_mul_left L (show 1≤L by omega)
  have old := h.starts (24*L) (by omega)
  have := old.atStart
  have := (h.smooth.compare old.pos (v:=n) (by omega)).1
  omega

theorem early_error (w : Window m L A T) (h : Regular m a)
    (law : Solution F a) (g0 : Internal F) {n : Nat} (p : 1≤n) :
    2*n ≤ a n*(a n+1)+2*m ∧ a n*(a n+1) ≤ 2*n+2*a n+m*(m+1) := by
  have r := w.space
  by_cases b : a n≤m
  · have c := h.starts (m+1) (by omega)
    have lim : n < first a (m+1) := by
      by_cases v : first a (m+1) ≤ n
      · have := (h.smooth.compare c.pos v).1
        have := c.atStart;omega
      omega
    have old := h.endpoints
    have v : a n*(a n+1) ≤ m*(m+1) := Nat.mul_le_mul b (Nat.succ_le_succ b)
    have := w.delays
    have pos := (law.bounds g0 n p).1
    by_cases small : n≤m
    · omega
    have top := h.bracket (k:=a n+1) (by omega)
    rw [Nat.add_sub_cancel,Nat.mul_comm (a n+1) (a n)] at top
    have next := h.starts (a n+1) (by omega)
    have before : n<first a (a n+1) := by
      by_cases v' : first a (a n+1) ≤ n
      · have := (h.smooth.compare next.pos v').1;have := next.atStart;omega
      omega
    omega
  have t := h.tail law g0 (k:=a n) (by omega)
  have u := (h.interval (k:=a n) (by omega) p).1 rfl
  have v := h.bracket (k:=a n+1) (by omega)
  rw [Nat.add_sub_cancel,Nat.mul_comm (a n+1) (a n)] at v
  rw [Nat.mul_sub,Nat.mul_one] at t
  rw [Nat.mul_succ (a n)]
  rw [Nat.mul_succ (a n)] at v
  omega

theorem early_fits (w : Window m L A T) (rate : Rate L g) (h : Regular m a)
    (law : Solution F a) (g0 : Internal F) {n : Nat} (p : 1≤n) (q : n ≤ 512*(L*L)) :
    Fits g L A n (a n) := by
  have r := w.space
  have d := (early_height w h law g0 p q).1
  have e := early_error w h law g0 p
  have y := triangle rate (y:=a n) (by omega)
  have z := P_head (g:=g) (A:=A) (Nat.le_of_lt d)
  have s := error_lower L A n
  have l := Nat.mul_le_mul_right L (show 1 ≤ A by omega)
  have := w.delays
  rw [Nat.mul_succ m] at e
  rw [Nat.mul_assoc 40,Nat.mul_comm L A] at z
  rw [Nat.mul_assoc 128] at s
  unfold Fits
  omega

#print axioms early_fits
end Cross
