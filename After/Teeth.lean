import After.Full

/-! Strict decreases can be counted without summing the sequence.
The possible unit defect after the full defects contributes one. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {a f : Nat → Nat}

def falls (a : Nat → Nat) (s : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => falls a s i + if a (s+i)<a (s+i-1) then 1 else 0

theorem tooth (b : Lines a s p l e) (j : r<p) (prev : a (s-1)≤p) :
    a (s+r)<a (s+r-1) ↔ 0<dent l e r := by
  have v := b r j
  by_cases ev : r%2=0
  · rw [dent_even ev] at v ⊢
    by_cases zero : r=0
    · subst r;simp only [Nat.add_zero] at v ⊢;omega
    have d := b (r-1) (by omega)
    rw [show s+(r-1)=s+r-1 by omega] at d
    omega
  have d := b (r-1) (by omega)
  rw [dent_even (by omega),show s+(r-1)=s+r-1 by omega] at d
  omega

theorem count_part (b : Lines a s p l e) (he : e≤1) (prev : a (s-1)≤p) (hr : r≤p) :
    falls a s r=min (r/2) l+(if 2*l+1<r then e else 0) := by
  induction r with
  | zero => simp [falls]
  | succ r ih =>
    rw [falls,ih (by omega)]
    simp only [tooth b (show r<p by omega) prev]
    unfold dent
    split <;> (repeat' split) <;> omega

theorem full_count (g : Range m q f) (cap : f (width q k*m)<2*m) :
    falls (seq (arith m f)) (beginRow m q (k+1)) (width q (k+1))=
      extent f m q (k+1)+extra f m q (k+1) := by
  have h := advance_ready g cap (prepare g cap)
  have lim := limits g k
  have sz := (places g k).2
  have t := next_w q k
  rw [count_part h.1.band lim.2.2 (by have := h.2;omega) (Nat.le_refl _)]
  rw [if_pos (by omega),Nat.min_eq_right (by omega)]

def drops (m q : Nat) (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => drops m q f k +
   falls (seq (arith m f)) (beginRow m q (k+1)) (width q (k+1))

theorem count_between (g : Range m q f) (cap : f (width q k*m)<2*m) :
    drops m q f (k+1)=drops m q f k+extent f m q (k+1)+extra f m q (k+1) := by
  rw [drops,full_count g cap,Nat.add_assoc]

#print axioms tooth
#print axioms count_part
#print axioms full_count
#print axioms count_between
end After
