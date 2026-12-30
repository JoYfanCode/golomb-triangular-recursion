import After.Teeth

/-! A finite identity for the number of descents through any set
of consecutive complete rows starting at the first discrepancy. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {f : Nat → Nat}

def omitted (w : Nat) (f : Nat → Nat) (m q i : Nat) :=
  if w<i then 1-extra f m q (w+1) else 0

def Single (m q w : Nat) (f : Nat → Nat) :=
  ∀ i, extent f m q (i+1)=min i w ∧ (extra f m q (i+1)=0 → i=w)

theorem advance_omitted (g : Range m q f) {w : Nat} (a : Single m q w f) (i : Nat) :
    extra f m q (i+1)+omitted w f m q (i+1)=omitted w f m q i+1 := by
  have b := (limits g i).2.2
  have d := (a i).2
  unfold omitted
  by_cases e : i=w
  · subst i;rw [if_pos (by omega),if_neg (by omega)];omega
  split <;> split <;> omega

theorem advance_sum (w k : Nat) :
    Offsets.tri k+min k w+Offsets.tri (k+1-w)=Offsets.tri (k+1)+Offsets.tri (k-w) := by
  have eq (x : Nat) : Offsets.tri (x+1)=Offsets.tri x+x := rfl
  rw [eq k]
  by_cases low : k<w
  · rw [show k+1-w=0 by omega,show k-w=0 by omega]
    omega
  rw [show k+1-w=k-w+1 by omega,eq (k-w)]
  omega

theorem sum_exact (g : Range m q f) (cap : f (width q k*m)<2*m) {w : Nat}
    (a : Single m q w f) :
    drops m q f (k+1)+Offsets.tri (k+1-w)+omitted w f m q (k+1) =
      Offsets.tri (k+1)+(k+1) := by
  induction k with
  | zero =>
    rw [count_between g cap,(a 0).1,drops]
    have t := advance_omitted g a 0
    rw [show omitted w f m q 0=0 by simp [omitted]] at t
    have d := advance_sum w 0
    rw [Nat.zero_sub] at d
    simp only [Offsets.tri] at *
    omega
  | succ k ih =>
    have u := next_w q k
    have c := ih (Nat.lt_of_le_of_lt (g.mono _ _ (Nat.mul_le_mul_right m
      (by omega : width q k≤width q (k+1)))) cap)
    rw [count_between g cap,(a (k+1)).1]
    have t := advance_omitted g a (k+1)
    have d := advance_sum w (k+1)
    omega

#print axioms advance_omitted
#print axioms sum_exact
end After
