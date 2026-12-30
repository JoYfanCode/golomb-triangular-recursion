import Cross.Arithmetic
/-! Height defects at offsets measured from the beginning of a row.
Lags j in this file start at 0 and refer to time n-(j+1). -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

def dent (l e r : Nat) :=
  if r%2=0 then 0 else if r<2*l then 2 else if r=2*l+1 then e else 0

def lag (u h r j : Nat) :=
  if r≤j then 2 else dent u h (r-(j+1))

def hit (l e u h z r j : Nat) :=
  if r+lag u h r j<2 then z else dent l e (r+lag u h r j-2)

structure Shape (l e u h z : Nat) : Prop where
  old : e≤1
  fresh : h≤1
  prior : z≤2
  nonempty : 0<l → z=2
  growing : l≤u
  short : u≤l+1
  hold : l=u → h=1

theorem dent_le (v : e≤1) (l r : Nat) : dent l e r≤2 := by
  unfold dent
  (repeat' split) <;> omega
theorem dent_end (v : 2*l+1<r) : dent l e r=0 := by
  unfold dent
  (repeat' split) <;> omega
theorem dent_even (v : r%2=0) : dent l e r=0 := by rw [dent,if_pos v]
theorem dent_here (l e : Nat) : dent l e (2*l+1)=e := by
  unfold dent
  (repeat' split) <;> omega

theorem lag_le (v : h≤1) (u r j : Nat) : lag u h r j≤2 := by
  rw [lag];split
  · omega
  apply dent_le v

theorem lag_one (_v : h≤1) :
    lag u h r j=1 ↔ r=2*u+j+2 ∧ h=1 := by
  unfold lag dent
  (repeat' split) <;> omega

theorem lag_start (f : j<r) (g : j%2=0) (o : r%2=1) :
    lag u h r j=0 := by
  rw [lag,if_neg (by omega)]
  exact dent_even (by omega)

theorem lag_other (f : ¬(j<r ∧ j%2=0)) (o : r%2=1) (v : r≤2*u+1) :
    lag u h r j=2 := by
  unfold lag dent
  (repeat' split) <;> omega

theorem even (b : Shape l e u h z) (v : r%2=0) :
    hit l e u h z r j=if r=2*l+2 ∧ u=l ∧ j=0 then e else 0 := by
  have sm := lag_le b.fresh u r j
  have lo := b.growing
  have eq := lag_one (u:=u) (r:=r) (j:=j) b.fresh
  by_cases f : lag u h r j=1
  · have := eq.mp f
    rw [hit,f,if_neg (show ¬r+1<2 by omega)]
    split
    · rw [show r+1-2=2*l+1 by omega,dent_here]
    apply dent_end (by omega)
  rw [hit,if_neg (show ¬r+lag u h r j<2 by
    by_cases zero : r=0
    · rw [lag,if_pos (show r≤j by omega)];omega
    omega),dent_even (by omega)]
  rw [if_neg]
  rintro ⟨w,t,k⟩
  have := b.hold t.symm
  omega

theorem inside (b : Shape l e u h z) (v : r%2=1) (a : r<2*l+1) :
    hit l e u h z r j=2 := by
  have lz := b.nonempty (by omega)
  have bu := b.growing
  by_cases spec : j<r ∧ j%2=0
  · rw [hit,lag_start spec.1 spec.2 v]
    unfold dent
    (repeat' split) <;> omega
  rw [hit,lag_other spec v (by omega)]
  unfold dent
  (repeat' split) <;> omega

theorem pivot (b : Shape l e u h z) :
    hit l e u h z (2*l+1) j=if j<2*l+1 ∧ j%2=0 then z else e := by
  have bu := b.growing
  by_cases spec : j<2*l+1 ∧ j%2=0
  · rw [if_pos spec,hit,lag_start spec.1 spec.2 (by omega)]
    by_cases ll : l=0
    · rw [if_pos (by omega)]
    have := b.nonempty (by omega)
    unfold dent
    (repeat' split) <;> omega
  rw [if_neg spec,hit,lag_other spec (by omega) (by omega),if_neg (by omega),
    Nat.add_sub_cancel,dent_here]

theorem behind (b : Shape l e u h z) :
    hit l e u h z (2*l+3) j=if j<2*l+3 ∧ j%2=0 then e else 0 := by
  have bu := b.growing
  by_cases spec : j<2*l+3 ∧ j%2=0
  · rw [if_pos spec,hit,lag_start spec.1 spec.2 (by omega),if_neg (by omega),
        show 2*l+3+0-2=2*l+1 by omega,dent_here]
  have aa : 1≤lag u h (2*l+3) j := by
    by_cases eq : l=u
    · have := b.hold eq
      unfold lag dent
      (repeat' split) <;> omega
    rw [lag_other spec (by omega) (by omega)]
    omega
  rw [if_neg spec,hit,if_neg (by omega)]
  exact dent_end (by omega)

theorem clear (u : Nat) (f : 2*l+3<r) : hit l e u h z r j=0 := by
  rw [hit,if_neg (by omega)]
  exact dent_end (by omega)

#print axioms even
#print axioms inside
#print axioms pivot
#print axioms behind
end After
