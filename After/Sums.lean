import After.Pattern

/-! All but three offsets in a row have identical inherited values.
Only the two types of odd exceptional offset and a single even offset
require a count of the entries. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

def weight (m l : Nat) := min ((m+1)/2) (l+1)
def mix (m l x y : Nat) := x*weight m l+y*(m-weight m l)
def ballot (l x y j : Nat) := if j<2*l+1 ∧ j%2=0 then x else y

theorem last_sum (f : Nat → Nat) (m : Nat) :
    total (fun j : Fin (m+1) => f j.val) =
    total (fun j : Fin m => f j.val)+f m := by
  induction m generalizing f with
  | zero => simp [total]
  | succ m ih =>
    have u := ih (fun i => f (i+1))
    simp only [total,Fin.val_succ,Fin.val_zero] at *
    omega

theorem weight_mono (m l : Nat) : weight m l≤m := by unfold weight;omega

theorem votes (m l x y : Nat) :
    total (fun j : Fin m => ballot l x y j.val)=mix m l x y := by
  induction m with
  | zero => simp [total,mix,weight]
  | succ m ih =>
    rw [last_sum,ih,ballot]
    have w := weight_mono m l
    unfold mix
    split
    · have h : weight (m+1) l=weight m l+1 := by unfold weight;omega
      rw [h,show m+1-(weight m l+1)=m-weight m l by omega,Nat.mul_succ]
      omega
    · have h : weight (m+1) l=weight m l := by unfold weight;omega
      rw [h,show m+1-weight m l=m-weight m l+1 by omega,Nat.mul_succ]
      omega

theorem combine {x y : Vec m} (b : ∀ j, x j+y j=p) : total x+total y=p*m := by
  induction m with
  | zero => rw [total,total,Nat.mul_zero]
  | succ m ih =>
    have t := ih (x:=fun j => x j.succ) (y:=fun j => y j.succ) (fun j => b j.succ)
    have w := b 0
    rw [total,total,Nat.mul_succ]
    omega

def Expect (F : Op m) (p t y : Nat) :=
  ∀ x : Vec m, total x + t = p*m → F x+1+y=p+2

structure Plan (F : Op m) (p l e u h z : Nat) : Prop extends Shape l e u h z where
  flat : Expect F p 0 0
  deep : 0<l → Expect F p (2*m) 2
  atPivot : Expect F p (mix m l z e) (dent u h (2*l+1))
  atNext : Expect F p (mix m (l+1) e 0) (dent u h (2*l+3))
  atEven : u=l → Expect F p e 0

def tally (m l e u h z r : Nat) :=
    total (fun j : Fin m => hit l e u h z r j.val)

theorem expected (hm : 1≤m) (f : Plan F p l e u h z) (r : Nat) :
    Expect F p (tally m l e u h z r) (dent u h r) := by
  have b := f.toShape
  have g := b.growing
  have w := b.short
  unfold tally
  by_cases ev : r%2=0
  · rw [dent_even ev]
    by_cases flagged : r=2*l+2 ∧ u=l
    · have a : (fun j : Fin m => hit l e u h z r j.val) =
          fun j : Fin m => ballot 0 e 0 j.val := by
        funext j
        rw [even b ev,ballot]
        (repeat' split) <;> omega
      rw [a,votes,show mix m 0 e 0=e by
        unfold mix
        rw [show weight m 0=1 by unfold weight;omega,Nat.mul_one,Nat.zero_mul,Nat.add_zero]]
      exact f.atEven flagged.2
    have a : (fun j : Fin m => hit l e u h z r j.val) = fun _ => 0 := by
      funext j
      rw [even b ev,if_neg (by omega)]
    rw [a,total_const,Nat.zero_mul]
    exact f.flat
  have odd : r%2=1 := by omega
  by_cases low : r<2*l+1
  · have a : (fun j : Fin m => hit l e u h z r j.val) = fun _ => 2 := by
      funext j;exact inside b odd low
    rw [a,total_const,dent,if_neg ev,if_pos (by omega)]
    exact f.deep (by omega)
  by_cases mid : r=2*l+1
  · subst r
    have a : (fun j : Fin m => hit l e u h z (2*l+1) j.val) =
        fun j : Fin m => ballot l z e j.val := by
      funext j;exact pivot b
    rw [a,votes]
    exact f.atPivot
  by_cases post : r=2*l+3
  · subst r
    have a : (fun j : Fin m => hit l e u h z (2*l+3) j.val) =
        fun j : Fin m => ballot (l+1) e 0 j.val := by
      funext j;rw [behind b,ballot,show 2*(l+1)+1=2*l+3 by omega]
    rw [a,votes]
    exact f.atNext
  have a : (fun j : Fin m => hit l e u h z r j.val) = fun _ => 0 := by
    funext j;exact clear u (by omega)
  rw [a,total_const,Nat.zero_mul,dent_end (by omega)]
  exact f.flat

#print axioms last_sum
#print axioms votes
#print axioms expected
end After
