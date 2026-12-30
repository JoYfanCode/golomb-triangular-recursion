import Boundary.Probe

/-! All shifts between the two extremal ones are realizable.
On ordered inputs the two queried coordinates are min and max. -/
namespace Boundary
namespace Offsets
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m k w r h : Nat} {a : Nat → Nat}

def head (hm : 1≤m) : Fin m := ⟨0,hm⟩
def last (hm : 1≤m) : Fin m := ⟨m-1,by omega⟩
def rule (hm : 1≤m) (k w : Nat) (x : Vec m) :=
  min (x (last hm)) (max (x (head hm)) (if x (head hm)<w then k-1 else k))

variable {hm : 1≤m}

theorem inside (hm : 1≤m) (k w : Nat) : Internal (rule hm k w) := by
  intro x l u lo b
  have := b (last hm)
  have := b (head hm)
  unfold rule
  omega

theorem ordered (hm : 1≤m) (k w : Nat) : Isotone (rule hm k w) := by
  intro x y _ _ b
  have := b (last hm)
  have := b (head hm)
  unfold rule
  split <;> split <;> omega

variable (law : Solution (rule hm k w) a)
include law

theorem front (km : k≤m) (t : Nat) (l : 1≤t) (u : t≤k) :
    a (m+t-1) = t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases sm : t=0
    · subst t
      rw [show m+(0+1)-1=m by omega]
      exact law.initial m hm (Nat.le_refl _)
    have v := ih (by omega) (by omega)
    rw [show m+(t+1)-1=m+t by omega]
    have atLast : row m a (m+t) (last hm) = t := by
      unfold row address last
      dsimp
      rw [show m+t-(m-1+1)=t by omega,law.initial t (by omega) (by omega)]
      exact v
    rw [law.update _ (by omega),rule,atLast]
    split <;> omega

theorem at_step (km : k≤m) (wk : w≤k) (lo : 1≤r) (hi : r≤k)
    (prev : a (m+k-1+(r-1))=k) :
    a (m+k-1+r) = (if r<w then k else k+1) := by
  let n := m+k-1+r
  have smooth := stairs law (inside _ _ _) (ordered _ _ _)
  have left : row m a n (head hm) = r := by
    change a (n-a (n-1))=_
    rw [show n-1 = m+k-1+(r-1) by unfold n;omega,prev,
      show n-k=m+r-1 by unfold n;omega]
    exact front law km r lo hi
  have right : k ≤ row m a n (last hm) := by
    have old : a (n-m)≤r := by
      by_cases sm : n-m ≤ m
      · rw [law.initial _ (by unfold n;omega) sm]
        omega
      have := (smooth.compare hm (v:=n-m) (by omega)).2
      have := law.initial m hm (Nat.le_refl _)
      unfold n at *;omega
    have v := front law km k (by omega) (by omega)
    unfold row address last
    dsimp
    rw [Nat.sub_add_cancel hm]
    exact Nat.le_trans (Nat.le_of_eq v.symm) (smooth.compare (by omega) (by unfold n at *;omega)).1
  change a n=_
  rw [law.update n (by unfold n;omega),rule,left]
  by_cases b : r<w
  · simp only [if_pos b]
    omega
  simp only [if_neg b];omega

#print axioms front
#print axioms at_step
end Offsets
end Boundary
