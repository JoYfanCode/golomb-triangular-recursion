import Boundary.Offsets

/-! The length of a single transitional block interpolates between any
two consecutive rank rules. These intervals exhaust the possible shifts. -/
namespace Boundary
namespace Offsets
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m k w r h : Nat} {a : Nat → Nat}

variable {hm : 1≤m}

theorem middle (law : Solution (rule hm k w) a) (km : k≤m) (wl : 1≤w) (wk : w≤k) :
    first a (k+1)=m+k-1+w := by
  have e : ∀ i, i<w → a (m+k-1+i)=k := by
    intro i
    induction i with
    | zero =>
      intro _
      exact front law km _ (by omega) (by omega)
    | succ i ih =>
      intro b
      have v := at_step law km wk (r:=i+1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel];exact ih (by omega))
      rwa [if_pos b] at v
  have h := at_step law km wk (r:=w) wl wk (e _ (by omega))
  rw [if_neg (by omega)] at h
  have q := stairs law (inside _ _ _) (ordered _ _ _)
  have f : Start a (k+1) (m+k-1+w) := by
    refine ⟨by omega,h,?_⟩
    intro i l u
    have := (q.compare (v:=m+k-1+(w-1)) l (by omega)).1
    have := e (w-1) (by omega)
    omega
  exact f.identify

theorem standard_after (law : Solution (rule hm k w) a) (wk : w≤k)
    (u : k≤h) (v : 1≤h) :
    first a (h+1+1) = first a (h+1)+(h+1) := by
  apply (single_test hm law (inside _ _ _) (ordered _ _ _) v).2
  have l : probe m h (head hm)=h := by
    unfold probe head;dsimp;rw [if_pos (show 0<h by omega)]
  have r : h≤probe m h (last hm) := by unfold probe;split <;> omega
  rw [rule,l,if_neg (by omega)]
  omega

theorem at_height (law : Solution (rule hm k w) a) (km : k≤m)
    (wl : 1≤w) (wk : w≤k) (u : k≤h) :
    2*first a (h+1)+k*(k-1)=2*m+h*(h+1)+2*(w-1) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases b : h+1=k
    · rw [b,middle law km wl wk]
      have f : k*(k+1)=k*(k-1)+2*k := by
        have j : k*k=k*(k-1)+k := by
          conv => lhs;arg 2;rw [← Nat.sub_add_cancel (show 1≤k by omega)]
          rw [Nat.mul_succ]
        rw [Nat.mul_succ];omega
      omega
    rw [standard_after law wk (by omega : k≤h) (by omega)]
    have := ih (by omega)
    rw [Nat.mul_succ (h+1) (h+1),Nat.succ_mul h (h+1)]
    omega

def tri : Nat → Nat
 | 0 => 0
 | x+1 => tri x+x

theorem double_tri (i : Nat) : 2*tri i=i*(i-1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    by_cases b : i=0
    · subst i;decide
    have j : i*i=i*(i-1)+i := by
      conv => lhs;arg 2;rw [← Nat.sub_add_cancel (show 1≤i by omega)]
      rw [Nat.mul_succ]
    rw [tri,Nat.add_sub_cancel,Nat.succ_mul i i]
    omega

theorem represent {p : Nat} (lo : 1≤m) (hi : p≤tri m) :
    ∃ k w, k≤m ∧ 1≤w ∧ w≤k ∧ p+(w-1)=tri k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases b : 1≤m ∧ p≤tri m
    · obtain ⟨k,w,l,r,t,e⟩ := ih b.1 b.2
      exact ⟨k,w,by omega,r,t,e⟩
    rw [tri] at hi
    refine ⟨m+1,tri m+m-p+1,by omega,by omega,?_,?_⟩
    · by_cases sm : m=0
      · subst m
        rw [tri];omega
      omega
    rw [tri]
    omega

theorem realize {B : Nat} (pos : 1≤m) (l : 2*m≤B) (u : 2*B≤2*m+m*(m+1)) :
    ∃ F : Op m, Internal F ∧ Isotone F ∧ first (seq F) (m+1)=B := by
  have z := double_tri (m+1)
  have e : m*(m+1)=2*tri (m+1) := by
    rw [z,Nat.add_sub_cancel,Nat.mul_comm]
  let p := m+tri (m+1)-B
  have y : p≤tri m := by unfold p; rw [tri];omega
  obtain ⟨k,w,km,wl,wk,fit⟩ := represent pos y
  let f := rule pos k w
  refine ⟨f,inside _ _ _,ordered _ _ _,?_⟩
  have r := at_height (canonical (inside pos k w)) km wl wk (h:=m) km
  have j := double_tri k
  unfold p at fit
  unfold f
  omega

#print axioms at_height
#print axioms realize
end Offsets
end Boundary
