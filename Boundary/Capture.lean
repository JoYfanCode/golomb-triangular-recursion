import Boundary.Anchor

/-! No assumption that the rule increases with any of its inputs.
Each sufficiently long increasing stretch locks the entire future. -/
namespace Boundary
namespace Anchor
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {m : Nat} {F : Op m} {a : Nat → Nat} {s k N D : Nat}

def Quiet (a : Nat → Nat) (N U : Nat) :=
  ∀ i, N≤i → i<U → a i ≤ a (i+1)

theorem compare {u v R : Nat} (q : Quiet a N R)
    (lo : N≤u) (l : u≤v) (up : v≤R) : a u ≤ a v := by
  induction v with
  | zero => rw [show u=0 by omega];omega
  | succ v ih =>
    by_cases b : u=v+1
    · rw [b];omega
    exact Nat.le_trans (ih (by omega) (by omega)) (q _ (by omega) (by omega))

theorem slow_on (law : Solution F a) (g : Internal F) (hn : 1≤N) (d : m≤D)
    (top : ∀ i, N≤i → i≤N+4*D → a i≤D)
    (q : Quiet a N (N+4*D)) {u v : Nat}
    (l : N+D≤u) (b : u≤v) (r : v≤N+4*D) :
    a v+u ≤ a u+v := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases z : u=v+1
    · rw [z];omega
    have := ih (by omega) (by omega)
    have f (j : Fin m) : 1 ≤ row m a (v+1) j ∧ row m a (v+1) j ≤ a v := by
      have m1 := law.legal (v+1) (by omega) j
      have m2 := top (v+1-(j.val+1)) (by omega) (by omega)
      exact ⟨(law.bounds g _ m1.1).1,compare q (by unfold address;omega) (by omega) (by omega)⟩
    have := (g _ _ _ (by decide) f).2
    have := law.update (v+1) (by omega)
    omega

theorem rising (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (hn : 1≤N) (d : m≤D)
    (range : ∀ i, N≤i → i≤N+4*D → m<a i ∧ a i≤D)
    (q : Quiet a N (N+4*D)) (l : N+2*D≤s) (r : s≤N+3*D)
    (rise : a (s-1)<a s) : Block a s (a s) := by
  intro n lo hi
  have cap := range s (by omega) (by omega)
  have f (j : Fin m) : 1 ≤ row m a n j ∧ row m a n j ≤ a (s-1) := by
    have v := law.legal n (by omega) j
    have u := range (n-(j.val+1)) (by omega) (by omega)
    have z : address a n j < s := by
      unfold address
      by_cases w : s≤n-(j.val+1)
      · have := compare q (by omega) w (by omega);omega
      have := slow_on law g hn d (fun i a b => (range i a b).2) q
        (u:=n-(j.val+1)) (v:=s) (by omega) (by omega) (by omega)
      omega
    exact ⟨(law.bounds g _ v.1).1,compare q (by unfold address;omega) (by omega) (by omega)⟩
  have := (g _ _ _ (by decide) f).2
  have := law.update n (by omega)
  have := compare q (by omega) lo (by omega)
  omega

theorem captured (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (hn : 1≤N) (d : m≤D)
    (range : ∀ i, N≤i → i≤N+4*D → m<a i ∧ a i≤D)
    (q : Quiet a N (N+4*D)) : Locked m a := by
  by_cases b : ∃ s, N+2*D≤s ∧ s≤N+3*D ∧ a (s-1)<a s
  · obtain ⟨s,l,u,r⟩ := b
    have := range s (by omega) (by omega)
    exact ⟨s,a s,by omega,by omega,rising hm law g hn d range q l u r⟩
  have h := range (N+2*D) (by omega) (by omega)
  refine ⟨N+2*D,a (N+2*D),by omega,by omega,?_⟩
  intro i l u
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases w : i+1=N+2*D
    · rw [w]
    have := ih (by omega) (by omega)
    have := q i (by omega) (by omega)
    have z : ¬ a (i+1-1)<a (i+1) := fun j => b ⟨_,by omega,by omega,j⟩
    rw [Nat.add_sub_cancel] at z
    omega

#print axioms slow_on
#print axioms rising
#print axioms captured
end Anchor
end Boundary
