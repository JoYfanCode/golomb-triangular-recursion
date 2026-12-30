import Cross.Rungs

/-! Propagating the two height witnesses through an arbitrary internal
    update on the shared chain. -/
namespace Cross.Rungs
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T Z S R n : Nat} {g : Nat → Nat} {F : Op m}
variable {z U : Nat → Nat}

structure Opening (F : Op m) (Z S : Nat) : Prop where
  room : m < Z
  pos : 1 ≤ S
  law : LegalTo F (seq F) (S+Z)
  last : seq F (S+Z) = Z+1
  strip : ∀ i, S≤i → i<S+Z → seq F i = Z

namespace Chain
variable (h : Chain g z U Z S)
include h

theorem initial (a : Opening F Z S) (lo : S≤n) (hi : n≤U 1) :
    Trap z U Z n (seq F n) := by
  have t2 : U 2=U 1+z 1 := h.tick 1
  have t3 : U 3=U 2+z 2 := h.tick 2
  have p := h.above 2
  have p0 := h.start
  rw [h.first,h.anchor] at t2
  rw [h.first] at hi
  by_cases b : n=S+Z
  · rw [b,a.last]
    exact ⟨⟨1,by rw [h.anchor]; omega,by change S+Z+Z+2 ≤ U 3;omega⟩,⟨1,by rw [h.anchor];omega,by rw [h.first];omega⟩⟩
  rw [a.strip n lo (by omega)]
  exact ⟨⟨0,by rw [h.height];omega,by change n+Z+2 ≤ U 2;omega⟩,⟨0,by rw [h.height];omega,by rw [h.origin];omega⟩⟩

theorem pass (hm : 1≤m) (f : Pinched F g) (a : Opening F Z S)
    (c : Close z Z m R) (late : U 1 < n) (stop : n ≤ U R)
    (ih : ∀ i, i<n → S≤i → Trap z U Z i (seq F i)) :
    (∀ j : Fin m, 1 ≤ address (seq F) n j ∧ address (seq F) n j < n) ∧
    Trap z U Z n (seq F n) := by
  have hz := a.room
  have hs := a.pos
  have u := h.first
  have lag (j : Fin m) : Trap z U Z (n-(j.val+1)) (seq F (n-(j.val+1))) :=
    ih _ (by omega) (by omega)
  have read (j : Fin m) : S ≤ address (seq F) n j ∧ address (seq F) n j < n :=
    h.inside hm c late stop (Nat.succ_pos _) (lag j)
  have step (j : Fin m) := ih _ (read j).2 (read j).1
  let v := row m (seq F) n
  have up (j : Fin m) : ∃ r, v j ≤ z r ∧ U (r+1) ≤ n :=
    h.upper hs c late stop (Nat.succ_pos _) (by omega) (lag j) (step j)
  have down (j : Fin m) : ∃ r, z r ≤ v j ∧ n+Z+2 ≤ U (r+1+2) :=
    h.lower c late stop (Nat.succ_pos _) (lag j) (step j)
  have cap (j : Fin m) : v j ≤ z R := by
    obtain ⟨r,b,s⟩ := up j
    have e : r≤R := by
      by_cases l : R≤r
      · have := h.later l
        have := h.above r
        rw [h.tick] at s
        omega
      omega
    exact Nat.le_trans b (h.rising e)
  obtain ⟨j,l⟩ := min_index hm v
  obtain ⟨k,w⟩ := max_index hm v cap
  obtain ⟨i,p,ti⟩ := down j
  obtain ⟨r,q,tr⟩ := up k
  have val := f v (z i) (z r) (Nat.le_trans h.start (h.above i))
    (fun x => ⟨Nat.le_trans p (l x),Nat.le_trans (w x) q⟩)
  rw [← h.nextHeight,← h.nextHeight] at val
  refine ⟨fun j => ⟨Nat.le_trans hs (read j).1,(read j).2⟩,?_⟩
  rw [seq_update n (by omega : m<n)]
  exact ⟨⟨i+1,val.1,ti⟩,⟨r+1,val.2,tr⟩⟩

theorem bracket (hm : 1≤m) (f : Pinched F g) (a : Opening F Z S)
    (c : Close z Z m R) (lo : S≤n) (stop : n ≤ U R) :
    Trap z U Z n (seq F n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n≤U 1
    · exact h.initial a lo small
    exact (h.pass hm f a c (by omega) stop
      (fun i l p => ih i l p (by omega))).2

theorem legal (hm : 1≤m) (f : Pinched F g) (a : Opening F Z S) (c : Close z Z m R) :
    LegalTo F (seq F) (U R) := by
  refine ⟨fun i _ e => seq_init i e,?_,fun i hi _ => seq_update i hi⟩
  intro i big e
  by_cases small : i≤U 1
  · rw [h.first] at small
    exact a.law.legal i big small
  exact (h.pass hm f a c (by omega) e
    (fun j l p => h.bracket hm f a c p (by omega))).1

end Chain
#print axioms Chain.bracket
#print axioms Chain.legal
end Cross.Rungs
