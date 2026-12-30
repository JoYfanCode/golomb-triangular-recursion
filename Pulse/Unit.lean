import Pulse.Down

/-! A single upward error of size one at n=4 also breaks the
eventual exact frequency law. There are no further perturbations. -/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

def table (n : Nat) :=
  ([0,1,2,2,4,2,5,3,3,6,5,6,6,4,6,7,7,6,7,7,5][n]?).getD 0

theorem finite : ∀ i : Fin 21, 2≤i.val → i.val≠4 → table i.val=next table i.val := by
  decide +kernel

theorem same (g : Law a 4 4) (i : Nat) (l : 1≤i) (u : i≤20) : a i=table i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases sm : i=1
    · rw [sm,g.start];rfl
    by_cases special : i=4
    · rw [special,g.at_p];rfl
    have e : table i=next table i := finite ⟨i,by omega⟩ (by dsimp;omega) (by dsimp;omega)
    have ok := g.address i (by omega)
    rw [g.step i (by omega) special,e,next,next,← ih (i-1) (by omega) (by omega) (by omega),
       ih (i-a (i-1)) ok.2 ok.1 (by omega)]

theorem short (g : Law a 4 4) : Start a 2 3 8 7 := by
  have t : cut 8 7=20 := by decide
  refine ⟨by decide,by decide,by decide,by decide,⟨by decide,?_⟩,
      fun i l => g.step i (by omega) (by omega),?_⟩
  · intro j u
    rw [t,same g _ (by omega) (by omega)]
    have r : ∀ j : Fin 7, table (20-j.val)+loss 2 3 j.val=7 := by decide +kernel
    exact r ⟨j,u⟩
  intro i l u
  rw [same g _ l (by omega)]
  have e : ∀ i : Fin 14, table i.val<7 := by decide +kernel
  exact e ⟨i,by omega⟩

theorem unit :
    (∃ a, Law a 4 4) ∧ ∀ a, Law a 4 4 →
     a 4=next a 4+1 ∧ ∀ k, 7≤k →
     Frequency a k (k+(if k%3=0 then 1 else 0)) ∧
     a (tri k-8)+2=k ∧ a (tri k-9)=k := by
  refine ⟨⟨seq 4 4,canonical (by decide) (by decide) (by decide)⟩,?_⟩
  intro a g
  have w := short g
  have e : next a 4=3 := (stair g 4 (by decide) 2 (by decide) (by decide)).2 (by decide)
  refine ⟨by rw [g.at_p,e],?_⟩
  intro k hk
  have v := drops w hk
  unfold cut at v
  refine ⟨?_,v.1,by rw [show tri k-9=tri k-8-1 by omega];exact v.2⟩
  have h := frequency w hk
  have f : bit 2 3 k=(if k%3=0 then 1 else 0) := by
    unfold bit Mark
    split <;> split <;> omega
  rw [f] at h
  exact h

theorem not_stable (g : Law a 4 4) (N : Nat) :
    ∃ k, N<k ∧ Frequency a k (k+1) ∧ ¬Frequency a k k := by
  let k := 3*(N+4)
  have f := (unit.2 a g).2 k (by unfold k;omega)
  have v : Frequency a k (k+1) := by
    simpa only [if_pos (show k%3=0 by unfold k;omega)] using f.1
  refine ⟨k,by unfold k;omega,v,?_⟩
  intro w
  have := v.unique w
  omega

#check unit
#print axioms same
#print axioms unit
#print axioms not_stable
end Pulse
