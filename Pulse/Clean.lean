import Pulse.Tail

/-! The exact unperturbed prefix, including the value which the
unmodified formula prescribes at the exceptional index. -/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

theorem cover (i : Nat) (l : 1≤i) : ∃ k, tri k<i ∧ i≤tri (k+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases sm : i=0
    · exact ⟨0,by rw [sm];decide⟩
    obtain ⟨k,w,v⟩ := ih (by omega)
    by_cases u : i=tri (k+1)
    · exact ⟨k+1,by omega,by rw [tri];omega⟩
    exact ⟨k,by omega,by omega⟩

theorem stair (g : Law a p z) (i : Nat) (u : i≤p) (k : Nat)
    (l : tri k<i) (r : i≤tri (k+1)) :
    (i<p → a i=k+1) ∧ (2≤i → next a i=k+1) := by
  induction i using Nat.strongRecOn generalizing k with
  | ind i ih =>
    cases k with
    | zero =>
      have : i=1 := by rw [tri] at l;rw [show tri (0+1)=1 by decide] at r;omega
      rw [this]
      exact ⟨fun _ => g.start,by omega⟩
    | succ k =>
      have b : tri (k+1)=tri k+k+1 := by rw [tri]
      have c : tri (k+1+1)=tri (k+1)+(k+1)+1 := by rw [tri]
      have ok : 2≤i := by omega
      have ranges : tri k<i-a (i-1) ∧ i-a (i-1)≤tri (k+1) := by
        by_cases f : i=tri (k+1)+1
        · have e := (ih (i-1) (by omega) (by omega) k (by omega) (by omega)).1 (by omega)
          omega
        have e := (ih (i-1) (by omega) (by omega) (k+1) (by omega) (by omega)).1 (by omega)
        omega
      have addr := g.address i ok
      have w := (ih (i-a (i-1)) addr.2 (by omega) k ranges.1 ranges.2).1 (by omega)
      have t : next a i=k+1+1 := by rw [next,w]
      exact ⟨fun lt => (g.step i ok (by omega)).trans t,fun _ => t⟩

theorem prior (g : Law a p z) (l : 1≤i) (u : i<p) (v : i≤tri k) : a i≤k := by
  obtain ⟨j,b,t⟩ := cover i l
  have r := (stair g i (by omega) j b t).1 u
  by_cases sm : k≤j
  · have := tri_mono sm
    omega
  omega

def SameBefore (a b : Nat → Nat) (p : Nat) := ∀ i, 1≤i → i<p → a i=b i

theorem agree (g : Law a p z) (f : Law b p h) : SameBefore a b p := by
  intro i l u
  obtain ⟨j,x,y⟩ := cover i l
  exact ((stair g i (Nat.le_of_lt u) j x y).1 u).trans ((stair f i (Nat.le_of_lt u) j x y).1 u).symm

theorem staircase (g : Law a p z) (fix : a p=next a p)
    (i : Nat) (k : Nat) (l : tri k<i) (r : i≤tri (k+1)) : a i=k+1 := by
  have alt : Law a (i+p+1) (a (i+p+1)) := by
    refine ⟨g.start,g.bound,rfl,?_⟩
    intro j h _
    by_cases t : j=p
    · rw [t];exact fix
    exact g.step j h t
  exact (stair alt _ (by omega) k l r).1 (by omega)

#print axioms stair
#print axioms prior
#print axioms agree
#print axioms staircase
end Pulse
