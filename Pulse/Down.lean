import Pulse.Clean

/-!
For any d≥2 and H≥d+2 lower exactly the penultimate term in the H-row
by d. The relative leading term survives, while every (d+1)-st high
level acquires an extra occurrence.
-/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

def pulse (H : Nat) := tri H-1

theorem pulse_pos (hh : 4≤H) : H≤pulse H := by
  have t := tri_ge (H-1)
  have f : tri H=tri (H-1)+H := by
    conv => lhs;rw [← Nat.sub_add_cancel (show 1≤H by omega),tri]
    omega
  unfold pulse;omega

theorem location (hh : 4≤H) :
    tri (H-2)+H-1=tri (H-1) ∧ tri (H-1)+H=tri H := by
  cases H with
  | zero => omega
  | succ h =>
    cases h with
    | zero => omega
    | succ i =>
      change tri i+(i+1+1)-1=tri (i+1) ∧ tri (i+1)+(i+1+1)=tri (i+1+1)
      constructor
      · rw [tri];omega
      have f : tri (i+1+1)=tri (i+1)+(i+1)+1 := by rw [tri]
      omega

theorem lowered (hh : 4≤H) (g : Law a (pulse H) z) :
    next a (pulse H)=H := by
  have := location hh
  have h := pulse_pos hh
  have r := (stair g (pulse H) (by omega) (H-1) (by unfold pulse;omega)
    (by rw [Nat.sub_add_cancel (by omega)];unfold pulse;omega)).2 (by omega)
  omega

theorem begins (dd : 2≤d) (u : d+2≤H) (g : Law a (pulse H) (H-d)) :
    Start a d (H-1) 1 H := by
  have hh : 4≤H := by omega
  have v := location hh
  have l := pulse_pos hh
  have e : cut 1 H=pulse H := rfl
  refine ⟨dd,by omega,u,by omega,⟨by omega,?_⟩,?_,?_⟩
  · intro j small
    rw [e]
    by_cases b : j=0
    · rw [b,Nat.sub_zero,g.at_p,show loss d (H-1) 0=d by rfl];omega
    by_cases t : j=H-1
    · have r := (stair g (pulse H-j) (by omega) (H-2)
        (by unfold pulse;omega)
        (by rw [show H-2+1=H-1 by omega];unfold pulse;omega)).1 (by omega)
      have good : Mark d (H-1) j := by rw [t];exact ⟨Nat.le_refl _,by rw [Nat.sub_self,Nat.zero_mod]⟩
      rw [loss,if_neg b,bit,if_pos good];omega
    have r := (stair g (pulse H-j) (by omega) (H-1) (by unfold pulse;omega)
        (by rw [Nat.sub_add_cancel (by omega)];unfold pulse;omega)).1 (by omega)
    have bad : ¬Mark d (H-1) j := fun b => by have := b.1;omega
    rw [loss,if_neg b,bit,if_neg bad];omega
  · intro i f
    exact g.step i (by omega) (by omega)
  intro i hi lo
  have t := prior g hi (by omega) (show i≤tri (H-1) by unfold pulse at *;omega)
  omega

theorem general (dd : 2≤d) (u : d+2≤H) :
    (∃ a, Law a (pulse H) (H-d)) ∧ ∀ a, Law a (pulse H) (H-d) →
    next a (pulse H)=a (pulse H)+d ∧
    ∀ k, H≤k →
      Frequency a k (k+(if (k-(H-1))%(d+1)=0 then 1 else 0)) ∧
      a (tri k-1)+d=k ∧ a (tri k-2)=k := by
  have p := pulse_pos (H:=H) (by omega)
  refine ⟨⟨seq (pulse H) (H-d),canonical (by omega) (by omega) (by omega)⟩,?_⟩
  intro a g
  have start := begins dd u g
  refine ⟨by rw [lowered (by omega) g,g.at_p];omega,?_⟩
  intro k hk
  have v := drops start hk
  unfold cut at v
  refine ⟨?_,v.1,by rw [show tri k-2=tri k-1-1 by omega];exact v.2⟩
  have w := frequency start hk
  unfold bit Mark at w
  simp only [show H-1≤k by omega,true_and] at w
  exact w

theorem arbitrarily_late (N : Nat) :
    ∃ H, N<pulse H ∧ 4≤H ∧ (∃ a, Law a (pulse H) (H-2)) ∧
     ∀ a, Law a (pulse H) (H-2) →
       next a (pulse H)=a (pulse H)+2 ∧
       ∀ k, H≤k → Frequency a k (k+(if (k-(H-1))%3=0 then 1 else 0)) ∧
       a (tri k-1)+2=k ∧ a (tri k-2)=k := by
  exact ⟨N+4,by have := pulse_pos (H:=N+4) (by omega);omega,by omega,
     general (d:=2) (by omega) (by omega)⟩

#check general
#check arbitrarily_late
#print axioms begins
#print axioms general
#print axioms arbitrarily_late
end Pulse
