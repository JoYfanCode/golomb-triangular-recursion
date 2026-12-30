import Pulse.Unit

/-! Exact instability with very small pointwise error. In the late
downward example, every term lies between the ordinary value minus d
and the ordinary value plus one. -/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

theorem close (dd : 2≤d) (u : d+2≤H) (g : Law a (pulse H) (H-d))
    (i k : Nat) (l : tri k<i) (r : i≤tri (k+1)) :
    a i ≤ k+2 ∧ k+1 ≤ a i+d := by
  by_cases sm : i<pulse H
  · have := (stair g i (by omega) k l r).1 sm
    omega
  have v := location (H:=H) (by omega)
  have hk : H≤k+1 := by
    by_cases sm' : k+1≤H-1
    · have := tri_mono sm'
      unfold pulse at sm
      omega
    omega
  have t := begins dd u g
  have w : tri (k+1)=tri k+k+1 := by rw [tri]
  by_cases last : i=tri (k+1)
  · have q := (rows t (k+2) (by omega)).2 (k+1) (by omega)
    have f : cut 1 (k+2)-(k+1)=i := by
      unfold cut
      rw [tri];omega
    rw [f,loss,if_neg (by omega),bit] at q
    split at q <;> omega
  have q := (rows t (k+1) hk).2 (tri (k+1)-1-i) (by omega)
  rw [show cut 1 (k+1)-(tri (k+1)-1-i)=i by unfold cut;omega] at q
  unfold loss bit at q
  split at q <;> (try split at q) <;> omega
theorem unit_close (g : Law a 4 4) (i k : Nat) (l : tri k<i) (r : i≤tri (k+1)) :
    a i ≤ k+1+2 ∧ k+1 ≤ a i+2 := by
  by_cases sm : k<6
  · have u := tri_mono (show k+1≤6 by omega)
    rw [show tri 6=21 by decide] at u
    by_cases large : i=21
    · have h := (rows (short g) 8 (by decide)).2 7 (by decide)
      have t : a 21+0=8 := by exact h
      by_cases small : k≤4
      · have v := tri_mono (show k+1≤5 by omega)
        rw [show tri 5=15 by decide] at v;omega
      rw [large];omega
    rw [same g i (by omega) (by omega)]
    have test : ∀ i : Fin 21, ∀ k : Fin 6, tri k.val<i.val → i.val≤tri (k.val+1) →
        table i.val≤k.val+1+2 ∧ k.val+1≤table i.val+2 := by decide +kernel
    exact test ⟨i,by omega⟩ ⟨k,by omega⟩ l r
  have t := short g
  have w : tri (k+1)=tri k+k+1 := by rw [tri]
  by_cases last : i+8>tri (k+1)
  · have q := (rows t (k+2) (by omega)).2 (tri (k+2)-8-i)
        (by rw [tri];omega)
    rw [show cut 8 (k+2)-(tri (k+2)-8-i)=i by unfold cut;rw [tri];omega] at q
    unfold loss bit at q
    split at q <;> (try split at q) <;> omega
  have q := (rows t (k+1) (by omega)).2 (tri (k+1)-8-i) (by omega)
  rw [show cut 8 (k+1)-(tri (k+1)-8-i)=i by unfold cut;omega] at q
  unfold loss bit at q
  split at q <;> (try split at q) <;> omega

#print axioms close
#print axioms unit_close
end Pulse
