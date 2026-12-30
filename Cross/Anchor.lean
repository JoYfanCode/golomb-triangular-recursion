import Cross.Trap

/-! Initializing the shared chain within the exact staircase. -/
namespace Cross.Rungs
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T Z S R n : Nat} {g : Nat → Nat} {F : Op m}
variable {z U : Nat → Nat}

theorem construct (rate : Rate L g) (p : 1≤Z) (s : Z<64*L) (S : Nat) :
    Chain g (levels g Z) (clocks (levels g Z) S) Z S := by
  refine ⟨rfl,fun _ => rfl,?_,rfl,fun _ => rfl,p,?_⟩
  · rw [levels,levels,rate.flat s]
  · intro i
    rw [levels]
    have := rate.positive (levels g Z i)
    omega

theorem init (w : Window m L A T) (rate : Rate L g) (f : Pinched F g)
    (u : Isotone F) :
    ∃ S, S ≤ 256*(L*L) ∧ Opening F (16*L) S := by
  let G := clipped w.positive F
  let a := seq G
  let Z := 16*L
  have g0 : Internal G := internal w.positive rate f
  have law : Solution G a := canonical g0
  have reg : Regular m a := regular w.positive law g0 (ordered _ u)
  have size := w.space
  have sm : m<Z := by unfold Z;omega
  have h : 2≤Z := by unfold Z;omega
  let S := first a Z
  have p : 1≤S := (reg.starts Z h).pos
  have e : first a (Z+1) = S+Z := reg.full law g0 sm
  have sq : Z*Z = 256*(L*L) := by
    unfold Z
    rw [Nat.mul_mul_mul_comm 16 L 16 L]
  have budget : S+Z ≤ 256*(L*L) := by
    have d := (reg.bracket (k:=Z+1) (by omega)).2
    rw [Nat.add_sub_cancel, e, Nat.succ_mul Z Z, sq] at d
    have b := Nat.mul_le_mul_right Z (show 3≤Z by unfold Z;omega)
    omega
  have eq (n : Nat) (lo : 1≤n) (hi : n≤S+Z) : seq F n = a n :=
    shadow w rate f u lo (by omega)
  refine ⟨S,by omega,sm,p,?_,?_,?_⟩
  · refine ⟨fun i _ hi => seq_init i hi,?_,fun i hi _ => seq_update i hi⟩
    intro n mn hn j
    have same := eq (n-(j.val+1)) (by omega) (by omega)
    have ok := law.legal n mn j
    unfold address at ok ⊢
    rw [same]
    exact ok
  · change seq F (S+Z) = Z+1
    rw [eq _ (by omega) (Nat.le_refl _), ← e]
    exact (reg.starts (Z+1) (by omega)).atStart
  · intro n ns hi
    rw [eq n (by omega) (Nat.le_of_lt hi)]
    exact (reg.interval h (by omega)).2 ⟨ns,by rw [e];exact hi⟩

theorem exists_chain (w : Window m L A T) (rate : Rate L g) (f : Pinched F g)
    (u : Isotone F) :
    ∃ (z U : Nat → Nat) (S : Nat),
    S ≤ 256*(L*L) ∧ Opening F (16*L) S ∧ Chain g z U (16*L) S := by
  obtain ⟨s,t,b⟩ := init w rate f u
  have := rate.size
  exact ⟨_,_,s,t,b,construct rate (by omega) (by omega) s⟩

#print axioms init
#print axioms exists_chain
end Cross.Rungs
