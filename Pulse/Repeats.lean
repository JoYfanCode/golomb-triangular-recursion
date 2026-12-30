import Pulse.Core

/-!
Right-to-left defects in a row of length k. A final drop d recurs
at offset zero. Single-unit losses sit at offsets s+(d+1)q.
-/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

def Mark (d s j : Nat) : Prop := s≤j ∧ (j-s)%(d+1)=0

instance (d s j : Nat) : Decidable (Mark d s j) := by unfold Mark;infer_instance

def bit (d s j : Nat) := if Mark d s j then 1 else 0
def loss (d s j : Nat) := if j=0 then d else bit d s j

theorem progress : Mark d s j ↔ ∃ z, j=s+(d+1)*z := by
  constructor
  · rintro ⟨le,t⟩
    obtain ⟨q,r⟩ := Nat.dvd_of_mod_eq_zero t
    exact ⟨q,by omega⟩
  rintro ⟨v,rfl⟩
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  exact Nat.mod_eq_zero_of_dvd ⟨v,rfl⟩

theorem spread (u : Mark d s i) (v : Mark d s j) (l : i<j) : i+(d+1)≤j := by
  obtain ⟨p,hp⟩ := progress.mp u
  obtain ⟨q,hq⟩ := progress.mp v
  have cmp : p<q := by
    by_cases b : q≤p
    · have := Nat.mul_le_mul_left (d+1) b
      omega
    omega
  have := Nat.mul_le_mul_left (d+1) cmp
  rw [Nat.mul_succ] at this
  omega

theorem cycle (u : s<k) (v : d+2≤k) : loss d s (k-(d+1))=loss d s k := by
  have w : Mark d s (k-(d+1)) ↔ Mark d s k := by
    rw [progress,progress]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i+1,by rw [Nat.mul_succ];omega⟩
    rintro ⟨i,h⟩
    cases i with
    | zero => rw [Nat.mul_zero] at h;omega
    | succ i => rw [Nat.mul_succ] at h;exact ⟨i,by omega⟩
  unfold loss bit
  rw [if_neg (show k-(d+1)≠0 by omega),if_neg (show k≠0 by omega)]
  simp only [w]

theorem copy (dd : 2≤d) (ss : 3≤s) (j : Nat) :
    loss d s (j+1)≤j ∧ loss d s (j-loss d s (j+1))=loss d s j := by
  have x : loss d s (j+1)=bit d s (j+1) := by unfold loss;rw [if_neg (by omega)]
  rw [x]
  by_cases f : Mark d s (j+1)
  · have l := f.1
    have e : ¬Mark d s j := fun b => by have := spread b f (by omega);omega
    have g : ¬Mark d s (j-1) := fun b => by have := spread b f (by omega);omega
    rw [show bit d s (j+1)=1 from if_pos f]
    unfold loss bit
    rw [if_neg (show j-1≠0 by omega),if_neg (show j≠0 by omega),if_neg g,if_neg e]
    omega
  rw [show bit d s (j+1)=0 from if_neg f,Nat.sub_zero]
  exact ⟨by omega,rfl⟩

def Row (a : Nat → Nat) (d s k E : Nat) : Prop :=
  k≤E ∧ ∀ j, j<k → a (E-j)+loss d s j=k

theorem advance (dd : 2≤d) (ss : 3≤s) (dk : d+2≤k) (sk : s<k)
    (base : Row a d s k E) (law : ∀ i, E<i → a i=next a i) :
    Row a d s (k+1) (E+k+1) := by
  have l := base.1
  have line (i : Nat) (u : i≤k) : a (E+1+i)+loss d s (k-i)=k+1 := by
    induction i with
    | zero =>
      have e := base.2 0 (by omega)
      rw [Nat.sub_zero,show loss d s 0=d by rfl] at e
      have g := base.2 (k-(d+1)) (by omega)
      rw [cycle sk dk] at g
      rw [law _ (by omega),next, show E+1+0-1=E by omega,
        show E+1+0-a E=E-(k-(d+1)) by omega,Nat.sub_zero]
      omega
    | succ i ih =>
      have v := ih (by omega)
      let j := k-(i+1)
      rw [show k-i=j+1 by unfold j;omega] at v
      have w := copy dd ss j
      have t := base.2 (j-loss d s (j+1)) (by unfold j;omega)
      rw [w.2] at t
      rw [law _ (by omega),next,show E+1+i.succ-1=E+1+i by omega,
        show E+1+i.succ-a (E+1+i)=E-(j-loss d s (j+1)) by unfold j at *;omega]
      unfold j at *
      omega
  refine ⟨by omega,?_⟩
  intro j u
  have v := line (k-j) (by omega)
  rw [show k-(k-j)=j by omega,show E+1+(k-j)=E+k+1-j by omega] at v
  exact v

#print axioms progress
#print axioms spread
#print axioms advance
end Pulse
