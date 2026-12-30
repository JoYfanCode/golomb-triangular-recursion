import Boundary.SignalSeed

/-! The finite check uses exactly the same operator as the infinite
argument. The first 178 computed terms include the transition. -/
namespace Boundary
namespace Signal
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {r n : Nat} {a : Nat → Nat}

theorem flat (i : Fin 178) (b : r≤i.val+1) :
    entry r i=seed (178+r-1) := by
  unfold entry row address
  rw [starting (178+r-(i.val+1)) (by omega)]

theorem suffix (l : 1≤r) (u : r≤178) : Suffix (entry r) r := by
  have v := flat (r:=r) endCell (by unfold endCell;dsimp;omega)
  refine ⟨l,u,fun i h => (flat (r:=r) i h).trans v.symm,?_⟩
  intro b
  let j : Fin 178 := ⟨r-2,by omega⟩
  have cj : j.val+2=r := by unfold j;dsimp;omega
  refine ⟨j,cj,?_⟩
  rw [v]
  have z : entry r j=seed (178+r-2) := by
    unfold entry row address
    rw [show 178+r-(j.val+1)=179 by omega,show seed 179=2 by decide +kernel]
  rw [z]
  have e := different ⟨r-2,by omega⟩
  change seed (178+(r-2)+1) ≠ seed (178+(r-2)) at e
  rw [show 178+r-1=178+(r-2)+1 by omega,show 178+r-2=178+(r-2) by omega]
  exact Ne.symm e

theorem decoded (l : 1≤r) (u : r≤178) : decode (entry r)=phase r := by
  apply opening (suffix l u)
  intro p h
  by_cases sm : r<81
  · obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := colors ⟨p,h.1⟩
    have q := h.2 i j a b
    have v (x : Cell) : col (entry r) x = seed (178+r-1) :=
      flat (r:=r) (slot x) (by unfold slot;dsimp;omega)
    rw [v,v] at q
    omega
  refine ⟨by omega,?_⟩
  let i : Fin 98 := ⟨r-81,by omega⟩
  have f : 81+i.val=r := by unfold i;dsimp;omega
  have z := conflicts i ⟨p,h.1⟩
  dsimp only at z
  rw [f] at z
  by_cases b : p=r%16
  · exact b
  have y := z b
  exact False.elim (Nat.not_lt_of_ge y.2.2 (h.2 _ _ y.1 y.2.1))

theorem agree (law : Solution rule a) (l : 1≤n) (u : n≤356) : a n=seed n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : n≤178
    · rw [law.initial n l sm,starting n sm]
    have eq : row 178 a n = row 178 seed n := by
      funext i
      have z := law.legal n (by omega) i
      unfold row address
      rw [← ih (n-(i.val+1)) (by omega) (by omega) (by omega)]
      exact ih _ z.2 z.1 (by omega)
    rw [run law (by omega),eq]
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 178≤n by omega)
    have t : 1≤r := by omega
    have q : r≤178 := by omega
    rw [e]
    change out (decode (entry r)) (entry r)=_
    rw [decoded t q]
    have w := equations ⟨r-1,by omega⟩
    dsimp only at w
    rw [Nat.sub_add_cancel t] at w
    exact w.symm

theorem ready (law : Solution rule a) (l : 81≤r) (u : r≤178) :
    Track r (a (178+r)) := by
  rw [agree law (by omega) (by omega)]
  have t := initial_track ⟨r-81,by omega⟩
  dsimp only at t
  rw [show 81+(r-81)=r by omega] at t
  exact t

#print axioms decoded
#print axioms agree
#print axioms ready
end Signal
end Boundary
