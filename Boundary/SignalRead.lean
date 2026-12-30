import Boundary.SignalStart

/-!
For a marked cell the two phases can be computed without knowing the
precise height of the delay. The destination lies in the inductive
region and is at least half the current relative index up to a constant.
-/
namespace Boundary
namespace Signal
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {a : Nat → Nat} {n r : Nat}

theorem rough (law : Solution rule a) (l : 1≤n) :
    (178≤n → a n+177≤n) ∧ 2*a n≤n+2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : n≤178
    · rw [law.initial n l sm];omega
    have one : a n+177≤n := by
      have f (i : Fin 178) : 1≤row 178 a n i ∧ row 178 a n i ≤ n-178 := by
        have z := law.legal n (by omega) i
        refine ⟨(law.bounds internal _ z.1).1,?_⟩
        unfold row
        by_cases short : address a n i≤178
        · rw [law.initial _ z.1 short];omega
        have := (ih _ z.2 z.1).1 (by omega)
        omega
      have := (internal _ _ _ (by decide) f).2
      have := law.update n (by omega)
      omega
    refine ⟨fun _ => one,?_⟩
    by_cases first : n≤356
    · omega
    have two (i : Fin 178) : 1≤row 178 a n i ∧ row 178 a n i ≤ n/2 := by
      have z := law.legal n (by omega) i
      have t := (ih _ z.2 z.1).2
      have y := law.update (n-(i.val+1)) (by omega)
      have p (j : Fin 178) :
          1≤row 178 a (n-(i.val+1)) j ∧ row 178 a (n-(i.val+1)) j≤n := by
        have b := law.legal (n-(i.val+1)) (by omega) j
        have w := law.bounds internal _ b.1
        unfold row
        omega
      have := (internal _ _ _ (by decide) p).1
      refine ⟨(law.bounds internal _ z.1).1,?_⟩
      unfold row
      unfold address at t ⊢
      omega
    have := (internal _ _ _ (by decide) two).2
    have := law.update n (by omega)
    omega

def past (r : Nat) (i : Cell) := r-(82+i.val)
def delay (a : Nat → Nat) (r : Nat) (i : Cell) := a (178+past r i)
def dest (a : Nat → Nat) (r : Nat) (i : Cell) := r-delay a r i
def Row (a : Nat → Nat) (r : Nat) := row 178 a (178+r)

structure Sample (a : Nat → Nat) (r : Nat) (i : Cell) : Prop where
  src : Track (past r i) (delay a r i)
  post : Track (dest a r i) (col (Row a r) i)
  eq : dest a r i + delay a r i = r
  depth : r ≤ 2*dest a r i+180

theorem sample (law : Solution rule a) (late : 178<r)
    (ih : ∀ s, 81≤s → s<r → Track s (a (178+s))) (i : Cell) :
    Sample a r i := by
  have v := rough law (n:=178+past r i) (by omega)
  have f := (law.bounds internal (178+past r i) (by omega)).1
  have y : 81≤dest a r i ∧ dest a r i<r ∧ dest a r i+delay a r i=r ∧
      r ≤ 2*dest a r i+180 := by
    unfold dest delay
    unfold past at *
    omega
  have read : col (Row a r) i=a (178+dest a r i) := by
    unfold col Row row address slot
    dsimp
    rw [show 178+r-(81+i.val+1)=178+past r i by unfold past;omega]
    unfold dest delay
    congr 1
    unfold delay at y
    omega
  refine ⟨ih _ (by unfold past;omega) (by unfold past;omega),?_,y.2.2.1,y.2.2.2⟩
  rw [read]
  exact ih _ y.1 y.2.1

variable {i : Cell}

theorem Sample.phases (u : Sample a r i) (l : 178<r) (z : 4≤lagPhase (r%16) i) :
    past r i%16 = lagPhase (r%16) i ∧ dest a r i%16 = hitPhase (r%16) i := by
  have eq : past r i%16 = lagPhase (r%16) i := by
    unfold past lagPhase
    omega
  have e := u.src.1 (by omega)
  rw [eq] at e
  have y := u.eq
  have k : tag (lagPhase (r%16) i)<16 :=
    alphabet ⟨lagPhase (r%16) i,by unfold lagPhase;omega⟩ z
  exact ⟨eq,by unfold hitPhase;omega⟩

theorem Sample.color (u : Sample a r i) (l : 178<r) {p : Nat}
    (h : mark (r%16) i=p) (z : p<2) : dest a r i%2=p := by
  have x : 4≤lagPhase (r%16) i := by
    unfold mark at h;split at h <;> omega
  have := (u.phases l x).2
  rw [mark,if_pos x] at h
  omega

theorem decode_late (l : 178<r) (w : ∀ i, Sample a r i) :
    decode (Row a r)=r%16 := by
  apply correct
  refine ⟨by omega,?_⟩
  intro i j h e
  have g := ((w i).post.2.1 ((w i).color l h (by decide))).1
  have b := (w j).post.2.2.1 ((w j).color l e (by decide))
  have := separation g b (w i).depth (by have := (w j).eq;omega)
  omega

#print axioms rough
#print axioms sample
#print axioms decode_late
end Signal
end Boundary
