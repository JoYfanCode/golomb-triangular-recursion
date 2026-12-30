import Init

/-!
A transition certificate for one triangular row. The old row has width k.
Positions are numbered from zero on the left. old and fresh are deviations
from k and k+1, respectively. left is the exceptional offset immediately
before the old row, measured from k. All coordinates in this file are signed.
-/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 3000000
abbrev Word := Int → Int

def delay (k : Int) (old fresh : Word) (i j : Int) : Int :=
  if i < j then old (k+i-j) else 1 + fresh (i-j)

def read (k left : Int) (old fresh : Word) (s : Int) : Int :=
  if s < 0 then left else if s < k then old s else 1 + fresh 0

def sample (k left : Int) (old fresh : Word) (i j : Int) : Int :=
  read k left old fresh (i - delay k old fresh i j)

/-- The floor of any strictly internal mean of these integer entries
    is the smaller level, whether or not the larger level occurs. -/
def emits (m k left : Int) (old fresh : Word) (i : Int) : Prop :=
  (∀ j, 1 ≤ j → j ≤ m → fresh i ≤ sample k left old fresh i j ∧
                        sample k left old fresh i j ≤ fresh i + 1) ∧
  ∃ j, 1 ≤ j ∧ j ≤ m ∧ sample k left old fresh i j = fresh i

def Step (m k left : Int) (old fresh : Word) : Prop :=
  ∀ i, 0 ≤ i → i ≤ k → emits m k left old fresh i

def flat : Word := fun _ => 0
def down (x : Int) : Word := fun i => if i=x then -1 else 0
def low (x L : Int) : Word := fun i => if x≤i ∧ i<x+L then -1 else 0
def up (x : Int) : Word := fun i => if i=x then 1 else 0
def right (x L : Int) : Word := fun i =>
  if i=x then 1 else if i<L then -1 else 0
def head (b : Int) : Word := fun i =>
  if i=0 then 1 else if i=1 ∨ (3≤i ∧ i<3+b) then -1 else 0

theorem clip {m k i j : Int} {old fresh : Word} (mk : m+1≤k) (ik : i≤k) (ii : 0≤i)
    (jj : 1≤j) (jm : j≤m)
    (h : ∀ s, 0≤s → s<k → -1≤old s ∧ old s≤1)
    (g : ∀ s, 0≤s → s<i → -1≤fresh s ∧ fresh s≤1) :
    -1≤i-delay k old fresh i j ∧ i-delay k old fresh i j ≤ k ∧
    i-delay k old fresh i j < k+i := by
  rw [delay]
  split
  · have := h (k+i-j) (by omega) (by omega)
    omega
  · have := g (i-j) (by omega) (by omega)
    omega

#print axioms clip
end UnitCase
