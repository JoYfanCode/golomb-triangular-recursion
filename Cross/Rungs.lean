import Cross.Crossover

/-! Discrete envelopes on a shared chain of heights. No asymptotics. -/
namespace Cross.Rungs
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T Z S R n : Nat} {g : Nat → Nat} {F : Op m}
variable {z U : Nat → Nat}

def levels (g : Nat → Nat) (Z : Nat) : Nat → Nat
 | 0 => Z
 | i+1 => levels g Z i + g (levels g Z i)

def clocks (z : Nat → Nat) (S : Nat) : Nat → Nat
 | 0 => S
 | i+1 => clocks z S i + z i

structure Chain (g : Nat → Nat) (z U : Nat → Nat) (Z S : Nat) : Prop where
  height : z 0 = Z
  nextHeight : ∀ i, z (i+1) = z i + g (z i)
  anchor : z 1 = Z+1
  origin : U 0 = S
  tick : ∀ i, U (i+1) = U i+z i
  start : 1 ≤ Z
  growth : ∀ i, z i < z (i+1)

def Close (z : Nat → Nat) (Z m R : Nat) : Prop :=
  ∀ i, i<R → z (i+1)+m ≤ z i+Z+1

def Trap (z U : Nat → Nat) (Z n a : Nat) : Prop :=
  (∃ i, z i ≤ a ∧ n+Z+2 ≤ U (i+2)) ∧ (∃ i, a ≤ z i ∧ U i ≤ n)

namespace Chain
variable (h : Chain g z U Z S)
include h

theorem rising {i j : Nat} (lt : i ≤ j) : z i ≤ z j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (h.growth j))

theorem above (i : Nat) : Z ≤ z i := by
  rw [← h.height]; exact h.rising (Nat.zero_le _)

theorem later {i j : Nat} (lt : i ≤ j) : U i ≤ U j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b];exact Nat.le_refl _
    rw [h.tick];exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem first : U 1 = S+Z := by rw [h.tick,h.origin,h.height]

theorem address_bound (hm : 1≤m) (c : Close z Z m R) {k : Nat}
    (p : 1≤k) (e : k≤R) : S+z k ≤ U k+1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases b : k=0
    · rw [b,h.first,h.anchor];omega
    have := ih (by omega) (by omega)
    have := c k (by omega)
    have := h.above k
    rw [h.tick];omega

/-- The upper rank of the delay gives a legal address. -/
theorem inside (hm : 1≤m) (c : Close z Z m R) {j a : Nat}
    (late : U 1 < n) (stop : n ≤ U R) (pos : 1≤j)
    (t : Trap z U Z (n-j) a) : S ≤ n-a ∧ n-a < n := by
  obtain ⟨⟨r,l,_⟩,k,u,v⟩ := t
  have := h.start
  have := h.above r
  have := h.first
  have lt : k<R := by
    by_cases b : R ≤ k
    · have := h.later b;omega
    omega
  by_cases b : k=0
  · rw [b,h.height] at u;omega
  have := h.address_bound hm c (show 1≤k by omega) (by omega)
  omega

/-- Upper propagation uses a lower witness for the lag. -/
theorem upper (s0 : 1≤S) (c : Close z Z m R) {j a y : Nat}
    (late : U 1 < n) (stop : n ≤ U R) (pos : 1≤j) (jm : j≤m)
    (t : Trap z U Z (n-j) a) (read : Trap z U Z (n-a) y) :
    ∃ r, y ≤ z r ∧ U (r+1) ≤ n := by
  have safe : a≤n := by
    have := (h.inside (by omega) c late stop pos t).1
    omega
  obtain ⟨⟨k,v,w⟩,_⟩ := t
  obtain ⟨_,r,l,u⟩ := read
  have : 1≤a := Nat.le_trans h.start (Nat.le_trans (h.above k) v)
  have lt : r<R := by
    by_cases b : R≤r
    · have := h.later b;omega
    omega
  have ord : r≤k := by
    by_cases b : k<r
    · have := h.later (show k+1≤r by omega)
      have := c k (by omega)
      rw [h.tick (k+1)] at w
      omega
    omega
  have := h.rising ord
  refine ⟨r,l,?_⟩
  rw [h.tick];omega

/-- Lower propagation uses an upper witness for the lag. -/
theorem lower (c : Close z Z m R) {j a y : Nat}
    (late : U 1 < n) (stop : n ≤ U R) (pos : 1≤j)
    (t : Trap z U Z (n-j) a) (read : Trap z U Z (n-a) y) :
    ∃ r, z r ≤ y ∧ n+Z+2 ≤ U (r+1+2) := by
  obtain ⟨_,k,v,w⟩ := t
  obtain ⟨⟨r,l,u⟩,_⟩ := read
  have lt : k<R := by
    by_cases b : R≤k
    · have := h.later b;omega
    omega
  have ord : k≤r+2 := by
    by_cases b : r+2<k
    · cases k with
      | zero => omega
      | succ k =>
        have := h.later (show r+2≤k by omega)
        have := c k (by omega)
        rw [h.tick k] at w
        omega
    omega
  have := h.rising ord
  refine ⟨r,l,?_⟩
  rw [h.tick (r+2)]
  omega
end Chain

#print axioms Chain.inside
#print axioms Chain.upper
#print axioms Chain.lower
end Cross.Rungs
