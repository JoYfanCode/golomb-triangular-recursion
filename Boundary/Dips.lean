import Boundary.Growth
/-!
A symmetric internal rule: the value with multiplicity at least two wins;
on three distinct inputs take the greatest. A downward step occurs in every
block from height four onward.
-/
namespace Boundary
namespace Dips
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a : Nat → Nat}

def pick (x y z : Nat) := if x=y ∨ x=z then x else if y=z then y else max x (max y z)
def choice (v : Vec 3) := pick (v 0) (v 1) (v 2)

theorem internal : Internal choice := by
  intro v l u p b
  have := b 0
  have := b 1
  have := b 2
  unfold choice pick
  split
  · omega
  split <;> omega

theorem symmetric (x y z : Nat) : pick x y z = pick y x z ∧ pick x y z = pick x z y := by
  unfold pick
  constructor <;> (repeat' split) <;> omega

theorem decreases : pick 1 2 3 > pick 2 2 3 := by decide

theorem step (h : Solution choice a) (n : Nat) (hn : 3<n) :
    a n = pick (a (n-a (n-1))) (a (n-a (n-2))) (a (n-a (n-3)))+1 := h.update n hn

theorem xxz (x z : Nat) : pick x x z = x := by simp [pick]
theorem xyx (x y : Nat) : pick x y x = x := by simp [pick]
theorem xyy (x y : Nat) : pick x y y = y := by unfold pick;split <;> simp_all

def origin : Nat → Nat
 | 0 => 0
 | k+1 => origin k+k

def Pattern (a : Nat → Nat) (s k : Nat) :=
  ∀ r, r<k → a (s+r) = if r+2=k then k-1 else k

theorem seed (h : Solution choice a) : Pattern a (origin 4) 4 := by
  have a1 := h.initial 1 (by decide) (by decide)
  have a2 := h.initial 2 (by decide) (by decide)
  have a3 := h.initial 3 (by decide) (by decide)
  have a4 : a 4=2 := h.second internal (by decide)
  have a5 : a 5=3 := by
    rw [step h 5 (by decide)]
    change pick (a (5-a 4)) (a (5-a 3)) (a (5-a 2))+1=3
    rw [a4,a3,a2];change pick 1 (a 4) (a 4)+1=3
    rw [a4];decide
  have a6 : a 6=4 := by
    rw [step h 6 (by decide)]
    change pick (a (6-a 5)) (a (6-a 4)) (a (6-a 3))+1=4
    rw [a5,a4,a3];change pick 1 (a 4) (a 5)+1=4
    rw [a4,a5];decide
  have a7 : a 7=4 := by
    rw [step h 7 (by decide)]
    change pick (a (7-a 6)) (a (7-a 5)) (a (7-a 4))+1=4
    rw [a6,a5,a4];change pick (a 3) 2 (a 5)+1=4
    rw [a3,a5];decide
  have a8 : a 8=3 := by
    rw [step h 8 (by decide)]
    change pick (a (8-a 7)) (a (8-a 6)) (a (8-a 5))+1=3
    rw [a7,a6,xxz];change a 4+1=3
    omega
  have a9 : a 9=4 := by
    rw [step h 9 (by decide)]
    change pick (a (9-a 8)) (a (9-a 7)) (a (9-a 6))+1=4
    rw [a7,a6,xyy];change a 5+1=4
    omega
  intro r hr
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases e with e|e|e|e <;> subst r
  · exact a6
  · exact a7
  · exact a8
  · exact a9

theorem extend (h : Solution choice a) {s k : Nat} (hk : 4≤k) (b : Pattern a s k) :
    Pattern a (s+k) (k+1) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    rw [step h (s+k+r) (by omega)]
    have prev (i : Nat) (ii : s≤i) (ee : i<s+k) (e : i+2≠s+k) : a i=k := by
      have g := b (i-s) (by omega)
      rw [show s+(i-s)=i by omega,if_neg (by omega)] at g
      exact g
    have cur (i : Nat) (ii : s+k≤i) (ee : i<s+k+r) (e : i+2≠s+k+(k+1)) :
        a i=k+1 := by
      have g := ih (i-(s+k)) (by omega) (by omega)
      rw [show s+k+(i-(s+k))=i by omega,if_neg (by omega)] at g
      exact g
    by_cases start : r=0
    · rw [prev (s+k+r-1) (by omega) (by omega) (by omega),
          prev (s+k+r-3) (by omega) (by omega) (by omega),xyx,
          prev (s+k+r-k) (by omega) (by omega) (by omega),if_neg (by omega)]
    by_cases first : r=1
    · rw [cur (s+k+r-1) (by omega) (by omega) (by omega),
          prev (s+k+r-2) (by omega) (by omega) (by omega),
          prev (s+k+r-(k+1)) (by omega) (by omega) (by omega),
          prev (s+k+r-k) (by omega) (by omega) (by omega),xxz,if_neg (by omega)]
    by_cases last : r=k
    · rw [cur (s+k+r-2) (by omega) (by omega) (by omega),
          cur (s+k+r-3) (by omega) (by omega) (by omega),xyy,
          prev (s+k+r-(k+1)) (by omega) (by omega) (by omega),if_neg (by omega)]
    rw [cur (s+k+r-1) (by omega) (by omega) (by omega),
        cur (s+k+r-2) (by omega) (by omega) (by omega),xxz,
        show s+k+r-(k+1)=s+(r-1) by omega,b (r-1) (by omega)]
    split <;> split <;> omega

theorem pattern (h : Solution choice a) (k : Nat) (hk : 4≤k) : Pattern a (origin k) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases base : k+1=4
    · rw [base]; exact seed h
    exact extend h (by omega) (ih (by omega))

theorem infinitely (law : Solution choice a) (N : Nat) :
    ∃ n, N<n ∧ a (n+1)<a n := by
  let k := N+5
  have hk : 4≤k := by unfold k;omega
  have h := pattern law k hk
  have l := h (k-3) (by omega)
  have r := h (k-2) (by omega)
  rw [if_neg (by omega)] at l
  rw [if_pos (by omega)] at r
  exact ⟨origin k+(k-3),by unfold k;omega,by
    rw [show origin k+(k-3)+1 = origin k+(k-2) by omega];omega⟩

theorem example_solution :
    Solution choice (seq choice) ∧ (∀ n, 1≤n →
       n < 10*(seq choice n*seq choice n) ∧ seq choice n*seq choice n ≤ 60*n) ∧
       ∀ N, ∃ n, N<n ∧ seq choice (n+1)<seq choice n :=
  ⟨canonical internal,Barrier.growth (by decide) (canonical internal) internal,infinitely (canonical internal)⟩

#print axioms symmetric
#print axioms pattern
#print axioms example_solution
end Dips
end Boundary
