import Boundary.Core

/-!
The sequence cannot go down or skip an integer. In the lower inequality
we compare the addresses at consecutive times. The upper inequality uses
only that an old value cannot exceed the last one on a monotone prefix.
-/
namespace Boundary
variable {m : Nat} {F : Op m} {a : Nat → Nat}
set_option Elab.async false
set_option maxHeartbeats 1000000

def Slow (a : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → a i ≤ a (i+1) ∧ a (i+1) ≤ a i+1

theorem over {u v : Nat} (hu : 1 ≤ u) (hv : u ≤ v)
    (steps : ∀ i, 1 ≤ i → i < v → a i ≤ a (i+1) ∧ a (i+1) ≤ a i+1) :
    a u ≤ a v ∧ a v+u ≤ a u+v := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases same : u = v+1
    · rw [same]; omega
    have := ih (by omega) (fun i l h => steps i l (by omega))
    have := steps v (by omega) (by omega)
    omega

theorem Slow.compare (h : Slow a) {u v : Nat} (hu : 1 ≤ u) (hv : u ≤ v) :
    a u ≤ a v ∧ a v+u ≤ a u+v := over hu hv (fun i x _ => h i x)

theorem row_sorted {n : Nat} (law : Solution F a) (g : Internal F) (hn : m < n)
    (steps : ∀ i, 1 ≤ i → i+1 < n → a i ≤ a (i+1) ∧ a (i+1) ≤ a i+1) :
    Ordered (row m a n) := by
  refine ⟨fun j => (law.bounds g _ (law.legal n hn j).1).1,?_⟩
  intro i j ij
  have cmp (x y : Nat) (l : 1 ≤ x) (h : x≤y) (u : y < n) :
      a x ≤ a y := (over l h (fun v p q => steps v p (by omega))).1
  have lag := cmp (n-(j.val+1)) (n-(i.val+1)) (by omega) (by omega) (by omega)
  exact cmp _ _ (law.legal n hn i).1 (by unfold address;omega) (law.legal n hn j).2

theorem stairs (law : Solution F a) (g : Internal F) (mono : Isotone F) : Slow a := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lo
    by_cases small : n<m
    · rw [law.initial _ lo (by omega),law.initial _ (by omega) (by omega)]
      omega
    by_cases first : n=m
    · rw [first,law.initial _ (by omega) (by omega),law.second g (by omega)]
      omega
    have nx : m<n := by omega
    have ny : m<n+1 := by omega
    have cmp (x y : Nat) (l : 1≤x) (h : x≤y) (u : y≤n) :
        a x ≤ a y := (over l h (fun v p q => ih v (by omega) p)).1
    have rx := row_sorted law g nx (fun i p q => ih i (by omega) p)
    have ry := row_sorted law g ny (fun i p q => ih i (by omega) p)
    have inc (j : Fin m) : row m a n j ≤ row m a (n+1) j := by
      have u := (ih (n-(j.val+1)) (by omega) (by omega)).2
      have reach : address a n j ≤ address a (n+1) j := by
        unfold address
        rw [show n+1-(j.val+1)=n-(j.val+1)+1 by omega]
        omega
      exact cmp _ _ (law.legal n nx j).1 reach (Nat.le_of_lt_succ (law.legal _ ny j).2)
    have bound (j : Fin m) : 1 ≤ row m a (n+1) j ∧ row m a (n+1) j ≤ a n := by
      have w := law.legal _ ny j
      exact ⟨ry.1 j, cmp _ _ w.1 (by omega) (by omega)⟩
    have u := (g _ _ _ (by decide) bound).2
    have l := mono _ _ rx ry inc
    have := law.update n nx
    have := law.update (n+1) ny
    omega

#print axioms stairs
end Boundary
