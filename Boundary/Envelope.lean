import Boundary.Blocks

/-!
Comparison without monotonicity. There are two moving bounds. A bound on
an entire prefix controls how far the recurrence can look back. A lower
bound on all future values controls the minimum distance it must look back.
No comparison of the operator on distinct tuples is used.
-/
namespace Boundary
namespace Barrier
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {m : Nat} {F : Op m} {a : Nat → Nat}

def size (m : Nat) := 3*m+1

def cut (m : Nat) : Nat → Nat
 | 0 => 2*m+1
 | u+1 => cut m u+size m*(u+2)

theorem initial (u : Nat) : 2*m+1+u ≤ cut m u := by
  induction u with
  | zero => rw [cut];omega
  | succ u ih =>
    have : 1 ≤ size m*(u+2) := Nat.mul_pos (by unfold size;omega) (by omega)
    rw [cut];omega

def Cap (m : Nat) (a : Nat → Nat) (time high : Nat) :=
  ∀ i, 1 ≤ i → i<time → a i+m+1≤high

def Base (m : Nat) (a : Nat → Nat) (time low : Nat) :=
  ∀ i, time≤i+m → low ≤ a i

theorem upper (law : Solution F a) (g : Internal F) {n H : Nat} (hn : m<n)
    (b : ∀ j : Fin m, row m a n j+m+1 ≤ H) : a n+m+1≤H+1 := by
  have v (j : Fin m) : 1 ≤ row m a n j ∧ row m a n j ≤ H-(m+1) := by
    have := b j
    exact ⟨(law.bounds g _ (law.legal n hn j).1).1,by omega⟩
  have := (g _ _ _ (by decide) v).2
  have := law.update n hn
  have pp := g (row m a n) 1 (H-(m+1)) (by decide) v
  omega

theorem lower (law : Solution F a) (g : Internal F) {n L : Nat} (hn : m<n)
    (hl : 1≤L) (b : ∀ j : Fin m, L ≤ row m a n j) : L+1 ≤ a n := by
  have v (j : Fin m) : L ≤ row m a n j ∧ row m a n j ≤ n := by
    have x := law.legal n hn j
    exact ⟨b j,Nat.le_trans (law.bounds g _ x.1).2 (Nat.le_of_lt x.2)⟩
  have := (g _ _ _ hl v).1
  have := law.update n hn
  omega

theorem extrapolate (law : Solution F a) (g : Internal F) {time H : Nat}
    (b : Cap m a time H) (late : m<time) (n i : Nat) (ilo : 1≤i) (ihi : i<n) :
    a i+m+1≤H+(n-time) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases small : i<time
    · have := b i ilo small;omega
    by_cases lt : i<n
    · have := ih i ilo lt;omega
    have e : i=n := by omega
    subst i
    have x : m<n := by omega
    have v (j : Fin m) : row m a n j+m+1 ≤ H+(n-time) := by
      have ok := law.legal n x j
      exact ih _ ok.1 ok.2
    have := upper law g x v
    omega

theorem advance (law : Solution F a) (g : Internal F) {time high low : Nat}
    (late : m<time) (b : Cap m a time high) (l : Base m a time low) (d : Nat) :
    Cap m a (time+d*low) (high+d) := by
  induction d with
  | zero => simpa [Nat.zero_mul] using b
  | succ d ih =>
    intro i p q
    rw [Nat.succ_mul] at q
    by_cases small : i<time
    · have := b _ p small;omega
    have big : m<i := by omega
    have v (j : Fin m) : row m a i j+m+1 ≤ high+d := by
      have y := l (i-(j.val+1)) (by omega)
      exact ih _ (law.legal i big j).1 (by unfold address;omega)
    have := upper law g big v
    omega

theorem both (law : Solution F a) (g : Internal F) (u : Nat) :
    Cap m a (cut m u) (size m*(u+1)) ∧ Base m a (cut m u) (u+2) := by
  induction u with
  | zero =>
    constructor
    · intro i p q
      rw [cut] at q
      have := (law.bounds g i p).2
      unfold size
      omega
    · intro i ti
      rw [cut] at ti
      have h : m<i := by omega
      exact lower law g (L:=1) h (by omega)
        (fun j => (law.bounds g _ (law.legal i h j).1).1)
  | succ u ih =>
    have d := initial (m:=m) u
    have late : m<cut m u := by omega
    have b : Cap m a (cut m (u+1)) (size m*(u+2)) := by
      rw [cut, Nat.mul_succ (size m) (u+1)]
      exact advance law g late ih.1 ih.2 (size m)
    have t : cut m (u+1)=cut m u+size m*(u+2) := rfl
    refine ⟨b,?_⟩
    intro n q
    have hn : m<n := by omega
    have v (j : Fin m) : u+2 ≤ row m a n j := by
      have := extrapolate law g b (by omega) n (n-(j.val+1)) (by omega) (by omega)
      apply ih.2
      unfold address
      omega
    exact lower law g hn (by omega) v
#print axioms both

end Barrier
end Boundary
