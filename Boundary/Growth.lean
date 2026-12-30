import Boundary.Envelope

/-! Explicit bounds on both sides of sqrt(n), valid even when infinitely
many downward steps occur. -/
namespace Boundary
namespace Barrier
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {m : Nat} {F : Op m} {a : Nat → Nat}

theorem upper_cut (u : Nat) : cut m u ≤ size m*((u+1)*(u+1)) := by
  induction u with
  | zero => rw [cut];unfold size;omega
  | succ u ih =>
    rw [cut]
    apply Nat.le_trans (Nat.add_le_add_right ih _)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    rw [Nat.succ_mul (u+1) (u+1+1),Nat.mul_succ (u+1) (u+1)]
    omega

theorem lower_cut (u : Nat) : size m*((u+2)*(u+2)) ≤ 6*cut m u := by
  induction u with
  | zero => rw [cut];unfold size;omega
  | succ u ih =>
    have e : (u+1+2)*(u+1+2) ≤ (u+2)*(u+2)+6*(u+2) := by
      change (u+2+1)*(u+2+1) ≤ _
      rw [Nat.succ_mul (u+2) (u+2+1),Nat.mul_succ (u+2) (u+2)]
      omega
    have x := Nat.mul_le_mul_left (size m) e
    rw [Nat.mul_add (size m),Nat.mul_left_comm (size m) 6] at x
    rw [cut,Nat.mul_add 6]
    omega

theorem locate (n : Nat) (hn : cut m 0 ≤ n) :
    ∃ u, cut m u ≤ n ∧ n < cut m (u+1) := by
  have v := initial (m:=m) n
  obtain ⟨i,_,h,z⟩ := least (fun i => n < cut m i) (n:=n) (by omega)
  cases i with
  | zero => omega
  | succ i =>
    have := z i (by omega)
    exact ⟨i,by omega,h⟩

theorem growth (hm : 1≤m) (law : Solution F a) (g : Internal F) (n : Nat) (hn : 1≤n) :
    n < (3*m+1)*(a n*a n) ∧ a n*a n ≤ 6*(3*m+1)*n := by
  have z := law.bounds g n hn
  by_cases small : n<cut m 0
  · rw [cut] at small
    have w := Nat.mul_le_mul_left (3*m+1) (Nat.mul_pos z.1 z.1)
    have v := Nat.mul_le_mul (show a n ≤ 6*(3*m+1) by omega) z.2
    omega
  obtain ⟨u,l,r⟩ := locate (m:=m) n (by omega)
  have low := (both law g u).2 n (by omega)
  have hi := (both law g (u+1)).1 n hn r
  change n < size m*(a n*a n) ∧ a n*a n ≤ 6*size m*n
  constructor
  · have x := upper_cut (m:=m) (u+1)
    have y := Nat.mul_le_mul_left (size m) (Nat.mul_le_mul low low)
    exact Nat.lt_of_lt_of_le r (Nat.le_trans x y)
  have hi' : a n ≤ size m*(u+2) := Nat.le_trans (show a n ≤ a n+m+1 by omega) hi
  have p := Nat.mul_le_mul hi' hi'
  rw [Nat.mul_mul_mul_comm] at p
  have b := lower_cut (m:=m) u
  have c := Nat.mul_le_mul_left (size m) (Nat.le_trans b (Nat.mul_le_mul_left 6 l))
  rw [Nat.mul_left_comm (size m) 6, ← Nat.mul_assoc 6] at c
  rw [← Nat.mul_assoc (size m) (size m)] at c
  omega

#print axioms growth
end Barrier
end Boundary
