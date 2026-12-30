import Boundary.Capture

/-! A dichotomy for arbitrary internal rules. Either a single finite
block certifies a triangular tail, or every sufficiently late window of
order sqrt(N) contains a strict decrease. -/
namespace Boundary
namespace Anchor
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m : Nat} {F : Op m} {a : Nat → Nat} {N r : Nat}

def bound (m r : Nat) := (6*(3*m+1))*(r+4)

theorem big (m r : Nat) : m≤bound m r := by
  have t := Nat.mul_le_mul_left (6*(3*m+1)) (show 1≤r+4 by omega)
  rw [Nat.mul_one] at t
  unfold bound;omega

theorem square {B : Nat} (b : 1≤B) (up : N≤r*r) :
    B*(N+4*(B*(r+4))) ≤ B*(r+4)*(B*(r+4)) := by
  have h := Nat.mul_le_mul b (show r≤r+4 by omega)
  rw [Nat.one_mul] at h
  have t := Nat.mul_le_mul_left r h
  rw [Nat.mul_assoc B (r+4) (B*(r+4)),Nat.add_mul]
  exact Nat.mul_le_mul_left _ (by omega)

theorem uniform (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (lo : (3*m+1)*(m*m)≤N) (up : N≤r*r) {i : Nat}
    (l : N≤i) (u : i≤N+4*bound m r) : m<a i ∧ a i ≤ bound m r := by
  have p := Nat.mul_pos (show 0<3*m+1 by omega) (Nat.mul_pos hm hm)
  have f := Barrier.growth hm law g i (by omega)
  constructor
  · by_cases small : a i ≤ m
    · have := Nat.mul_le_mul_left (3*m+1) (Nat.mul_le_mul small small)
      omega
    omega
  have b := square (B:=6*(3*m+1)) (by omega) up
  change _*(N+4*bound m r)≤bound m r*bound m r at b
  have x := Nat.mul_le_mul_left (6*(3*m+1)) u
  by_cases v : bound m r < a i
  · have := Nat.mul_le_mul (show bound m r+1≤a i by omega) (show bound m r+1≤a i by omega)
    rw [Nat.succ_mul,Nat.mul_succ] at this
    omega
  omega

theorem frequent (hm : 1≤m) (law : Solution F a) (g : Internal F) (h : ¬ Locked m a)
    (lo : (3*m+1)*(m*m)≤N) (up : N≤r*r) :
    ∃ i, N≤i ∧ i<N+4*bound m r ∧ a (i+1)<a i := by
  apply Classical.byContradiction
  intro z
  have p := Nat.mul_pos (show 0<3*m+1 by omega) (Nat.mul_pos hm hm)
  apply h
  apply captured hm law g (N:=N) (by omega) (big m r) (fun _ x y => uniform hm law g lo up x y)
  exact fun i l u => Nat.le_of_not_gt (fun b => z ⟨i,l,u,b⟩)

theorem eventual (hm : 1≤m) (law : Solution F a) (g : Internal F) :
    (∃ s k, 1≤s ∧ m≤k ∧ Tail a s k) ↔
      ∃ B, ∀ i, B≤i → a i ≤ a (i+1) := by
  rw [← iff_tail hm law g]
  constructor
  · rintro ⟨s,k,l,u,b⟩
    exact ⟨s,clean hm law g l u b⟩
  rintro ⟨B,h⟩
  apply Classical.byContradiction
  intro z
  let W := (3*m+1)*(m*m)+B+1
  have y := Nat.mul_le_mul_left W (show 1≤W by unfold W;omega)
  rw [Nat.mul_one] at y
  obtain ⟨i,b,_,v⟩ := frequent hm law g z (N:=W) (by unfold W;omega) y
  exact Nat.not_lt_of_ge (h i (by unfold W at b;omega)) v

#print axioms frequent
#print axioms eventual
end Anchor
end Boundary
