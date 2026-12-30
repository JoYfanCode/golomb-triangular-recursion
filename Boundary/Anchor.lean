import Boundary.Growth

/-!
Recognition of a triangular tail without any order hypothesis on the
operator. One complete constant block determines all subsequent values.
-/
namespace Boundary
namespace Anchor
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m : Nat} {F : Op m} {a : Nat → Nat} {s k : Nat}

def Block (a : Nat → Nat) (s k : Nat) :=
  ∀ n, s≤n → n<s+k → a n=k

def Tail (a : Nat → Nat) (s k : Nat) :=
  ∀ h, k≤h → ∃ t, 2*t+k*(k-1)=2*s+h*(h-1) ∧ Block a t h

def Locked (m : Nat) (a : Nat → Nat) :=
  ∃ s k, 1≤s ∧ m≤k ∧ Block a s k

theorem next (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (pos : 1≤s) (big : m≤k) (base : Block a s k) :
    Block a (s+k) (k+1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lo hi
    have inputs (j : Fin m) : k≤row m a n j ∧ row m a n j≤k := by
      have reach : s ≤ address a n j ∧ address a n j < s+k := by
        unfold address
        by_cases b : n-(j.val+1)<s+k
        · rw [base _ (by omega) b]
          omega
        rw [ih _ (by omega) (by omega) (by omega)]
        omega
      rw [row,base _ reach.1 reach.2]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    have := g _ _ _ (by omega) inputs
    rw [law.update n (by omega)]
    omega

theorem lock (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (pos : 1≤s) (big : m≤k) (base : Block a s k) : Tail a s k := by
  intro h lo
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases b : h+1=k
    · rw [b]
      exact ⟨s,rfl,base⟩
    obtain ⟨t,w,z⟩ := ih (by omega)
    have tpos : 1≤t := by
      have := Nat.mul_le_mul (show k≤h by omega) (show k-1≤h-1 by omega)
      omega
    refine ⟨t+h,?_,next hm law g tpos (by omega) z⟩
    have e : h*h=h*(h-1)+h := by
      conv => lhs;arg 2; rw [← Nat.sub_add_cancel (show 1≤h by omega)]
      rw [Nat.mul_succ]
    rw [Nat.add_sub_cancel,Nat.succ_mul h h]
    omega

theorem clean (hm : 1≤m) (law : Solution F a) (g : Internal F)
    (pos : 1≤s) (big : m≤k) (base : Block a s k)
    (n : Nat) (lo : s≤n) : a n ≤ a (n+1) := by
  have b : ∀ d p q, 1≤p → m≤q → Block a p q →
      p≤n → n≤p+d → a n ≤ a (n+1) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro p q pl ql w l u
      have r := next hm law g pl ql w
      by_cases end1 : n+1<p+q
      · rw [w n l (by omega),w _ (by omega) end1];omega
      by_cases end2 : n<p+q
      · rw [w n l end2,r _ (by omega) (by omega)]
        omega
      exact ih (d-q) (by omega) (p+q) (q+1) (by omega) (by omega) r (by omega) (by omega)
  exact b n s k pos big base lo (by omega)

theorem iff_tail (hm : 1≤m) (law : Solution F a) (g : Internal F) :
    Locked m a ↔ ∃ s k, 1≤s ∧ m≤k ∧ Tail a s k := by
  constructor
  · rintro ⟨s,k,l,u,b⟩
    exact ⟨s,k,l,u,lock hm law g l u b⟩
  rintro ⟨s,k,l,u,b⟩
  obtain ⟨t,h,v⟩ := b k (Nat.le_refl _)
  exact ⟨t,k,by omega,u,v⟩

#print axioms lock
#print axioms clean
#print axioms iff_tail
end Anchor
end Boundary
