import Cross.Early
/-! Reduction to a critical recursion until the subcritical strip ends.
Only ordered positive tuples require comparison during this part. -/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

def Pinched (F : Op m) (g : Nat → Nat) : Prop :=
  ∀ x l u, 1≤l → (∀ j, l≤x j ∧ x j≤u) → l+g l ≤ F x+1 ∧ F x+1 ≤ u+g u

def back {m : Nat} (hm : 1≤m) : Fin m := ⟨m-1,by omega⟩
def clipped (hm : 1≤m) (F : Op m) : Op m := fun x => min (F x) (x (back hm))

theorem internal (hm : 1≤m) (h : Rate L g) (f : Pinched F g) :
    Internal (clipped hm F) := by
  intro x l u p b
  have := (f x l u p b).1
  have := h.positive l
  have := b (back hm)
  unfold clipped
  omega

theorem ordered (hm : 1≤m) (u : Isotone F) : Isotone (clipped hm F) := by
  intro x y a b c
  have := u x y a b c
  have := c (back hm)
  unfold clipped
  omega

theorem clipped_eq (hm : 1≤m) (h : Rate L g) (f : Pinched F g)
    {x : Vec m} (ord : Ordered x) (hi : x (back hm)<64*L) :
    F x = clipped hm F x := by
  have a (j : Fin m) : 1≤x j ∧ x j ≤ x (back hm) :=
    ⟨ord.1 _,ord.2 _ _ (by unfold back;dsimp;omega)⟩
  have b := (f x _ _ (by decide) a).2
  rw [h.flat hi] at b
  unfold clipped
  omega

theorem shadow (w : Window m L A T) (h : Rate L g) (f : Pinched F g)
    (u : Isotone F) {n : Nat} (lo : 1≤n) (hi : n≤512*(L*L)) :
    seq F n = seq (clipped w.positive F) n := by
  let G := clipped w.positive F
  let a := seq G
  have g0 : Internal G := internal w.positive h f
  have law : Solution G a := canonical g0
  have reg : Regular m a := regular w.positive law g0 (ordered _ u)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n≤m
    · rw [seq_init n small,seq_init n small]
    have late : m<n := by omega
    have same : row m (seq F) n = row m a n := by
      funext j
      have ok := law.legal n late j
      have e : address (seq F) n j=address a n j := by
        unfold address
        rw [ih (n-(j.val+1)) (by omega) (by omega) (by omega)]
      unfold row
      rw [e]
      exact ih _ ok.2 ok.1 (by omega)
    rw [seq_update n late, same]
    change F (row m a n)+1=a n
    have sort := row_sorted law g0 late (fun i p _ => reg.smooth i p)
    have ok := law.legal n late (back w.positive)
    have old := (early_height w reg law g0 ok.1 (by omega)).1
    rw [law.update n late, clipped_eq w.positive h f sort (by unfold row;omega)]

theorem opening (w : Window m L A T) (h : Rate L g) (f : Pinched F g)
    (u : Isotone F) {n : Nat} (lo : 1≤n) (hi : n≤512*(L*L)) :
    Fits g L A n (seq F n) ∧ seq F n≤n ∧ seq F n≤A*L ∧
    (384*(L*L)≤n → 24*L≤seq F n) := by
  have g0 := internal w.positive h f
  have law := canonical g0
  have reg := regular w.positive law g0 (ordered _ u)
  have old := early_height w reg law g0 lo hi
  have q := w.space
  have := Nat.mul_le_mul_right L (show 40≤A by omega)
  rw [shadow w h f u lo hi]
  exact ⟨early_fits w h reg law g0 lo hi,seq_upper g0 _ lo,by omega,old.2⟩

#print axioms opening
end Cross
