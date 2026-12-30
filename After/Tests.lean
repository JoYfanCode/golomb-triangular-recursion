import After.Advance
/-! The second strip is controlled by just two integer tests.
A test f(i)<j means δi<j when f(i)=floor(δi). -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {f : Nat → Nat} {t : Nat}

def size (m : Nat) := (m+1)/2
def width (q k : Nat) := q+2*k
def test (f : Nat → Nat) (m p t : Nat) := f (p*m-t)<m+size m
instance (f : Nat → Nat) (m p t : Nat) : Decidable (test f m p t) := by
  unfold test;infer_instance

structure Range (m q : Nat) (f : Nat → Nat) : Prop where
  many : 2≤m
  gap : 2*m≤q
  mono : ∀ i j, i≤j → f i≤f j
  base : f ((q-1)*m)<m
  reached : m≤f (q*m)
  positive : 1≤f (q*m-1)
  critical : ∀ i, 1≤i → i<m → f ((i+1)*m-i)<i
  soon : ∀ i, i<size m →
    f (width q i*m-(m+i))<m+i ∧ f (width q i*m-(i+1))<m+(i+1)

def extendAt (f : Nat → Nat) (m q k : Nat) :=
  test f m (width q k) (m+size m)
def rising (f : Nat → Nat) (m q k : Nat) :=
  test f m (width q k) (size m)
instance (f : Nat → Nat) (m q k : Nat) : Decidable (extendAt f m q k) := by
  unfold extendAt;infer_instance
instance (f : Nat → Nat) (m q k : Nat) : Decidable (rising f m q k) := by
  unfold rising;infer_instance

def extent (f : Nat → Nat) (m q : Nat) : Nat → Nat
 | 0 => 0
 | 1 => 0
 | i+2 => extent f m q (i+1) + if extendAt f m q (i+1) then 1 else 0

def extra (f : Nat → Nat) (m q : Nat) : Nat → Nat
 | 0 => 0
 | 1 => 1
 | i+2 => if extendAt f m q (i+1) then (if rising f m q (i+1) then 1 else 0) else 1

theorem early (g : Range m q f) (small : k<size m) : extendAt f m q k := by
  have v := g.mono (width q k*m-(m+size m)) (width q k*m-(m+k)) (by omega)
  unfold extendAt test
  have := (g.soon _ small).1
  omega

theorem advancing (g : Range m q f) (h : extendAt f m q (k+1)) : rising f m q k := by
  have u := Nat.add_mul (width q k) 2 m
  have v : width q (k+1)=width q k+2 := by unfold width;omega
  unfold extendAt test at h
  rw [v,u] at h
  exact Nat.lt_of_le_of_lt (g.mono _ _ (by omega)) h

theorem lift_test (g : Range m q f) (l : rising f m q k) : extendAt f m q k := by
  exact Nat.lt_of_le_of_lt (g.mono _ _ (by omega)) l

theorem prior_good (g : Range m q f) (nz : 1≤k) (e : extendAt f m q k) :
    extra f m q k=1 := by
  cases k with
  | zero => omega
  | succ k =>
    have h := advancing g e
    cases k with
    | zero => rfl
    | succ k => rw [extra,if_pos (lift_test g h),if_pos h]

theorem limits (g : Range m q f) (k : Nat) :
    extent f m q (k+1)≤k ∧ min k (size m-1)≤extent f m q (k+1) ∧ extra f m q (k+1)≤1 := by
  induction k with
  | zero => simp [extent,extra]
  | succ k ih =>
    rw [extent,extra]
    by_cases sm : k+1<size m
    · rw [if_pos (early g sm),if_pos (early g sm)]
      split <;> omega
    (repeat' split) <;> omega

theorem expect (hm : 1≤m) (y : Nat) (small : y≤2) (pp : 1≤p)
    (lo : t+m≤f (p*m-t)+y*m) (hi : f (p*m-t)+y*m<t+2*m) :
    Expect (arith m f) p t y := by
  intro x sum
  have nz : 0<m := hm
  have e : total x=p*m-t := by omega
  have a : (p+1-y)*m+y*m=p*m+m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega),Nat.succ_mul]
  have z : (total x+f (total x))/m=p+1-y := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul nz,Nat.succ_mul]
      rw [← e] at hi
      omega
    rw [Nat.le_div_iff_mul_le nz]
    rw [← e] at lo
    omega
  unfold arith;omega

#print axioms early
#print axioms prior_good
#print axioms limits
#print axioms expect
end After
