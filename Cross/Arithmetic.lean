import Cross.Crossover

/-!
For delta ≥ 0 let f(k) = floor(delta*k). The arithmetic operator is
floor((sum + f(sum))/m). Using f keeps the finite proof independent
of a representation of real numbers. We also give the direct rational
specialization, including integer rounding at ties.
-/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

variable {f : Nat → Nat}

def total : {m : Nat} → Vec m → Nat
 | 0, _ => 0
 | k+1, x => total (m:=k) (fun i => x i.succ) + x 0

theorem total_const (m c : Nat) : total (m:=m) (fun _ => c) = c*m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [total,ih,Nat.mul_succ]

theorem total_le {x y : Vec m} (e : ∀ i, x i≤y i) : total x≤total y := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun i => e i.succ)) (e 0)

structure FloorLaw (L : Nat) (f : Nat → Nat) : Prop where
  size : 1≤L
  mono : ∀ i j, i≤j → f i≤f j
  small : ∀ i, 64*L*f i ≤ i
  diagonal : ∀ i d, 1≤d → f (i*d)/d = f i

def arith (m : Nat) (f : Nat → Nat) : Op m :=
  fun x => (total x+f (total x))/m

def step (f : Nat → Nat) (i : Nat) := f i+1

theorem FloorLaw.rate (h : FloorLaw L f) : Rate L (step f) := by
  refine ⟨h.size,fun i => Nat.succ_pos _,fun i j e => Nat.succ_le_succ (h.mono i j e),?_⟩
  intro i
  unfold step;rw [Nat.add_sub_cancel]
  exact h.small i

theorem FloorLaw.compare (h : FloorLaw L f) {x y : Vec m} (e : ∀ i, x i≤y i) :
    arith m f x≤arith m f y :=
  divmono (Nat.add_le_add (total_le e) (h.mono _ _ (total_le e)))

theorem FloorLaw.constant (h : FloorLaw L f) (p : 1≤m) (i : Nat) :
    arith m f (fun _ => i) + 1 = i+step f i := by
  unfold arith step
  rw [total_const, Nat.add_comm (i*m), Nat.add_mul_div_right _ _ p,h.diagonal _ _ p]
  omega

theorem FloorLaw.pinched (h : FloorLaw L f) (p : 1≤m) :
    Pinched (arith m f) (step f) := by
  intro x l u _ e
  rw [← h.constant p l, ← h.constant p u]
  exact ⟨Nat.add_le_add_right (h.compare (fun j => (e j).1)) 1,
    Nat.add_le_add_right (h.compare (fun j => (e j).2)) 1⟩

theorem arithmetic (w : Window m L A T) (h : FloorLaw L f) :
    let a := seq (arith m f)
    LegalTo (arith m f) a (T*(L*L)) ∧ ∀ n, 1≤n → n≤T*(L*L) →
     a n≤A*L ∧ P (step f) (a n) ≤ n+256*(A*2^T)*L ∧
     n ≤ P (step f) (a n)+256*(A*2^T)*L :=
  crossover w h.rate (h.pinched w.positive) (fun _ _ _ _ e => h.compare e)

def rat (p q : Nat) (y : Nat) := p*y/q
theorem rational {p q : Nat} (size : 1≤L) (den : 1≤q) (small : 64*L*p≤q) :
    FloorLaw L (rat p q) := by
  unfold rat
  refine ⟨size,fun i j e => divmono (Nat.mul_le_mul_left p e),?_,?_⟩
  · intro i
    have := Nat.mul_le_mul_left (64*L) (Nat.div_mul_le_self (p*i) q)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc (64*L) p i] at this
    have := Nat.mul_le_mul_right i small
    rw [Nat.mul_comm q i] at this
    exact Nat.le_of_mul_le_mul_right (by omega : 64*L*(p*i/q)*q ≤ i*q) den
  intro i d pos
  rw [Nat.div_div_eq_div_mul,← Nat.mul_assoc p,Nat.mul_div_mul_right _ _ pos]

theorem rat_exact (p q : Nat) (den : 1≤q) (x : Vec m) :
    arith m (rat p q) x = (q+p)*total x/(q*m) := by
  unfold arith rat
  rw [Nat.add_mul,← Nat.div_div_eq_div_mul, Nat.mul_comm q (total x),
    Nat.add_comm (total x*q), Nat.add_mul_div_right _ _ den,Nat.add_comm]

theorem Legality.unique {a b : Nat → Nat} {N : Nat}
    (sa : LegalTo F a N) (sb : LegalTo F b N) (n : Nat) (lo : 1≤n) (hi : n≤N) : a n=b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : n≤m
    · rw [sa.initial n lo v, sb.initial n lo v]
    rw [sa.update n (by omega) hi,sb.update n (by omega) hi]
    apply congrArg (· + 1)
    apply congrArg F
    funext j
    have e : address a n j=address b n j := by
      unfold address
      rw [ih (n-(j.val+1)) (by omega) (by omega) (by omega)]
    have ok := sb.legal n (by omega) hi j
    unfold row
    rw [e];exact ih _ ok.2 ok.1 (by omega)

#print axioms arithmetic
#print axioms rational
#print axioms rat_exact
#print axioms Legality.unique
end Cross
