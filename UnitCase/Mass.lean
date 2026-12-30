import UnitCase.Lift

/-! Counting a finite row with one or two intervals of exceptions. -/
namespace UnitCase
open Boundary
set_option Elab.async false
set_option maxHeartbeats 3000000
variable {m H n k i r p z : Nat} {e y : Int} {a : Nat → Nat} {u w : Word}

def mass (u : Word) (e : Int) : Nat → Int
| 0 => 0
| i+1 => mass u e i + if u i=e then 1 else 0

def part (x L i : Int) := min L (max 0 (i-x))

theorem part_step {x L : Int} (_hn : 0≤L) (i : Nat) :
    part x L (↑i+1) = part x L i + if (x≤↑i ∧ ↑i<x+L) then 1 else 0 := by
  unfold part
  split <;> omega

theorem two_runs (x L c D : Int) (lo : 0≤x) (hl : 0≤L) (sep : x+L≤c)
    (dl : 0≤D) (hi : c+D≤↑k)
    (hit : ∀ i : Int, 0≤i → i<k →
       (u i=e ↔ (x≤i ∧ i<x+L) ∨ (c≤i ∧ i<c+D))) :
    mass u e k=L+D := by
  have count (n : Nat) (nk : n≤k) : mass u e n = part x L n + part c D n := by
    induction n with
    | zero => rw [mass];unfold part;omega
    | succ i ih =>
      have test := hit i (by omega) (by omega)
      rw [mass,ih (by omega),show ((i+1:Nat):Int)=↑i+1 by omega,
        part_step hl,part_step dl]
      split <;> split <;> split <;> omega
  rw [count k (by omega)]
  unfold part;omega

theorem one_run (x L : Int) (lo : 0≤x) (hl : 0≤L) (hi : x+L≤↑k)
    (hit : ∀ i : Int, 0≤i → i<k → (u i=e ↔ x≤i ∧ i<x+L)) :
    mass u e k=L := by
  have h := two_runs (u:=u) (e:=e) (k:=k) 0 0 x L (by omega) (by omega)
    (by omega) hl hi (by intro i l d;have := hit i l d;omega)
  omega

theorem no_mass (hit : ∀ i : Int, 0≤i → i<k → u i≠e) : mass u e k=0 := by
  apply one_run 0 0 (by omega) (by omega) (by omega)
  intro i l d
  have := hit i l d
  omega

theorem constant_mass (s : Small u) (k : Nat) :
    mass u 0 k=↑k-mass u 1 k-mass u (-1) k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    have := s k
    simp only [mass]
    split <;> split <;> split <;> omega

theorem far_mass (s : Small u) (out : e < -1 ∨ 1 < e) (k : Nat) :
    mass u e k=0 := by
  apply no_mass
  intro i _ _
  have := s i
  omega

theorem At.count (d : At a m k u) (hk : 1≤k) (hm : 1≤m) (h : Nat) :
    (Pulse.count a h (base m (k+1)-1):Int) =
      ↑(Pulse.count a h (base m k-1)) + mass u (↑h-↑k) k := by
  have pos := height m k
  have prefixCount (l : Nat) (le : l≤k) :
      (Pulse.count a h (base m k-1+l) : Int)=
        ↑(Pulse.count a h (base m k-1)) + mass u (↑h-↑k) l := by
    induction l with
    | zero => rw [Nat.add_zero,mass,Int.add_zero]
    | succ i ih =>
      have x := d i (by omega)
      rw [←Nat.add_assoc,Pulse.count,mass]
      have fr := ih (by omega)
      rw [show base m k-1+i+1=base m k+i by omega]
      split <;> split <;> omega
  rw [next_base m k hk,show base m k+k-1=base m k-1+k by omega]
  exact prefixCount k (by omega)

#print axioms two_runs
#print axioms constant_mass
#print axioms At.count
end UnitCase
