import UnitCase.Rows
import UnitCase.Mass

/-! No height h can appear before row h-1 or after row h+1 once h>H.
Frequency is defined by a constant ordinary prefix count on the tail. -/
namespace UnitCase
open Boundary
set_option Elab.async false
set_option maxHeartbeats 3000000
variable {m H n k i r p z : Nat} {e y : Int} {a : Nat → Nat} {u w : Word}
variable {h t : Nat}

theorem clear_head (law : Changed a m H r e) (d : Data m H r e)
    (hh : H≤h) (hn : n<base m H) : Pulse.count a h n=0 := by
  have hm := d.hm
  have hH := d.hH
  induction n with
  | zero => rfl
  | succ n ih =>
    have cap : base m H ≤ base m h := by
      have := Pulse.tri_mono (i:=H-1) (j:=h-1) (by omega)
      unfold base;omega
    have ne : a (n+1)≠h := by
      unfold Ne
      rw [earlier law (by omega) (by omega) (by unfold index;omega),
        ordinary (by omega) (by omega) (by omega)]
      omega
    rw [Pulse.count,ih (by omega),if_neg ne]

theorem clear_rows (law : Changed a m H r e) (d : Data m H r e)
    (lt : H+t<h) : Pulse.count a h (base m (H+t)-1)=0 := by
  have hm := d.hm
  have hH := d.hH
  induction t with
  | zero =>
    have := height m H
    rw [Nat.add_zero]
    exact clear_head law d (by omega) (by omega)
  | succ t ih =>
    have add := (rows law d t).count (by omega) (by omega) h
    rw [ih (by omega),far_mass (small_profile _ _ _ _ _) (by omega)] at add
    rw [show H+t.succ=H+t+1 by omega]
    omega

theorem frozen (law : Changed a m H r e) (d : Data m H r e) (hh : H≤h) :
    Pulse.Frequency a h (Pulse.count a h (base m (h+2)-1)) := by
  have hm := d.hm
  have hH := d.hH
  have eq (s : Nat) : Pulse.count a h (base m (h+2+s)-1) =
      Pulse.count a h (base m (h+2)-1) := by
    induction s with
    | zero => rfl
    | succ i ih =>
      have add := (rows law d (h+2+i-H)).count (by omega) (by omega) h
      rw [show H+(h+2+i-H)=h+2+i by omega,ih,
        far_mass (small_profile _ _ _ _ _) (by omega)] at add
      rw [show h+2+i.succ=h+2+i+1 by omega]
      omega
  refine ⟨base m (h+2)-1,?_⟩
  intro i hi
  have lo := Pulse.count_mono (a:=a) (h:=h) hi
  have big := height m (h+2+i)
  have high := Pulse.count_mono (a:=a) (h:=h) (i:=i)
    (j:=base m (h+2+i)-1) (by omega)
  rw [eq] at high
  omega

theorem three_rows (law : Changed a m H r e) (d : Data m H r e) (lt : H<h) :
    ∃ z, Pulse.Frequency a h z ∧
      (z:Int) = ↑h +
        mass (profile m H r e ((h-1-H):Nat)) 1 (h-1)
        - mass (profile m H r e ((h-H):Nat)) 1 h
        + mass (profile m H r e ((h+1-H):Nat)) (-1) (h+1)
        - mass (profile m H r e ((h-H):Nat)) (-1) h := by
  have hm := d.hm
  have hH := d.hH
  refine ⟨_,frozen law d (by omega),?_⟩
  have zero := clear_rows (h:=h) (t:=h-1-H) law d (by omega)
  have l := (rows law d (h-1-H)).count (by omega) (by omega) h
  have c := (rows law d (h-H)).count (by omega) (by omega) h
  have f := (rows law d (h+1-H)).count (by omega) (by omega) h
  rw [zero,show H+(h-1-H)=h-1 by omega,show h-1+1=h by omega,
    show (↑h:Int)-↑(h-1:Nat)=1 by omega] at l
  rw [show H+(h-H)=h by omega,show (↑h:Int)-↑h=0 by omega,
    constant_mass (small_profile _ _ _ _ _)] at c
  rw [show H+(h+1-H)=h+1 by omega,show (↑h:Int)-↑(h+1:Nat)= -1 by omega] at f
  rw [show h+1+1=h+2 by omega] at f
  omega

#print axioms three_rows
end UnitCase
