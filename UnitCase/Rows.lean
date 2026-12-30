import UnitCase.Lift
import UnitCase.Advance

/-! The formula is about the recurrence on positive indices. In particular
there is an actual legal sequence and not just an implication about
hypothetical solutions. -/
namespace UnitCase
open Boundary
set_option Elab.async false
set_option maxHeartbeats 3000000
variable {m H n k i r p z : Nat} {e y : Int} {a : Nat → Nat} {u w : Word}

abbrev Changed (a : Nat → Nat) (m H r : Nat) (e : Int) :=
  Law m (index m H r) (value H e) a

def actual (m H r : Nat) (e : Int) := pert m (index m H r) (value H e)

theorem legal (d : Data m H r e) : Changed (actual m H r e) m H r e := by
  have hm := d.hm
  have hH := d.hH
  have se := d.sign
  have := height m H
  apply canonical <;> (try simp only [index,value]) <;> omega

theorem before_row (law : Changed a m H r e) (h : Data m H r e)
    (hk : 2≤k) (lt : k<H) (low : base m k≤n) (high : n<base m (k+1)) :
    a n=k := by
  have hm := h.hm
  have pos := height m k
  have cap : base m (k+1)≤base m H := by
    have := Pulse.tri_mono (i:=k+1-1) (j:=H-1) (by omega)
    unfold base;omega
  rw [earlier law (by omega) (by omega) (by unfold index;omega)]
  exact (ordinary (by omega) hk (by omega)).2 ⟨low,high⟩

theorem before_end (law : Changed a m H r e) (h : Data m H r e) (hk : 3≤k) (hu : k≤H) :
    a (base m k-1)=k-1 := by
  have eq := next_base m (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at eq
  apply before_row law h (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)]
  omega

theorem first_row (law : Changed a m H r e) (h : Data m H r e) :
    At a m H (profile m H r e 0) := by
  have hm := h.hm
  have hH := h.hH
  have se := h.sign
  have prev : H-1+1=H := by omega
  have pos := height m H
  have frame : Window a m (H-1) (-1) flat (profile m H r e 0) := by
    refine ⟨by omega,by omega,?_,?_,fun _ => by unfold flat;omega,
      small_profile _ _ _ _ _⟩
    · intro l hl
      rw [before_row law h (k:=H-1) (by omega) (by omega) (by omega)
        (by rw [next_base m (H-1) (by omega)];omega)]
      unfold flat;omega
    · rw [before_end law h (by omega) (by omega)]
      omega
  have target : At a m (H-1+1) (profile m H r e 0) := by
    apply frame.produce
    intro i hi
    rw [prev]
    by_cases same : i=r
    · left
      subst i
      rw [pulse_value h,show a (base m H+r) = value H e from law.replace]
      unfold value;omega
    right
    refine ⟨law.step _ (by omega) (by unfold index;omega),?_⟩
    rw [show ((H-1:Nat):Int) = ↑H-1 by omega]
    exact begins h (by omega) (by omega) (by omega)
  rw [prev] at target
  exact target

theorem rows (law : Changed a m H r e) (h : Data m H r e) (t : Nat) :
    At a m (H+t) (profile m H r e t) := by
  have hm := h.hm
  have hH := h.hH
  have rH := h.hi
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => exact first_row law h
    | succ t =>
      have old := ih t (by omega)
      have left : (a (base m (H+t)-1) : Int)=↑(H+t)+before m H r e t := by
        unfold before
        split
        · rw [show H+t=H by omega,before_end law h (by omega) (by omega)];omega
        · have eq := next_base m (H+(t-1)) (by omega)
          rw [show H+(t-1)+1=H+t by omega] at eq
          have v := ih (t-1) (by omega) (H+(t-1)-1) (by omega)
          rw [show base m (H+t)-1=base m (H+(t-1))+(H+(t-1)-1) by omega,v,
            show ((t-1:Nat):Int)=↑t-1 by omega,
            show ((H+(t-1)-1:Nat):Int)=↑H+↑t-2 by omega]
          omega
      have frame : Window a m (H+t) (before m H r e t)
          (profile m H r e t) (profile m H r e (t+1:Nat)) :=
        ⟨by omega,by omega,old,left,small_profile _ _ _ _ _,small_profile _ _ _ _ _⟩
      have cap : base m H≤base m (H+t) := by
        have := Pulse.tri_mono (i:=H-1) (j:=H+t-1) (by omega)
        unfold base;omega
      have high := height m H
      have nxt := next_base m (H+t) (by omega)
      apply frame.produce
      intro i hi
      right
      refine ⟨law.step _ (by omega) (by unfold index;omega),?_⟩
      rw [show ((H+t:Nat):Int)=↑H+↑t by omega,
        show ((t+1:Nat):Int)=↑t+1 by omega]
      exact advance h (by omega) _ (by omega) (by omega)

#print axioms legal
#print axioms rows
end UnitCase
