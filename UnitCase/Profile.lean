import UnitCase.Start
import UnitCase.Negative

/-! Explicit row shapes for the two signs of a single late unit error. -/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {m k x b L c y t : Int}

structure Data (m H r e : Int) : Prop where
  hm : 2≤m
  hH : 2*m+4≤H
  lo : 0≤r
  hi : r<H
  sign : e = -1 ∨ e=1

def short (m r t : Int) := if r=0 then 1 else min (t+1) m
def front (m t : Int) : Int :=
  if m=2 then 0 else max 0 (min m (min (2*t-1) (t+(m-3)/2)))
def width (m H r t : Int) : Int := min t (max 0 (m+r+1-H))

def profile (m H r e t : Int) : Word :=
  if e = -1 then
    if r<m then low r (short m r t) else down (r+t)
  else if r=0 then head (front m t)
  else if r<m-1 then (if t=0 then up r else flat)
  else right (r+t) (width m H r t)

def before (m H r e t : Int) : Int :=
  if t=0 then -1 else profile m H r e (t-1) (H+t-2) - 1

variable {H r e : Int}
theorem small_profile (m H r e t i : Int) :
    -1≤profile m H r e t i ∧ profile m H r e t i≤1 := by
  unfold profile
  repeat' split <;> try simp only [low,down,head,up,flat,right]
  all_goals (repeat' first | omega | split)

theorem pulse_value (h : Data m H r e) :
    profile m H r e 0 r = e := by
  obtain ⟨hm,hH,lo,hi,sg⟩ := h
  have sm : short m r 0=1 := by unfold short;split <;> omega
  unfold profile
  rw [if_pos (show (0:Int)=0 by rfl)]
  repeat' split <;> try simp only [sm,low,down,head,flat,up,right]
  all_goals (repeat' first | omega | split)
  all_goals contradiction

theorem swap_start {v w : Word} {i : Int} (hi : 0≤i)
    (same : ∀u, 0≤u → v u=w u) (ok : emits m k (-1) flat w i) :
    emits m k (-1) flat v i := by
  have e (j : Int) : sample k (-1) flat v i j=sample k (-1) flat w i j := by
    have d : delay k flat v i j=delay k flat w i j := by
      unfold delay
      split
      · rfl
      · rw [same _ (by omega)]
    unfold sample
    rw [d]
    unfold read
    rw [same 0 (by decide)]
  simp only [emits,e,same _ hi]
  exact ok

theorem begins (h : Data m H r e) {i : Int} (hi : 0≤i) (hu : i<H) (ne : i≠r) :
    emits m (H-1) (-1) flat (profile m H r e 0) i := by
  obtain ⟨hm,hH,lo,rH,sg⟩ := h
  unfold profile
  split
  · refine swap_start hi ?_ (minus_start hm (by omega) lo (by omega) hi (by omega) ne)
    intro u _
    have sm : short m r 0=1 := by unfold short;split <;> omega
    rw [sm]
    split <;> simp only [low,down] <;> (repeat' first | omega | split)
  split
  · have z : front m 0=0 := by unfold front;split <;> omega
    rw [z]
    apply head_start hm (by omega) hi (by omega) (by omega)
  refine swap_start hi ?_ (plus_start hm (by omega) (show 1≤r by omega) (by omega) hi (by omega) ne)
  intro u _
  rw [if_pos (show (0:Int)=0 by rfl)]
  split <;> simp only [width,up,right] <;> (repeat' first | omega | split)

theorem negative (h : Data m H r e) (ht : 0≤t) (neg : e = -1) (y : Int) :
    Step m (H+t) y (profile m H r e t) (profile m H r e (t+1)) := by
  obtain ⟨hm,hH,lo,rH,_⟩ := h
  simp only [profile,if_pos neg]
  by_cases hr : r<m
  · rw [if_pos hr,if_pos hr]
    apply growing_down hm _ lo hr
    all_goals unfold short; (repeat' first | omega | split)
  rw [if_neg hr,if_neg hr, ← Int.add_assoc r t 1]
  exact moving_down hm (by omega) (by omega) (by omega) _

#print axioms small_profile
#print axioms pulse_value
#print axioms begins
#print axioms negative
end UnitCase
