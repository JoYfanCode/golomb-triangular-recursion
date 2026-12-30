import UnitCase.Profile
import UnitCase.Head
import UnitCase.Positive

/-! No search over m, position or duration is used. -/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {m k x b L c y t : Int}

variable {H r e : Int}

theorem expand (hm : 2≤m) (hk : 2*m+4≤k) (ht : 0≤t) :
    HeadData m k (front m t) (front m (t+1)) := by
  by_cases small : m=2
  · simp only [front,if_pos small]
    constructor <;> omega
  simp only [front,if_neg small]
  constructor <;> omega

theorem reach (h : Data m H r e) (ht : 0≤t) (upward : e=1) (hx : m-1≤r) :
    RightData m (H+t) (r+t) (width m H r t) (width m H r (t+1)) (before m H r e t) := by
  obtain ⟨hm,hH,lo,rH,_⟩ := h
  have y : before m H r e t=(if t=0 then -1 else if r=H-1 then 0 else -1) := by
    unfold before
    split
    · rfl
    simp only [profile,if_neg (show e≠-1 by omega),if_neg (show r≠0 by omega),
      if_neg (show ¬r<m-1 by omega),right,width]
    repeat' first | omega | split
  rw [y]
  unfold width
  constructor <;> (repeat' first | omega | split)

theorem advance (h : Data m H r e) (ht : 0≤t) :
    Step m (H+t) (before m H r e t) (profile m H r e t) (profile m H r e (t+1)) := by
  by_cases neg : e = -1
  · exact negative h ht neg _
  have hm := h.hm
  have hH := h.hH
  have lo := h.lo
  have sign := h.sign
  have one : e=1 := by omega
  have reset (hr : r<m-1) : before m H r e t = -1 := by
    unfold before
    split
    · rfl
    simp only [profile,if_neg neg,if_pos hr]
    by_cases zero : r=0
    · rw [if_pos zero]
      have cap : front m (t-1) ≤ m := by unfold front;split <;> omega
      unfold head
      repeat' first | omega | split
    rw [if_neg zero]
    split <;> simp only [up,flat] <;> (repeat' first | omega | split)
  simp only [profile,if_neg neg]
  by_cases zero : r=0
  · rw [if_pos zero,if_pos zero,reset (by omega)]
    exact head_step (expand hm (by omega) ht)
  rw [if_neg zero,if_neg zero]
  by_cases low : r<m-1
  · rw [if_pos low,if_pos low,reset low,if_neg (show t+1≠0 by omega)]
    split
    · exact vanishes hm (by omega) (by omega) low
    · exact flat_step hm (by omega)
  rw [if_neg low,if_neg low,←Int.add_assoc r t 1]
  exact right_step (reach h ht one (by omega))

#print axioms advance
end UnitCase
