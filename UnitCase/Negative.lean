import UnitCase.Word

/-! A negative unit either remains at the first place, fills an interval
of length m on the left, or travels at a fixed distance from the right. -/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {m k x b L c y t : Int}

theorem moving_down (hm : 2≤m) (hk : 2*m+3≤k) (hx : m≤x) (xk : x<k) (left : Int) :
    Step m k left (down x) (down (x+1)) := by
  intro i hi hu
  constructor
  · intro j hj h
    simp only [sample,read,delay,down]
    repeat' first | omega | split
  · refine ⟨if i=x+2 then 2 else 1,by split <;> omega,by split <;> omega,?_⟩
    simp only [sample,read,delay,down]
    repeat' first | omega | split

theorem growing_down (hm : 2≤m) (hk : x+L+m+1≤k) (hx : 0≤x) (xm : x<m)
    (lo : 1≤L) (hi : L≤m)
    (grow : b=(if x=0 ∨ L=m then L else L+1)) (left : Int) :
    Step m k left (low x L) (low x b) := by
  intro i hi' hu
  have lg : L≤b ∧ b≤L+1 ∧ b≤m := by rw [grow]; split <;> omega
  constructor
  · intro j hj h
    simp only [sample,read,delay,low]
    repeat' first | omega | split
  · by_cases s : i=x
    · refine ⟨m,by omega,by omega,?_⟩
      simp only [sample,read,delay,low]
      repeat' first | omega | split
    by_cases g : i=x+L ∧ b=L+1
    · refine ⟨L+1,by omega,by omega,?_⟩
      simp only [sample,read,delay,low]
      repeat' first | omega | split
    refine ⟨1,by omega,by omega,?_⟩
    simp only [sample,read,delay,low]
    repeat' first | omega | split

#print axioms moving_down
#print axioms growing_down
end UnitCase
