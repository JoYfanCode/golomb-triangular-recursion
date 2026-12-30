import UnitCase.Word

/-! Initial row, isolated defects, and the absorbing zero row. -/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {m k x b L c y t : Int}

theorem flat_step (hm : 2≤m) (hk : 2*m+3≤k) : Step m k (-1) flat flat := by
  intro i hi hu
  constructor
  · intro j hj h
    simp only [sample,read,delay,flat]
    repeat' first | omega | split
  · refine ⟨1,by omega,by omega,?_⟩
    simp only [sample,read,delay,flat]
    repeat' first | omega | split

theorem minus_start (hm : 2≤m) (hk : 2*m+3≤k) (hx : 0≤x) (_xk : x≤k)
    {i : Int} (hi : 0≤i) (hu : i≤k) (ne : i≠x) :
    emits m k (-1) flat (down x) i := by
  constructor
  · intro j hj h
    simp only [sample,read,delay,flat,down]
    repeat' first | omega | split
  · refine ⟨if i=x+1 then 2 else 1,by split <;> omega,by split <;> omega,?_⟩
    simp only [sample,read,delay,flat,down]
    repeat' first | omega | split

theorem plus_start (hm : 2≤m) (hk : 2*m+3≤k) (hx : 1≤x) (_xk : x≤k)
    {i : Int} (hi : 0≤i) (hu : i≤k) (ne : i≠x) :
    emits m k (-1) flat (up x) i := by
  constructor
  · intro j hj h
    simp only [sample,read,delay,flat,up]
    repeat' first | omega | split
  · refine ⟨1,by omega,by omega,?_⟩
    simp only [sample,read,delay,flat,up]
    repeat' first | omega | split

theorem head_start (hm : 2≤m) (hk : 2*m+3≤k)
    {i : Int} (hi : 0≤i) (hu : i≤k) (ne : i≠0) :
    emits m k (-1) flat (head 0) i := by
  constructor
  · intro j hj h
    simp only [sample,read,delay,flat,head]
    repeat' first | omega | split
  · refine ⟨1,by omega,by omega,?_⟩
    simp only [sample,read,delay,flat,head]
    repeat' first | omega | split

theorem vanishes (hm : 2≤m) (hk : 2*m+3≤k) (hx : 1≤x) (xm : x<m-1) :
    Step m k (-1) (up x) flat := by
  intro i hi hu
  constructor
  · intro j hj h
    simp only [sample,read,delay,flat,up]
    repeat' first | omega | split
  · refine ⟨if i=x+1 then m else 1,by split <;> omega,by split <;> omega,?_⟩
    simp only [sample,read,delay,flat,up]
    repeat' first | omega | split

#print axioms flat_step
#print axioms minus_start
#print axioms plus_start
#print axioms head_start
#print axioms vanishes
end UnitCase
