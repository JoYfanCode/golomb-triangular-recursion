import UnitCase.Word

/-! A positive defect at the right creates a short negative block on the left. -/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {m k x b L c y t : Int}

structure RightData (m k x b c y : Int) : Prop where
  hm : 2≤m
  hk : 2*m+3≤k
  hx : m-1+c≤x
  xk : x<k
  lo : 0≤b
  bd : b≤c
  cu : c≤m
  cap : c=0 ∨ c≤m+x+1-k
  grow : c=if k-x+b≤m then b+1 else b
  ys : -1≤y ∧ y≤0
  fst : x≠k-1 ∨ b=0 → y=-1

theorem right_range (h : RightData m k x b c y)
    {i j : Int} (hi : 0≤i) (hu : i≤k) (hj : 1≤j) (jm : j≤m) :
    right (x+1) c i ≤ sample k y (right x b) (right (x+1) c) i j ∧
    sample k y (right x b) (right (x+1) c) i j ≤ right (x+1) c i + 1 := by
  obtain ⟨hm,hk,hx,xk,lo,bd,cu,cap,grow,ys,fst⟩ := h
  have g : c≤b+1 ∧ (k-x+b≤m → c=b+1) := by rw [grow];split <;> omega
  clear grow
  unfold sample
  generalize he : delay k (right x b) (right (x+1) c) i j = p
  simp only [delay,right] at he
  simp only [read,right]
  split at he <;> split at he <;> (try split at he) <;> subst p <;>
    (repeat' first | omega | split)

theorem right_step (h : RightData m k x b c y) :
    Step m k y (right x b) (right (x+1) c) := by
  intro i hi hu
  refine ⟨fun _ a d => right_range h hi hu a d,?_⟩
  obtain ⟨hm,hk,hx,xk,lo,bd,cu,cap,grow,ys,fst⟩ := h
  have g : c≤b+1 ∧ (b<c ↔ k-x+b≤m) := by rw [grow];split <;> omega
  clear grow
  by_cases a : i=b ∧ b<c
  · refine ⟨i+k-x,by omega,by omega,?_⟩
    simp only [sample,read,delay,right]
    repeat' first | omega | split
  by_cases r : (i=0 ∧ x=k-1) ∨ i=x+2
  · refine ⟨2,by omega,by omega,?_⟩
    simp only [sample,read,delay,right]
    repeat' first | omega | split
  refine ⟨1,by omega,by omega,?_⟩
  simp only [sample,read,delay,right]
  repeat' first | omega | split

#print axioms right_step
end UnitCase
