import UnitCase.Word

/-! Special shape when the very first place is increased. -/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {m k x b L c y t : Int}

structure HeadData (m k b c : Int) : Prop where
  hm : 2≤m
  hk : 2*m+4≤k
  lo : 0≤b
  bd : b≤c
  cu : c≤m
  cap : c≤b+2
  small : m=2 → c=0
  grow : 3≤m → b<m → b+1≤c
  leap : b+2≤c ↔ 1≤b ∧ b+4≤m

theorem head_range (h : HeadData m k b c)
    {i j : Int} (hi : 0≤i) (hu : i≤k) (hj : 1≤j) (jm : j≤m) :
    head c i ≤ sample k (-1) (head b) (head c) i j ∧
    sample k (-1) (head b) (head c) i j ≤ head c i + 1 := by
  obtain ⟨hm,hk,lo,bd,cu,cap,small,grow,leap⟩ := h
  have far : head b (k+i-j)=0 := by unfold head;split <;> (try split) <;> omega
  unfold sample
  generalize he : delay k (head b) (head c) i j = p
  rw [delay,far] at he
  simp only [head] at he
  simp only [read,head]
  split at he <;> (try split at he) <;> (try split at he) <;> subst p <;>
    (repeat' first | omega | split)

theorem head_step (h : HeadData m k b c) :
    Step m k (-1) (head b) (head c) := by
  intro i hi hu
  refine ⟨fun _ a d => head_range h hi hu a d,?_⟩
  obtain ⟨hm,hk,lo,bd,cu,cap,small,grow,leap⟩ := h
  by_cases r : i=3 ∧ 3≤m
  · refine ⟨3,by omega,by omega,?_⟩
    simp only [sample,read,delay,head]
    repeat' first | omega | split
  by_cases f : i=b+3 ∧ b<c
  · refine ⟨b+1,by omega,by omega,?_⟩
    simp only [sample,read,delay,head]
    repeat' first | omega | split
  by_cases a : i=b+4 ∧ b+2≤c
  · refine ⟨i,by omega,by omega,?_⟩
    simp only [sample,read,delay,head]
    repeat' first | omega | split
  refine ⟨1,by omega,by omega,?_⟩
  have far : head b (k+i-1)=0 := by unfold head;split <;> (try split) <;> omega
  rw [sample,delay,far]
  simp only [read,head]
  repeat' first | omega | split

#print axioms head_step
end UnitCase
