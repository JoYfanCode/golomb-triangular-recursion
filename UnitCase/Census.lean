import UnitCase.Mass
import UnitCase.Profile

/-! The two nonzero deviation counts of an entire row. -/
namespace UnitCase
set_option Elab.async false
set_option maxHeartbeats 6000000
variable {m k x b L c y t : Int}

variable {H r e : Int} {n : Nat}

def above (m r e t : Int) : Int :=
  if e= -1 then 0 else if r=0 ∨ m-1≤r ∨ t=0 then 1 else 0
def below (m H r e t : Int) : Int :=
  if e= -1 then (if r<m then short m r t else 1)
  else if r=0 then 1+front m t
  else if r<m-1 then 0
  else width m H r t

theorem upper_mass (d : Data m H r e) (ht : 0≤t) (hn : ↑n=H+t) :
    mass (profile m H r e t) 1 n=above m r e t := by
  obtain ⟨hm,hH,lo,rH,_⟩ := d
  unfold profile above
  by_cases neg : e= -1
  · rw [if_pos neg,if_pos neg]
    apply no_mass
    intro i _ _
    split <;> simp only [low,down] <;> (repeat' first | omega | split)
  rw [if_neg neg,if_neg neg]
  by_cases first : r=0
  · rw [if_pos first,if_pos (by omega)]
    apply one_run 0 1 (by omega) (by omega) (by omega)
    intro i _ _
    unfold head;repeat' first | omega | split
  rw [if_neg first]
  by_cases er : r<m-1
  · rw [if_pos er]
    by_cases start : t=0
    · rw [if_pos start,if_pos (by omega)]
      apply one_run r 1 (by omega) (by omega) (by omega)
      intro i _ _
      unfold up;split <;> omega
    rw [if_neg start,if_neg (by omega)]
    apply no_mass
    intro i _ _
    unfold flat;omega
  rw [if_neg er,if_pos (by omega)]
  apply one_run (r+t) 1 (by omega) (by omega) (by omega)
  intro i _ _
  unfold right
  repeat' first | omega | split

theorem lower_mass (d : Data m H r e) (ht : 0≤t) (hn : ↑n=H+t) :
    mass (profile m H r e t) (-1) n=below m H r e t := by
  obtain ⟨hm,hH,lo,rH,_⟩ := d
  unfold profile below
  by_cases neg : e= -1
  · rw [if_pos neg,if_pos neg]
    by_cases er : r<m
    · rw [if_pos er,if_pos er]
      have size : 1≤short m r t ∧ short m r t≤m := by unfold short;split <;> omega
      apply one_run r (short m r t) (by omega) (by omega) (by omega)
      intro i _ _
      unfold low
      split <;> omega
    rw [if_neg er,if_neg er]
    apply one_run (r+t) 1 (by omega) (by omega) (by omega)
    intro i _ _
    unfold down;split <;> omega
  rw [if_neg neg,if_neg neg]
  by_cases first : r=0
  · rw [if_pos first,if_pos first]
    have size : 0≤front m t ∧ front m t≤m := by unfold front;split <;> omega
    apply two_runs 1 1 3 (front m t) (by omega) (by omega) (by omega) (by omega) (by omega)
    intro i _ _
    unfold head;repeat' first | omega | split
  rw [if_neg first,if_neg first]
  by_cases er : r<m-1
  · rw [if_pos er,if_pos er]
    apply no_mass
    intro i _ _
    split <;> simp only [up,flat] <;> (repeat' first | omega | split)
  rw [if_neg er,if_neg er]
  have size : 0≤width m H r t ∧ width m H r t≤t := by unfold width;omega
  apply one_run 0 (width m H r t) (by omega) (by omega) (by omega)
  intro i _ _
  unfold right
  repeat' first | omega | split

theorem settled (d : Data m H r e) (ht : m≤t) :
    above m r e (t-1)=above m r e t ∧ below m H r e (t+1)=below m H r e t := by
  obtain ⟨hm,hH,lo,rH,_⟩ := d
  constructor
  · unfold above;repeat' first | omega | split
  · unfold below short front width
    repeat' first | omega | split

theorem last_loss (d : Data m H (H-1) 1) :
    above m (H-1) 1 (m-1-1) - above m (H-1) 1 (m-1) +
    below m H (H-1) 1 (m-1+1) - below m H (H-1) 1 (m-1) = 1 := by
  obtain ⟨hm,hH,lo,rH,_⟩ := d
  unfold above below width
  repeat' first | omega | split

#print axioms upper_mass
#print axioms lower_mass
#print axioms settled
#print axioms last_loss
end UnitCase
