import UnitCase.Counts
import UnitCase.Census

/-!
Sharp uniform recovery of critical frequencies after one late unit change.
H denotes the height, not the ordinal number of the altered term. A position
r counts from zero within row H. Both signs and both endpoints are included.
-/
namespace UnitCase
open Boundary
set_option Elab.async false
set_option maxHeartbeats 3000000
variable {m H n k i r p z : Nat} {e y : Int} {a : Nat → Nat} {u w : Word}
variable {h : Nat}

theorem exact_count (law : Changed a m H r e) (d : Data m H r e)
    (lt : H<h) :
    ∃ z, Pulse.Frequency a h z ∧
      (z:Int) = ↑h +
        above m r e (↑h-↑H-1) - above m r e (↑h-↑H)
        + below m H r e (↑h-↑H+1) - below m H r e (↑h-↑H) := by
  obtain ⟨z,f,q⟩ := three_rows law d lt
  refine ⟨z,f,?_⟩
  rw [upper_mass d (by omega) (by omega),upper_mass d (by omega) (by omega),
    lower_mass d (by omega) (by omega),lower_mass d (by omega) (by omega)] at q
  rw [show ((h-1-H:Nat):Int)=↑h-↑H-1 by omega,show ((h-H:Nat):Int)=↑h-↑H by omega,
    show ((h+1-H:Nat):Int)=↑h-↑H+1 by omega] at q
  exact q

theorem recovers (law : Changed a m H r e) (d : Data m H r e)
    (late : H+m≤h) : Pulse.Frequency a h h := by
  have hm := d.hm
  obtain ⟨z,f,q⟩ := exact_count law d (h:=h) (by omega)
  have both := settled d (t:=↑h-↑H) (by omega)
  rw [show z=h by omega] at f
  exact f

theorem close (law : Changed a m H r e) (d : Data m H r e)
    (n : Nat) (hn : 1≤n) :
    a n≤Boundary.seq (avg m) n+1 ∧ Boundary.seq (avg m) n≤a n+1 := by
  have hm := d.hm
  have hH := d.hH
  by_cases low : n<base m H
  · rw [earlier law (by omega) hn (by unfold index;omega)]
    omega
  have cap := height m (H+(n+1))
  obtain ⟨t,_,hi,least⟩ := Boundary.least (fun t => n<base m (H+t)) (n:=n+1) (by omega)
  cases t with
  | zero => exact False.elim (low hi)
  | succ t =>
    have below := least t (by omega)
    have ref := (ordinary (m:=m) (k:=H+t) (by omega) (by omega) hn).2
      ⟨by omega,hi⟩
    have eq := next_base m (H+t) (by omega)
    change n<base m (H+t+1) at hi
    have val := rows law d t (n-base m (H+t)) (by omega)
    rw [show base m (H+t)+(n-base m (H+t))=n by omega] at val
    have := small_profile (↑m) (↑H) (↑r) e t (n-base m (H+t):Nat)
    omega

/-- All claims apply simultaneously to legal sequences and to the explicit
construction. The last conjunct expresses recovery of the exact full counts. -/
theorem unit (hm : 2≤m) (big : 2*m+4≤H) (pos : r<H) (sign : e= -1 ∨ e=1) :
    Changed (actual m H r e) m H r e ∧
    Boundary.seq (avg m) (index m H r)=H ∧
    ∀ a, Changed a m H r e →
      (∀ n, 1≤n → a n≤Boundary.seq (avg m) n+1 ∧ Boundary.seq (avg m) n≤a n+1) ∧
      (∀ t : Nat, At a m (H+t) (profile m H r e t)) ∧
      ∀ h, H+m≤h → Pulse.Frequency a h h := by
  have d : Data m H r e := ⟨by omega,by omega,by omega,by omega,sign⟩
  refine ⟨legal d,?_,fun a law =>
     ⟨close law d,rows law d,fun _ hl => recovers law d hl⟩⟩
  have s := height m H
  have t := next_base m H (by omega)
  exact (ordinary (by omega) (by omega) (by unfold index;omega)).2
    ⟨by unfold index;omega,by unfold index;omega⟩

theorem sharp (hm : 2≤m) (big : 2*m+4≤H) :
    Pulse.Frequency (actual m H (H-1) 1) (H+m-1) (H+m) ∧
    ¬ Pulse.Frequency (actual m H (H-1) 1) (H+m-1) (H+m-1) := by
  have d : Data m H (↑(H-1:Nat)) 1 := ⟨by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨z,f,q⟩ := exact_count (legal d) d (h:=H+m-1) (by omega)
  have d' : Data m H (↑H-1) 1 := by rw [←show ((H-1:Nat):Int)=↑H-1 by omega];exact d
  have last := last_loss d'
  rw [show ((H-1:Nat):Int)=↑H-1 by omega,
      show ((H+m-1:Nat):Int)-↑H=↑m-1 by omega] at q
  have same : z=H+m := by omega
  rw [same] at f
  exact ⟨f,fun g => by have := Pulse.Frequency.unique f g;omega⟩

theorem infinitely_many_drops (hm : 2≤m) (big : 2*m+4≤H) (N : Nat) :
    ∃ i, N≤i ∧ actual m H 1 (-1) (i+1)<actual m H 1 (-1) i := by
  have d : Data m H ((1:Nat):Int) (-1) :=
    ⟨by omega,by omega,by omega,by omega,by omega⟩
  have step := rows (legal d) d N
  refine ⟨base m (H+N),by have := height m (H+N);omega,?_⟩
  have p := step 0 (by omega)
  have q := step 1 (by omega)
  rw [Nat.add_zero] at p
  have eq : profile m H (1:Nat) (-1) N = low 1 (min ((N:Int)+1) m) := by
    unfold profile
    rw [if_pos rfl,if_pos (by omega),short,if_neg (by omega)]
    rfl
  rw [eq] at p q
  unfold low at p q
  split at p <;> split at q <;> omega

#check unit
#check sharp
#check infinitely_many_drops
#print axioms exact_count
#print axioms unit
#print axioms sharp
#print axioms infinitely_many_drops
end UnitCase
