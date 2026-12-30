import After.Sums

/-! Propagating a row through the actual nested addresses, with
positivity required separately from the truncated natural subtraction. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {a : Nat → Nat}

def Lines (a : Nat → Nat) (s p l e : Nat) :=
  ∀ r, r<p → a (s+r)+dent l e r=p

def Matches (a : Nat → Nat) (m s p l e u h z r : Nat) :=
  ∀ j : Fin m,
    (1≤address a (s+p+r) j ∧ address a (s+p+r) j<s+p+r) ∧
    row m a (s+p+r) j+hit l e u h z r j.val=p

theorem sample (b : Shape l e u h z) (room : 2*u+m+2≤p) (start : 2≤s)
    (prior : a (s-1)+z=p) (old : Lines a s p l e) (hr : r<p+2)
    (f : ∀ i, i<r → a (s+p+i)+dent u h i=p+2) :
    Matches a m s p l e u h z r := by
  intro j
  have jl := j.isLt
  have gu := b.growing
  have d : a (s+p+r-(j.val+1))+lag u h r j.val=p+2 := by
    rw [lag]
    split
    · have v := old (p+r-(j.val+1)) (by omega)
      rw [dent_end (by omega),show s+(p+r-(j.val+1))=s+p+r-(j.val+1) by omega] at v
      omega
    rw [show s+p+r-(j.val+1)=s+p+(r-(j.val+1)) by omega]
    exact f _ (by omega)
  have w := lag_le b.fresh u r j.val
  have behind : r+lag u h r j.val<p+2 := by
    by_cases small : r<p
    · omega
    rw [lag,if_neg (by omega),dent_end (by omega)]
    omega
  have pos : 1≤r+lag u h r j.val := by
    by_cases zero : r=0
    · rw [lag,if_pos (by omega)];omega
    omega
  unfold row address
  refine ⟨by omega,?_⟩
  rw [hit]
  split
  next v =>
    rw [show s+p+r-a (s+p+r-(j.val+1))=s-1 by omega];exact prior
  rw [show s+p+r-a (s+p+r-(j.val+1))=s+(r+lag u h r j.val-2) by omega]
  exact old _ (by omega)

theorem propagate (hm : 1≤m) (f : Plan F p l e u h z)
    (room : 2*u+m+2≤p) (start : 2≤s) (prior : seq F (s-1)+z=p)
    (old : Lines (seq F) s p l e) (hr : r<p+2) :
    seq F (s+p+r)+dent u h r=p+2 ∧ Matches (seq F) m s p l e u h z r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have reads := sample f.toShape room start prior old hr
      (fun i l => (ih i l (by omega)).1)
    refine ⟨?_,reads⟩
    rw [seq_update _ (by omega)]
    apply expected hm f r
    exact combine (fun j => (reads j).2)

structure Finished (F : Op m) (s p l e : Nat) : Prop where
  checked : LegalTo F (seq F) (s+p-1)
  band : Lines (seq F) s p l e

theorem extend (hm : 1≤m) (f : Plan F p l e u h z)
    (room : 2*u+m+2≤p) (start : 2≤s) (prior : seq F (s-1)+z=p)
    (old : Finished F s p l e) : Finished F (s+p) (p+2) u h := by
  have v := fun r (w : r<p+2) => propagate hm f room start prior old.band w
  refine ⟨⟨old.checked.initial,?_,fun n l _ => seq_update n l⟩,fun r l => (v r l).1⟩
  intro n late endn j
  by_cases sm : n≤s+p-1
  · exact old.checked.legal n late sm j
  have b := ((v (n-(s+p)) (by omega)).2 j).1
  rw [show s+p+(n-(s+p))=n by omega] at b
  exact b

theorem flat_inputs (b : Shape l e u h z) (v : Matches a m s p l e u h z r)
    (w : a (s+p+r)+dent u h r=p+2) (m1 : r≠2*l+1)
    (m2 : r≠2*l+2) (m3 : r≠2*l+3) (j : Fin m) :
    row m a (s+p+r) j+2=a (s+p+r) := by
  have t := (v j).2
  have u1 := b.growing
  have u2 := b.short
  by_cases ev : r%2=0
  · rw [even b ev,if_neg (by omega)] at t
    rw [dent_even ev] at w
    omega
  by_cases lo : r<2*l+1
  · rw [inside b (by omega) lo] at t
    rw [dent,if_neg ev,if_pos (by omega)] at w
    omega
  rw [clear u (by omega)] at t
  rw [dent_end (by omega)] at w
  omega

#print axioms sample
#print axioms extend
#print axioms flat_inputs
end After
