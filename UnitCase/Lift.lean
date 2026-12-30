import UnitCase.Base

/-! Interpretation of a signed row certificate in the original recurrence.
A zero-based position i in row k has absolute address base m k + i.
The two possible boundary reads are handled explicitly. -/
namespace UnitCase
open Boundary
set_option Elab.async false
set_option maxHeartbeats 3000000
variable {m H n k i r p z : Nat} {e y : Int} {a : Nat → Nat} {u w : Word}

def Small (u : Word) : Prop := ∀s, -1≤u s ∧ u s≤1
def At (a : Nat → Nat) (m k : Nat) (u : Word) : Prop :=
  ∀ i : Nat, i<k → (a (base m k+i) : Int)=k+u i

structure Window (a : Nat → Nat) (m k : Nat) (y : Int) (u w : Word) : Prop where
  hm : 1≤m
  hk : m+1≤k
  old : At a m k u
  left : (a (base m k-1) : Int)=k+y
  low : Small u
  high : Small w

theorem Window.reads (d : Window a m k y u w) (ih : ∀ l : Nat, l<i →
    (a (base m (k+1)+l) : Int)=↑(k+1)+w l) (hi : i≤k) (j : Fin m) :
    (row m a (base m (k+1)+i) j : Int) = k+sample k y u w i (j.val+1) := by
  have hm := d.hm
  have hk := d.hk
  have move := next_base m k (by omega)
  have oldPos := height m k
  have dist : (a (base m (k+1)+i-(j.val+1)) : Int) =
      k+delay k u w i (j.val+1) := by
    rw [delay]
    split
    · have h := d.old (k+i-(j.val+1)) (by omega)
      rw [show base m (k+1)+i-(j.val+1)=base m k+(k+i-(j.val+1)) by omega,
          h,show ((k+i-(j.val+1):Nat):Int) = ↑k+↑i-(↑j.val+1) by omega]
    · have h := ih (i-(j.val+1)) (by omega)
      rw [show base m (k+1)+i-(j.val+1)=base m (k+1)+(i-(j.val+1)) by omega,
          h,show ((i-(j.val+1):Nat):Int)=↑i-(↑j.val+1) by omega]
      omega
  have cut := clip (m:=↑m) (k:=↑k) (i:=↑i) (j:=↑j.val+1) (old:=u) (fresh:=w)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun s _ _ => d.low s) (fun s _ _ => d.high s)
  unfold sample
  generalize es : (↑i:Int)-delay k u w i (j.val+1) = s
  have hit : (address a (base m (k+1)+i) j : Int) = base m k+s := by
    unfold address
    omega
  unfold row
  rw [read]
  split
  · rw [show address a (base m (k+1)+i) j = base m k-1 by omega,d.left]
  split
  · rw [show address a (base m (k+1)+i) j = base m k+s.toNat by omega,
        d.old s.toNat (by omega),show (s.toNat:Int)=s by omega]
  rw [show address a (base m (k+1)+i) j = base m (k+1)+0 by omega,
      ih 0 (by omega),show ((0:Nat):Int)=0 by rfl]
  omega

theorem Window.produce (d : Window a m k y u w)
    (atIndex : ∀ i : Nat, i≤k →
     ((a (base m (k+1)+i) : Int)=↑(k+1)+w i) ∨
     (a (base m (k+1)+i)=avg m (row m a (base m (k+1)+i))+1 ∧ emits m k y u w i)) :
    At a m (k+1) w := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases atIndex i (by omega) with done|⟨step,bounds,found⟩
    · exact done
    have readout := d.reads (i:=i) (fun l hl => ih l hl (by omega)) (by omega)
    have hm := d.hm
    have hk := d.hk
    have := d.high i
    let l := (↑k+w i).toNat
    have leq : (l:Int) = ↑k+w i := by unfold l;omega
    have ran (j : Fin m) :
        l ≤ row m a (base m (k+1)+i) j ∧ row m a (base m (k+1)+i) j ≤ l+1 := by
      have q := bounds (↑j.val+1) (by omega) (by omega)
      have := readout j
      omega
    obtain ⟨j,a',b',hit⟩ := found
    let ind : Fin m := ⟨j.toNat-1,by omega⟩
    have eq : (ind.val:Int)+1=j := by change ((j.toNat-1:Nat):Int)+1=j;omega
    have here := readout ind
    rw [eq,hit] at here
    rw [step,binary hm ran ⟨ind,by omega⟩]
    omega

#print axioms Window.reads
#print axioms Window.produce
end UnitCase
