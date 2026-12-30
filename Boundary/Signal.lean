import Boundary.Core

/-!
A code of period 16. The symbol 16 is a wildcard. The remaining
symbols prescribe the residue of the delay at a helper position.
The 16 cells inspected here use delays 82 through 97.
-/
namespace Boundary
namespace Signal
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev Input := Vec 178
abbrev Cell := Fin 16
def tag (p : Nat) := ([16,16,16,16,1,1,0,1,4,0,8,4,1,8,12,12][p]?).getD 16
def slot (i : Cell) : Fin 178 := ⟨81+i.val,by omega⟩
def col (x : Input) (i : Cell) := x (slot i)
def lagPhase (p : Nat) (i : Cell) := (p+112-(82+i.val))%16
def hitPhase (p : Nat) (i : Cell) := (p+16-tag (lagPhase p i))%16
def mark (p : Nat) (i : Cell) :=
  if 4≤lagPhase p i then hitPhase p i % 2 else 2

def Fits (x : Input) (p : Nat) :=
  p<16 ∧ ∀ i j : Cell, mark p i=0 → mark p j=1 → col x j < col x i

local instance (P : Cell → Prop) [DecidablePred P] : Decidable (∃ i : Cell, P i) :=
  if e : ∀ i : Cell, ¬ P i then isFalse (fun ⟨i,h⟩ => e i h)
  else isTrue (Classical.byContradiction (fun z => e (fun i h => z ⟨i,h⟩)))

theorem alphabet : ∀ p : Cell, 4≤p.val → tag p.val < 16 := by decide +kernel

theorem separates : ∀ p q : Cell, p.val ≠ q.val →
    ∃ i : Cell, mark p.val i=0 ∧ mark q.val i=1 := by decide +kernel

theorem supports : ∀ p : Cell, ∃ i : Cell,
    4≤lagPhase p.val i ∧ (lagPhase p.val i)%2 ≠ p.val%2 ∧
    hitPhase p.val i<4 ∧ mark p.val i=p.val%2 := by decide +kernel

theorem colors : ∀ p : Cell, (∃ i : Cell, mark p.val i=0) ∧
    (∃ i : Cell, mark p.val i=1) := by decide +kernel

theorem Fits.unique {x : Input} {p q : Nat} (h : Fits x p) (e : Fits x q) : p=q := by
  by_cases b : p=q
  · exact b
  obtain ⟨i,u,v⟩ := separates ⟨p,h.1⟩ ⟨q,e.1⟩ b
  obtain ⟨j,r,s⟩ := separates ⟨q,e.1⟩ ⟨p,h.1⟩ (Ne.symm b)
  exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (h.2 i j u s)) (e.2 j i r v))

def endCell : Fin 178 := ⟨177, by decide⟩
def Suffix (x : Input) (r : Nat) :=
  1≤r ∧ r≤178 ∧ (∀ j : Fin 178, r≤j.val+1 → x j=x endCell) ∧
  (2≤r → ∃ j : Fin 178, j.val+2=r ∧ x j≠x endCell)

theorem Suffix.unique {x : Input} {r s : Nat} (h : Suffix x r) (g : Suffix x s) : r=s := by
  by_cases small : r<s
  · obtain ⟨j,w,z⟩ := g.2.2.2 (by have := h.1;omega)
    exact False.elim (z (h.2.2.1 j (by omega)))
  by_cases big : s<r
  · obtain ⟨j,w,z⟩ := h.2.2.2 (by have := g.1;omega)
    exact False.elim (z (g.2.2.1 j (by omega)))
  omega

open Classical in
noncomputable def decode (x : Input) :=
  if h : ∃ p, Fits x p then h.choose else
  if e : ∃ r, Suffix x r then
    (if e.choose < 81 then 16 else e.choose % 16)
  else 16

theorem correct {x : Input} {p : Nat} (f : Fits x p) : decode x=p := by
  have b : ∃ p, Fits x p := ⟨p,f⟩
  rw [decode,dif_pos b]
  exact b.choose_spec.unique f

theorem opening {x : Input} {r : Nat} (s : Suffix x r)
    (test : ∀ p, Fits x p → 81≤r ∧ p=r%16) :
    decode x=(if r<81 then 16 else r%16) := by
  by_cases b : ∃ p, Fits x p
  · obtain ⟨p,h⟩ := b
    have := test p h
    rw [correct h, if_neg (by omega)]
    exact this.2
  have e : ∃ r, Suffix x r := ⟨r,s⟩
  rw [decode,dif_neg b,dif_pos e,e.choose_spec.unique s]

#print axioms separates
#print axioms supports
#print axioms correct
#print axioms opening
end Signal
end Boundary
