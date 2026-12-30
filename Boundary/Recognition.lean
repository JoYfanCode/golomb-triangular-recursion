import Boundary.Dichotomy
import Boundary.Realize

/-! A finite criterion for preserving every standard block, with no
monotonicity assumption. Only the displayed rows on a fixed reference
sequence need to be tested. -/
namespace Boundary
namespace Anchor
open Offsets
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m : Nat} {F G : Op m} {a b : Nat → Nat}

def endPoint (m : Nat) := m+tri m+m-1

theorem standard_block (hm : 1≤m) (std : Standard b m) (hk : 2≤k) :
    Block b (m+tri k) k := by
  intro i l u
  have t := double_tri k
  have p := double_tri (k+1)
  rw [tri,Nat.add_sub_cancel,Nat.mul_comm (k+1) k] at p
  apply (std k i hk (by omega)).2
  omega

theorem agree_row (law : Solution G b) (n : Nat) (l : m<n)
    (link : ∀ i, 1≤i → i<n → a i=b i) :
    row m a n = row m b n := by
  funext j
  have ok := law.legal n l j
  unfold row address
  rw [link (n-(j.val+1)) (by omega) (by omega)]
  exact link _ ok.1 ok.2

theorem reference (hm : 1≤m) (left : Solution F a) (right : Solution G b)
    (g : Internal F) (z : Internal G) (std : Standard b m) :
    Standard a m ↔
      ∀ n, m<n → n≤endPoint m → F (row m b n)+1=b n := by
  have middle (n : Nat) (l : 1≤n) (sn : Standard a m) : a n=b n := by
    by_cases small : n≤m
    · rw [left.initial _ l small,right.initial _ l small]
    have w : 2≤b n := by
      have u (j : Fin m) : 1≤row m b n j ∧ row m b n j≤n :=
        ⟨(right.bounds z _ (right.legal n (by omega) j).1).1,
          Nat.le_trans (right.bounds z _ (right.legal n (by omega) j).1).2
            (Nat.le_of_lt (right.legal n (by omega) j).2)⟩
      have := (z _ _ _ (by decide) u).1
      have := right.update n (by omega)
      omega
    exact (sn _ n w l).mpr ((std _ n w l).mp rfl)
  constructor
  · intro sn n l _
    rw [← agree_row right n l (a:=a) (fun i p _ => middle i p sn),
      ← left.update n l,middle n (by omega) sn]
  intro test
  have base : ∀ i, 1≤i → i≤endPoint m → a i=b i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro p u
      by_cases small : i≤m
      · rw [left.initial _ p small,right.initial _ p small]
      rw [left.update _ (by omega),agree_row right i (by omega)
        (a:=a) (fun j l r => ih j r l (by omega)),test i (by omega) u]
  have seed : Block a (m+tri m) m := by
    by_cases small : m=1
    · intro i l u
      have f : tri m=0 := by rw [small];decide
      exact (left.initial i (by omega) (by omega)).trans small.symm
    intro i l u
    rw [base i (by omega) (by unfold endPoint;omega)]
    exact standard_block hm std (by omega) i l u
  have all (k : Nat) (p : m≤k) : Block a (m+tri k) k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases eq : k+1=m
      · rw [eq];exact seed
      rw [tri,← Nat.add_assoc]
      exact next hm left g (by omega) (by omega) (ih (by omega))
  intro k n p l
  have eq : a n=b n := by
    by_cases short : n≤endPoint m
    · exact base n l short
    have link (i : Nat) (x : 2≤i) (v : m≤i) (low : m+tri i≤n) (high : n<m+tri (i+1)) :
        a n=b n := by
      rw [tri,← Nat.add_assoc] at high
      exact (all i v n low high).trans (standard_block hm std x n low high).symm
    have upper : n<m+tri (n+1) := by rw [tri];omega
    obtain ⟨i,_,w,e⟩ := least (fun i => n<m+tri i) upper
    cases i with
    | zero => rw [tri] at w;unfold endPoint at short;omega
    | succ i =>
      have lower := e i (by omega)
      have late : m<i := by
        by_cases small : i≤m
        · have step := Nat.mul_le_mul (Nat.succ_le_succ small) small
          change (i+1)*i ≤ (m+1)*m at step
          have a1 := double_tri (i+1)
          have a2 := double_tri (m+1)
          rw [Nat.add_sub_cancel] at a1 a2
          rw [tri] at a2
          unfold endPoint at short
          omega
        omega
      exact link i (by omega) (by omega) (by omega) w
  rw [eq]
  exact std k n p l

def model (hm : 1≤m) : Op m := fun x => x (head hm)

theorem decide_blocks (hm : 1≤m) (law : Solution F a) (g : Internal F) :
    Standard a m ↔ ∀ n, m<n → n≤endPoint m →
      F (row m (seq (model hm)) n)+1=seq (model hm) n := by
  have h : Internal (model hm) := fun _ _ _ _ w => w _
  have s : Isotone (model hm) := fun _ _ _ _ w => w _
  have b := canonical h
  apply reference hm law b g h
  apply (standard_iff hm b h s).mpr
  intro p l _
  unfold model head probe
  dsimp
  rw [if_pos (show 0<p by omega)]

#print axioms reference
#print axioms decide_blocks
end Anchor
end Boundary
