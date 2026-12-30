import After.Plans
import Boundary.Probe
import Boundary.Realize

/-! Initial row, including the last entry of the preceding row.
The comparison with the clipped operator requires only the exact
finite probe tests, without a large-size condition on q. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {f : Nat → Nat} {a : Nat → Nat}

def center (m q : Nat) := m+Offsets.tri q

theorem prefix_count (m i : Nat) :
    total (fun j : Fin m => if j.val<i then 1 else 0)=min m i := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [last_sum (fun j => if j<i then 1 else 0),ih]
    split <;> omega

theorem probe_count (hi : i<m) :
    total (probe m i)+i=(i+1)*m := by
  have b := combine (p:=i+1) (x:=probe m i)
    (y:=fun j => if j.val<i then 1 else 0)
    (by intro j;simp only [probe];split <;> omega)
  rw [prefix_count,Nat.min_eq_right (by omega)] at b
  exact b

theorem low_mean (hm : 1≤m) {x : Vec m} (h : ∀ j, l≤x j) :
    l≤arith m f x := by
  have v := total_le (x:=fun _ => l) h
  rw [total_const] at v
  exact (Nat.le_div_iff_mul_le hm).2 (by omega)

theorem clip_in (hm : 1≤m) : Internal (clipped hm (arith m f)) := by
  intro x l u _ h
  have v := low_mean (f:=f) hm (l:=l) (x:=x) (fun j => (h j).1)
  have := h (back hm)
  unfold clipped
  omega

theorem clip_ord (hm : 1≤m) (g : Range m q f) :
    Isotone (clipped hm (arith m f)) := by
  apply ordered
  intro x y _ _ h
  exact divmono (Nat.add_le_add (total_le h) (g.mono _ _ (total_le h)))

theorem clip_stairs (hm : 1≤m) (g : Range m q f) :
    Standard (seq (clipped hm (arith m f))) m := by
  apply (standard_iff hm (canonical (clip_in hm)) (clip_in hm) (clip_ord hm g)).2
  intro i lo hi
  have low : i≤clipped hm (arith m f) (probe m i) :=
    (clip_in hm _ i (i+1) lo (fun j => by unfold probe;split <;> omega)).1
  have h := probe_count hi
  have t := g.critical i lo hi
  rw [← show total (probe m i)=(i+1)*m-i by omega] at t
  have v : arith m f (probe m i)<i+1 :=
    (Nat.div_lt_iff_lt_mul hm).2 (by omega)
  unfold clipped at *
  omega

theorem critical_row (h : Standard a m) (q2 : 2≤q) (m1 : 1≤m) :
    Lines a (center m q) q 0 0 := by
  intro r hr
  have w := Offsets.double_tri q
  have e : q*(q+1)=q*(q-1)+2*q := by
    have := Nat.mul_succ q (q-1)
    rw [show (q-1).succ=q by omega] at this
    rw [Nat.mul_succ];omega
  have x : a (center m q+r)=q := by
    apply (h _ _ q2 (by unfold center;omega)).2
    unfold center;omega
  rw [x]
  unfold dent
  split <;> simp

theorem before (h : Standard a m) (slow : Slow a) (q2 : 2≤q) (m2 : 2≤m) :
    a (center m q-1)+1=q := by
  have w := Offsets.double_tri q
  have c := critical_row h q2 (by omega) 0 (by omega)
  rw [dent_even (by decide),Nat.add_zero,Nat.add_zero] at c
  have d := slow (center m q-1) (by unfold center;omega)
  rw [show center m q-1+1=center m q by unfold center;omega] at d
  have k := (h q (center m q-1) q2 (by unfold center;omega)).1
  apply Classical.byContradiction
  intro bad
  have e := k (by omega)
  unfold center at *
  omega

theorem old_read (g : Range m q f) (law : Solution F a) (h : Standard a m)
    (slow : Slow a) {n : Nat} (late : m<n) (upper : n<center m q+q) (j : Fin m) :
    a (address a n j)<q := by
  have hm := g.many
  have lo := g.gap
  have b := before h slow (by omega : 2≤q) hm
  have w := law.legal n late j
  have x := j.isLt
  have ad : address a n j≤center m q-1 := by
    by_cases small : n-(j.val+1)<center m q
    · have v := slow.compare (u:=n-(j.val+1)) (v:=center m q-1) (by omega) (by omega)
      unfold address
      omega
    have c := critical_row h (by omega : 2≤q) (by omega) (n-(j.val+1)-center m q) (by omega)
    rw [show center m q+(n-(j.val+1)-center m q)=n-(j.val+1) by omega] at c
    have y (i : Nat) : dent 0 0 i=0 := by unfold dent;simp
    rw [y] at c
    unfold address
    omega
  have := slow.compare w.1 ad
  omega

theorem clip_equal (hm : 1≤m) (g : Range m q f)
    {x : Vec m} (ord : Ordered x) (hi : x (back hm)<q) :
    arith m f x=clipped hm (arith m f) x := by
  have b := total_le (x:=x) (y:=fun _ => x (back hm))
    (fun j => ord.2 _ _ (by unfold back;dsimp;omega))
  rw [total_const] at b
  have v := g.mono _ _ (Nat.le_trans b (Nat.mul_le_mul_right m (by omega : x (back hm)≤q-1)))
  have d := g.base
  have val : arith m f x<x (back hm)+1 := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    rw [Nat.succ_mul]
    omega
  exact (Nat.min_eq_left (by omega)).symm

#print axioms clip_stairs
#print axioms old_read
#print axioms clip_equal
end After
