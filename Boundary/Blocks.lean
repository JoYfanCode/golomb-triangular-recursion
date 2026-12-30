import Boundary.Stairs

/-!
The first occurrence of k+1 is at most k steps past the first k.
No asymptotic assumption enters this argument.
-/
namespace Boundary
variable {m : Nat} {F : Op m} {a : Nat → Nat} {s k : Nat}
set_option Elab.async false
set_option maxHeartbeats 1000000

structure Start (a : Nat → Nat) (k s : Nat) : Prop where
  pos : 1 ≤ s
  atStart : a s = k
  smaller : ∀ i, 1 ≤ i → i < s → a i < k

theorem Start.only {r : Nat} (h : Start a k s) (g : Start a k r) : s = r := by
  have x := h.atStart
  have y := g.atStart
  by_cases u : s<r
  · have := g.smaller s h.pos u;omega
  by_cases v : r<s
  · have := h.smaller r g.pos v;omega
  omega

theorem first_two (law : Solution F a) (g : Internal F) (hm : 1 ≤ m) :
    Start a 2 (m+1) := by
  refine ⟨by omega,law.second g hm,?_⟩
  intro i l u
  rw [law.initial _ l (by omega)]
  omega

theorem Start.later (h : Start a k s) (law : Solution F a) (hk : 2 ≤ k) : m < s := by
  by_cases v : s ≤ m
  · have := law.initial s h.pos v
    have := h.atStart;omega
  omega

theorem Start.prev (h : Start a k s) (slow : Slow a) (big : 2 ≤ s) : a (s-1) = k-1 := by
  have f := (slow (s-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega),h.atStart] at f
  have := h.smaller (s-1) (by omega) (by omega)
  omega

theorem least (P : Nat → Prop) {n : Nat} (h : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j<i → ¬P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : ∃ j, j<n ∧ P j
    · obtain ⟨j,l,p⟩ := v
      obtain ⟨i,u,q,w⟩ := ih _ l p
      exact ⟨i,by omega,q,w⟩
    exact ⟨n,by omega,h,fun j l p => v ⟨j,l,p⟩⟩

theorem Start.next (h : Start a k s) (law : Solution F a) (g : Internal F)
    (slow : Slow a) (hk : 2 ≤ k) :
    ∃ r, Start a (k+1) r ∧ s<r ∧ r≤s+k := by
  have pos := h.pos
  have time := h.later law hk
  have height := h.atStart
  have top : k < a (s+k) := by
    by_cases hi : k < a (s+k)
    · exact hi
    have rowk (j : Fin m) : k ≤ row m a (s+k) j ∧ row m a (s+k) j ≤ k := by
      have l := (slow.compare (u:=s+k-(j.val+1)) (v:=s+k) (by omega) (by omega)).1
      have u := law.legal (s+k) (by omega) j
      have z := (slow.compare (u:=s) (v:=address a (s+k) j) pos (by unfold address;omega)).1
      have w := (slow.compare u.1 (Nat.le_of_lt u.2)).1
      unfold row
      omega
    have := (g _ _ _ (by omega) rowk).1
    rw [law.update (s+k) (by omega)]
    omega
  obtain ⟨r,u,⟨l,v⟩,e⟩ := least (fun i => 1 ≤ i ∧ k < a i) (n:=s+k) ⟨by omega,top⟩
  have late : s < r := by
    by_cases t : r≤s
    · have := (slow.compare l t).1;omega
    omega
  have vv (i : Nat) (a1 : 1≤i) (a2 : i<r) : a i ≤ k :=
    Nat.le_of_not_gt (fun b => e i a2 ⟨a1,b⟩)
  have := vv (r-1) (by omega) (by omega)
  have q := (slow (r-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega)] at q
  exact ⟨r,⟨l,by omega,fun i a1 a2 => Nat.lt_succ_of_le (vv i a1 a2)⟩,late,u⟩

open Classical in
noncomputable def first (a : Nat → Nat) (k : Nat) : Nat :=
  if p : ∃ s, Start a k s then p.choose else 0

theorem Start.identify (h : Start a k s) : first a k = s := by
  have y : ∃ t, Start a k t := ⟨s,h⟩
  rw [first,dif_pos y]
  exact (Classical.choose_spec y).only h

structure Regular (m : Nat) (a : Nat → Nat) : Prop where
  positive : 1 ≤ m
  smooth : Slow a
  starts : ∀ k, 2≤k → Start a k (first a k)
  two : first a 2 = m+1
  widths : ∀ k, 2≤k → first a k < first a (k+1) ∧ first a (k+1) ≤ first a k+k

theorem regular_of_slow (hm : 1 ≤ m) (law : Solution F a) (g : Internal F)
    (slow : Slow a) : Regular m a := by
  have two := first_two law g hm
  have all (i : Nat) (l : 2≤i) : Start a i (first a i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases small : i+1=2
      · rw [small,two.identify]
        exact two
      obtain ⟨r,H,_⟩ := (ih (by omega)).next law g slow (by omega)
      rw [H.identify]
      exact H
  refine ⟨hm,slow,all,two.identify,?_⟩
  intro i l
  obtain ⟨r,h,u,v⟩ := (all _ l).next law g slow l
  rw [h.identify]
  exact ⟨u,v⟩

theorem regular (hm : 1≤m) (law : Solution F a) (g : Internal F) (mono : Isotone F) :
    Regular m a := regular_of_slow hm law g (stairs law g mono)

theorem Regular.interval (h : Regular m a) (hk : 2≤k) {n : Nat} (hn : 1≤n) :
    a n = k ↔ first a k ≤ n ∧ n < first a (k+1) := by
  have x := h.starts k hk
  have y := h.starts (k+1) (by omega)
  constructor
  · intro e
    by_cases small : n<first a k
    · have := x.smaller n hn small;omega
    by_cases big : first a (k+1) ≤ n
    · have := (h.smooth.compare y.pos big).1
      have := y.atStart;omega
    omega
  rintro ⟨l,u⟩
  have := (h.smooth.compare x.pos l).1
  have := x.atStart
  have := y.smaller n hn u
  omega

#print axioms regular
#print axioms Regular.interval
end Boundary
