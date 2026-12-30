import After.Costs

/-! If the front expands, the old isolated unit defect is promoted
to a pair of height units. Once expansion stops the front remains at
the same position. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {f : Nat → Nat} {t : Nat}

theorem mix_one (m l : Nat) : mix m l 2 1=m+weight m l := by
  have := weight_mono m l
  unfold mix
  rw [Nat.one_mul];omega

theorem mix_next (m l : Nat) : mix m l 1 0=weight m l := by simp [mix]

theorem on_plan (g : Range m q f) (s : q+2≤p) (cap : f (p*m)<2*m)
    (lo : f (p*m-(m+weight m l))<m+weight m l)
    (tail : Expect (arith m f) p (weight m (l+1)) h) (hh : h≤1) :
    Plan (arith m f) p l 1 (l+1) h 2 := by
  refine ⟨⟨by decide,hh,by decide,fun _ => rfl,by omega,by omega,by omega⟩,
    flat_cost g (by omega) cap,fun _ => deep_cost g s cap,?_,?_,by omega⟩
  · have u := weight_mono m l
    have a := g.many
    rw [mix_one,show dent (l+1) h (2*l+1)=2 by
      unfold dent;rw [if_neg (by omega),if_pos (by omega)]]
    have v := paid (t:=m+weight m l) g s (by omega)
    exact expect (by omega) _ (by omega) (by omega) (by omega) (by omega)
  rw [mix_next,show 2*l+3=2*(l+1)+1 by omega,dent_here]
  exact tail

theorem off_plan (g : Range m q f) (s : q+2≤p) (cap : f (p*m)<2*m)
    (old : e≤1) (full : weight m l=size m)
    (value : m+size m≤f (p*m-(m+size m))) :
    Plan (arith m f) p l e l 1 2 := by
  have a := g.many
  have w : 1≤size m ∧ size m≤m ∧ m≤2*size m := by unfold size;omega
  have low (j : Nat) (hj : j≤size m) : Expect (arith m f) p j 0 := by
    have v := g.mono (p*m-(m+size m)) (p*m-j) (by omega)
    exact big_weight g s cap (by omega) (by omega)
  refine ⟨⟨old,by decide,by decide,fun _ => rfl,by omega,by omega,fun _ => rfl⟩,
    flat_cost g (by omega) cap,fun _ => deep_cost g s cap,?_,?_,fun _ => low e (by omega)⟩
  · have b : m≤mix m l 2 e ∧ mix m l 2 e≤m+size m := by
      rcases (show e=0 ∨ e=1 by omega) with hz|hz
      · rw [hz,mix,full,Nat.zero_mul];omega
      rw [hz,mix_one,full];omega
    have v := g.mono (p*m-(m+size m)) (p*m-mix m l 2 e) (by omega)
    have t := g.mono (p*m-mix m l 2 e) (p*m) (by omega)
    rw [dent_here]
    apply expect (by omega) _ (by omega) (by omega)
    all_goals rw [Nat.one_mul];omega
  rw [dent_end (by omega)]
  apply low
  unfold mix
  rw [Nat.zero_mul,Nat.add_zero]
  have z : weight m (l+1)≤size m := by unfold weight size;omega
  have t := Nat.mul_le_mul_right (weight m (l+1)) old
  rw [Nat.one_mul] at t
  omega

theorem later_plan (g : Range m q f) (cap : f (width q (k+1)*m)<2*m) :
    Plan (arith m f) (width q (k+1)) (extent f m q (k+1)) (extra f m q (k+1))
      (extent f m q (k+2)) (extra f m q (k+2)) 2 := by
  have s : q+2≤width q (k+1) := by unfold width;omega
  have w := amount g k
  have a := g.many
  rw [extent,extra]
  by_cases on : extendAt f m q (k+1)
  · rw [if_pos on,if_pos on,prior_good g (by omega) on]
    apply on_plan g s cap
    · rw [w.1];exact grows g on
    · have le := weight_mono m (extent f m q (k+1)+1)
      by_cases ye : rising f m q (k+1)
      · rw [if_pos ye];apply small_weight g s le
        rw [w.2]
        exact tail_charge g ye
      rw [if_neg ye];apply big_weight g s cap le
      have l : size m≤k+1 := by
        apply Classical.byContradiction
        intro x
        have h := g.soon (k+1) (by omega)
        have g' := g.mono (width q (k+1)*m-size m)
          (width q (k+1)*m-(k+1+1)) (by omega)
        apply ye
        unfold rising test
        omega
      rw [w.2,Nat.min_eq_left (by omega)]
      exact Nat.le_of_not_gt ye
    split <;> omega
  rw [if_neg on,if_neg on,Nat.add_zero]
  apply off_plan g s cap (limits g k).2.2
  · have l : size m≤k+1 := by
      apply Classical.byContradiction
      intro w'
      exact on (early g (by omega))
    rw [w.1,Nat.min_eq_left l]
  exact Nat.le_of_not_gt on

#print axioms on_plan
#print axioms off_plan
#print axioms later_plan
end After
