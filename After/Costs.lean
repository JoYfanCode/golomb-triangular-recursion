import After.Tests
/-! An exact decision on each side of the two thresholds, including
the possibility that there is no intervening unit defect. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {f : Nat → Nat} {t : Nat}

theorem paid (g : Range m q f) (s : q+2≤p) (u : t≤2*m) :
    m≤f (p*m-t) := by
  have v := Nat.mul_le_mul_right m s
  rw [Nat.add_mul] at v
  exact Nat.le_trans g.reached (g.mono _ _ (by omega))

theorem flat_cost (g : Range m q f) (s : q≤p) (cap : f (p*m)<2*m) :
    Expect (arith m f) p 0 0 := by
  have a := g.many
  have b := g.gap
  apply expect (by omega) _ (by omega) (by omega)
  · have := Nat.le_trans g.reached (g.mono _ _ (Nat.mul_le_mul_right m s))
    rw [Nat.zero_mul,Nat.sub_zero];omega
  rw [Nat.zero_mul,Nat.sub_zero];omega

theorem deep_cost (g : Range m q f) (s : q+2≤p) (cap : f (p*m)<2*m) :
    Expect (arith m f) p (2*m) 2 := by
  have a := g.many
  have b := g.gap
  apply expect (by omega) _ (by omega) (by omega)
  · have := paid (t:=2*m) g s (by omega)
    omega
  have := g.mono (p*m-2*m) (p*m) (by omega)
  omega

theorem first_plan (g : Range m q f) (cap : f (q*m)<2*m) :
    Plan (arith m f) q 0 0 0 1 1 := by
  have a := g.many
  have b := g.gap
  have s : weight m 0=1 := by unfold weight;omega
  have r := flat_cost g (Nat.le_refl q) cap
  refine ⟨⟨by decide,by decide,by decide,by omega,by decide,by decide,by decide⟩,
    r,by omega,?_,?_,fun _ => r⟩
  · rw [show mix m 0 1 0=1 by simp [mix,s],show dent 0 1 (2*0+1)=1 by decide]
    apply expect (by omega) _ (by omega) (by omega)
    · have z := g.positive
      rw [Nat.one_mul];omega
    have h := g.soon 0 (by unfold size;omega)
    simp only [width,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at h
    have w : f (q*m-1)<m+1 := h.2
    rw [Nat.one_mul];omega
  rw [show mix m (0+1) 0 0=0 by simp [mix],show dent 0 1 (2*0+3)=0 by decide]
  exact r

theorem amount (g : Range m q f) (i : Nat) :
    weight m (extent f m q (i+1))=min (size m) (i+1) ∧
    weight m (extent f m q (i+1)+1)=min (size m) (i+2) := by
  have t := limits g i
  unfold weight size at *
  omega

theorem grows (g : Range m q f) (step : extendAt f m q (k+1)) :
    f (width q (k+1)*m-(m+min (size m) (k+1))) < m+min (size m) (k+1) := by
  by_cases sm : k+1<size m
  · rw [Nat.min_eq_right (by omega)]
    exact (g.soon _ sm).1
  rw [Nat.min_eq_left (by omega)]
  exact step

theorem tail_charge (g : Range m q f) (step : rising f m q (k+1)) :
    f (width q (k+1)*m-min (size m) (k+2))<m+min (size m) (k+2) := by
  by_cases sm : k+1<size m
  · rw [Nat.min_eq_right (by omega)]
    exact (g.soon _ sm).2
  rw [Nat.min_eq_left (by omega)]
  exact step

theorem small_weight (g : Range m q f) (s : q+2≤p)
    (lt : t≤m) (l : f (p*m-t)<m+t) :
    Expect (arith m f) p t 1 := by
  have a := g.many
  have b := g.gap
  have := paid g s (t:=t) (by omega)
  apply expect (by omega) _ (by omega) (by omega)
  all_goals rw [Nat.one_mul];omega

theorem big_weight (g : Range m q f) (s : q+2≤p)
    (cap : f (p*m)<2*m) (_lt : t≤m) (l : m+t≤f (p*m-t)) :
    Expect (arith m f) p t 0 := by
  have a := g.many
  have b := g.gap
  have := g.mono (p*m-t) (p*m) (by omega)
  apply expect (by omega) _ (by omega) (by omega)
  all_goals rw [Nat.zero_mul];omega

#print axioms first_plan
#print axioms amount
#print axioms grows
#print axioms tail_charge
end After
