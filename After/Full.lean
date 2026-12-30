import After.Opening

/-! Exact values and all non-exceptional input rows on the second strip.
A cap is imposed on the old row. The theorem includes the entire next row. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {f : Nat → Nat}

def beginRow (m q : Nat) : Nat → Nat
 | 0 => center m q
 | k+1 => beginRow m q k+width q k

def prev (k : Nat) := if k=0 then 1 else 2

def Ready (m q k : Nat) (f : Nat → Nat) :=
   Finished (arith m f) (beginRow m q k) (width q k) (extent f m q k) (extra f m q k) ∧
   seq (arith m f) (beginRow m q k-1)+prev k=width q k

theorem next_w (q k : Nat) : width q (k+1)=width q k+2 := by unfold width;omega

theorem places (g : Range m q f) (k : Nat) :
    2≤beginRow m q k ∧ 2*extent f m q (k+1)+m+2≤width q k := by
  have b := g.many
  have lo := g.gap
  have x := (limits g k).1
  constructor
  · clear x
    induction k with
    | zero => rw [beginRow];unfold center;omega
    | succ k ih => rw [beginRow];omega
  unfold width;omega

theorem schedule (g : Range m q f) (cap : f (width q k*m)<2*m) :
    Plan (arith m f) (width q k) (extent f m q k) (extra f m q k)
      (extent f m q (k+1)) (extra f m q (k+1)) (prev k) := by
  cases k with
  | zero => exact first_plan g cap
  | succ k => exact later_plan g cap

theorem advance_ready (g : Range m q f) (cap : f (width q k*m)<2*m)
    (b : Ready m q k f) : Ready m q (k+1) f := by
  have p := schedule g cap
  have h := places g k
  have hm := g.many
  unfold Ready
  rw [beginRow,next_w]
  refine ⟨extend (by omega) p h.2 h.1 b.2 b.1,?_⟩
  have d := p.growing
  have e := b.1.band (width q k-1) (by omega)
  rw [dent_end (by omega),show beginRow m q k+(width q k-1)=
    beginRow m q k+width q k-1 by omega] at e
  rw [prev,if_neg (by omega)]
  omega

theorem prepare (g : Range m q f) (cap : f (width q k*m)<2*m) :
    Ready m q k f := by
  induction k with
  | zero => exact initial_row g
  | succ k ih =>
    have w := next_w q k
    have low := Nat.lt_of_le_of_lt (g.mono _ _ (Nat.mul_le_mul_right m
      (by omega : width q k≤width q (k+1)))) cap
    exact advance_ready g low (ih low)

def stop (m q k : Nat) := beginRow m q (k+1)+width q (k+1)-1

def RegularOffset (l r : Nat) :=
  r≠2*l+1 ∧ r≠2*l+2 ∧ r≠2*l+3

def Predicted (m q k : Nat) (f a : Nat → Nat) :=
  Lines a (beginRow m q (k+1)) (width q (k+1)) (extent f m q (k+1)) (extra f m q (k+1)) ∧
  ∀ r, r<width q (k+1) → RegularOffset (extent f m q k) r →
  ∀ j : Fin m, row m a (beginRow m q (k+1)+r) j+2=a (beginRow m q (k+1)+r)

theorem prediction (g : Range m q f) (cap : f (width q k*m)<2*m) :
    LegalTo (arith m f) (seq (arith m f)) (stop m q k) ∧
    Predicted m q k f (seq (arith m f)) := by
  have b := prepare g cap
  have d := advance_ready g cap b
  refine ⟨d.1.checked,d.1.band,?_⟩
  intro r hr ok j
  have p := schedule g cap
  have h := places g k
  have hm := g.many
  rw [next_w] at hr
  have v := propagate (by omega) p h.2 h.1 b.2 b.1.band hr
  rw [beginRow]
  exact flat_inputs p.toShape v.2 v.1 ok.1 ok.2.1 ok.2.2 j

theorem all_predictions (g : Range m q f) (cap : f (width q k*m)<2*m) {a : Nat → Nat}
    (law : LegalTo (arith m f) a (stop m q k)) :
    Predicted m q k f a := by
  obtain ⟨c,b⟩ := prediction g cap
  have l := (places g k).1
  have y := g.gap
  have hm := g.many
  have d : m<beginRow m q (k+1) := by rw [beginRow];unfold width;omega
  have u := Legality.unique law c
  constructor
  · intro r hr
    rw [u _ (by omega) (by unfold stop;omega)]
    exact b.1 r hr
  intro r hr ok j
  let n := beginRow m q (k+1)+r
  have late : m<n := by unfold n;omega
  have s : n≤stop m q k := by unfold n stop;omega
  have w := law.legal n late s j
  have t := u (address a n j) w.1 (by omega)
  have e : address a n j=address (seq (arith m f)) n j := by
    unfold address
    rw [u _ (by omega) (by omega)]
  change a (address a n j)+2=a n
  rw [t,e,u n (by omega) s]
  exact b.2 r hr ok j

#print axioms advance_ready
#print axioms prediction
#print axioms all_predictions
end After
