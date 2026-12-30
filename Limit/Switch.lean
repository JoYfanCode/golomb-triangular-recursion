import Limit.Post
import After.Teeth

/-! A closed formula for the length of the alternating part.
The equality cases in the two threshold tests are different. -/
noncomputable section
namespace Crossover.Post
open Boundary Cross After
set_option Elab.async false
set_option maxHeartbeats 2600000
variable {m q k : ℕ} {d : ℝ}

/-- Location of the switch, measured in rows after the critical block. -/
def cut (m q : ℕ) (d : ℝ) :=
  ((1+d)*((m:ℝ)+After.size m)-d*q*m)/(2*d*m)

def limitRows (m q : ℕ) (d : ℝ) : ℕ := ⌈cut m q d⌉₊-1

theorem room (g : After.Range m q (fl d)) (k : ℕ) :
    m+After.size m≤width q k*m := by
  have b := g.many
  have w := g.gap
  have t := Nat.mul_le_mul_right m (by unfold width;omega : 2≤width q k)
  unfold After.size;omega

theorem open_iff (g : After.Range m q (fl d)) (dp : 0<d) (k : ℕ) :
    extendAt (fl d) m q k ↔ (k:ℝ)<cut m q d := by
  have p := g.many
  unfold extendAt test cut
  rw [less dp,Nat.cast_sub (room g k),lt_div_iff₀ (by positivity)]
  unfold width
  push_cast
  constructor <;> intro t <;> linarith

theorem rise_iff (g : After.Range m q (fl d)) (dp : 0<d) (k : ℕ) :
    rising (fl d) m q k ↔ (k:ℝ)+1/2<cut m q d := by
  have p := g.many
  have u := room g k
  unfold rising test cut
  rw [less dp,Nat.cast_sub (by omega : After.size m≤width q k*m),lt_div_iff₀ (by positivity)]
  unfold width
  push_cast
  constructor <;> intro t <;> linarith

theorem right (g : After.Range m q (fl d)) (dp : 0<d) : 1/2<cut m q d := by
  have hm := g.many
  have s : 0<After.size m := by unfold After.size;omega
  have t := (g.soon 0 s).2
  have v := g.mono (width q 0*m-After.size m) (width q 0*m-(0+1)) (by omega)
  have h : rising (fl d) m q 0 := by unfold rising test;omega
  simpa using (rise_iff g dp 0).1 h

theorem pilot (g : After.Range m q (fl d)) (dp : 0<d) :
    (limitRows m q d:ℝ)<cut m q d ∧ cut m q d≤(limitRows m q d:ℝ)+1 := by
  have p : 0<cut m q d := by linarith [right g dp]
  have c : 0<⌈cut m q d⌉₊ := Nat.ceil_pos.mpr p
  have v : limitRows m q d+1=⌈cut m q d⌉₊ := by unfold limitRows;omega
  constructor
  · rw [← Nat.lt_ceil];omega
  rw [← Nat.cast_add_one,v]
  exact Nat.le_ceil _

theorem explicit_length (g : After.Range m q (fl d)) (dp : 0<d) (k : ℕ) :
    extent (fl d) m q (k+1)=min k (limitRows m q d) := by
  have t := pilot g dp
  induction k with
  | zero => simp [extent]
  | succ k ih =>
    rw [extent,ih]
    by_cases h : extendAt (fl d) m q (k+1)
    · rw [if_pos h]
      have r : ((k+1:ℕ):ℝ)<(limitRows m q d:ℝ)+1 :=
        lt_of_lt_of_le ((open_iff g dp _).1 h) t.2
      have l : k+1<limitRows m q d+1 := by exact_mod_cast r
      omega
    rw [if_neg h]
    have r : (limitRows m q d:ℝ)<((k+1:ℕ):ℝ) :=
      t.1.trans_le (le_of_not_gt (fun b => h ((open_iff g dp _).2 b)))
    have l : limitRows m q d<k+1 := by exact_mod_cast r
    omega

theorem unit_iff (g : After.Range m q (fl d)) (dp : 0<d) (k : ℕ) :
    extra (fl d) m q (k+1)=0 ↔
      (k:ℝ)<cut m q d ∧ cut m q d≤(k:ℝ)+1/2 := by
  cases k with
  | zero =>
    have u := right g dp
    rw [extra,Nat.cast_zero,zero_add]
    exact ⟨fun h => by contradiction,fun h => (not_le.mpr u h.2).elim⟩
  | succ k =>
    rw [extra,← open_iff g dp,← not_lt,← rise_iff g dp]
    split <;> simp_all

#print axioms explicit_length
#print axioms unit_iff
end Crossover.Post
