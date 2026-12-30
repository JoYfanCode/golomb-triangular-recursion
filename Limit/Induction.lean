import Limit.Sample
import Limit.Audit

/-!
Packages the real estimates into a strong induction for the actual
recurrence. In the late part of the proof every needed earlier address
is proved valid before its estimate is used.
-/
noncomputable section
namespace Crossover
namespace Late
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {m n : ℕ} {d μ t x y b u : ℝ}

structure Setup (m : ℕ) (d μ : ℝ) : Prop where
  lags : 1≤m
  pos : 0<d
  small : d≤μ
  delay : d*m≤1
  slow : 64*(1:ℝ)*d≤1
  start : d≤radius m 512
  cost : Crossover.cost 512*d ≤ μ

variable {F : Op m}

def Checked (F : Op m) (d μ : ℝ) (i : ℕ) :=
  seq F i ≤ i ∧ Band d μ (d^2*i) (d*seq F i)

theorem early (gate : Gate d F) (s : Setup m d μ) (p : 1≤n) (l : d^2*n≤512) :
    Checked F d μ n := by
  have dp := s.pos
  have u := uniform_gate gate s.lags dp s.start p (by norm_num;exact l)
  have f := abs_le.mp u.2
  obtain ⟨w,z,r⟩ := fit_grid s.lags dp s.start
  have k := floored dp w.space.2.2.1 z
  have a := (Cross.advance w k.rate gate.pinched gate.monotone n p (fit_horizon dp r (B:=512) (by norm_num;exact l))).2.1
  have g : 0≤d*seq F n := by positivity
  have b := basic (dp.le.trans s.small) (d^2*n)
  have v := s.cost
  have y := mul_nonneg dp.le (branch_bounds g).1.le
  exact ⟨a,g,by linarith,by unfold raised;linarith⟩

theorem jump_cast (d : ℝ) (j : ℕ) :
    jump d (d*j) = d*((j+step (fl d) j:ℕ):ℝ) := by
  unfold jump branch step fl
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  ring

theorem lag_time (s : Setup m d μ) (h : LateTime d μ (d^2*n)) (mn : m<n)
    (j : Fin m) :
    d^2*((n-(j.val+1):ℕ):ℝ) ≤ d^2*n ∧
    d^2*n-d^2*((n-(j.val+1):ℕ):ℝ) ≤ 3*(d*(d^2*n)) := by
  rw [Nat.cast_sub (by omega : j.val+1≤n)]
  have l : d*((j.val+1:ℕ):ℝ)≤1 :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt) s.pos.le) s.delay
  have p := mul_le_mul_of_nonneg_left l s.pos.le
  have u := mul_le_mul_of_nonneg_left h.initial s.pos.le
  have := mul_nonneg (sq_nonneg d) (Nat.cast_nonneg (α:=ℝ) (j.val+1))
  constructor <;> linarith [s.pos]

theorem takeSample (s : Setup m d μ) (h : LateTime d μ (d^2*n)) (mn : m<n)
    (ih : ∀ i, 1 ≤ i → i<n → Checked F d μ i) (j : Fin m) :
    let a := row m (seq F) n j
    a ≤ n ∧ Band d μ (d^2*n) (d*((a+step (fl d) a:ℕ):ℝ)) := by
  let i := n-(j.val+1)
  have hi : 1 ≤ i := by unfold i;omega
  have lt : i<n := by unfold i;omega
  have prev := ih i hi lt
  have p : 1≤seq F i := seq_pos _ _
  let k := n-seq F i
  have q := prev.1
  have kl : 1≤k := by unfold k;omega
  have ku : k<n := by unfold k;omega
  have old := ih k kl ku
  have tm : d^2*k+d*(d*seq F i) = d^2*n := by
    unfold k
    rw [Nat.cast_sub (by omega : seq F i ≤ n)]
    ring
  have e := lag_time s h mn j
  have a := h.sample e.1 e.2 prev.2 tm old.2
  rw [jump_cast] at a
  exact ⟨old.1.trans ku.le,a⟩

theorem late (gate : Gate d F) (s : Setup m d μ) (h : LateTime d μ (d^2*n))
    (ih : ∀ i, 1 ≤ i → i<n → Checked F d μ i) : Checked F d μ n := by
  have mn : m<n := by
    by_contra! e
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr e) s.pos.le
    have a := mul_le_mul_of_nonneg_left (le_trans this s.delay) s.pos.le
    linarith [h.initial,h.space.2.2.1]
  let r := row m (seq F) n
  let a := seq F n
  let g := step (fl d)
  have dp := s.pos
  have given := takeSample s h mn ih
  obtain ⟨i,l⟩ := min_index s.lags r
  obtain ⟨j,u⟩ := max_index s.lags r (fun j => (given j).1)
  have bot : 1≤r i := seq_pos _ _
  have f := gate.pinched r (r i) (r j) bot (fun k => ⟨l k,u k⟩)
  have eq : a=F r+1 := seq_update n mn
  have b : d*((r i+g (r i):ℕ):ℝ) ≤ d*a :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold g;omega)) dp.le
  have v : d*a ≤ d*((r j+g (r j):ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold g;omega)) dp.le
  have g0 : 0≤d*a := by positivity
  have upper : clock (d*a) ≤ d^2*n+budget μ (d^2*n) :=
    le_trans (clock_mono g0 v) (given j).2.upper
  have lower : d^2*n ≤ raised d (d*a)+budget μ (d^2*n) :=
    le_trans (given i).2.lower (add_le_add (raised_mono dp (given i).2.pos b) le_rfl)
  have ans : Band d μ (d^2*n) (d*a) := ⟨g0,upper,lower⟩
  have x := (h.bounds le_rfl (by nlinarith [h.initial,dp]) ans).cap
  have vv : (a:ℝ)≤n := by
    apply le_of_mul_le_mul_left _ dp
    have := mul_le_mul_of_nonneg_left (show 3*d≤1 by linarith [h.space.2.2.1])
      (by positivity : 0≤d*n)
    linarith
  exact ⟨Nat.cast_le.mp vv,ans⟩

theorem check (gate : Gate d F) (s : Setup m d μ) (p : 1≤n) (l : 10000*μ*(d^2*n)≤1) :
    Checked F d μ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : d^2*n≤512
    · exact early gate s p b
    apply late gate s ⟨s.pos,s.small,by linarith,l⟩
    intro i lo hi
    have h0 := s.pos.le.trans s.small
    apply ih i hi lo
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hi.le) (sq_nonneg _)) (by positivity)) l

#print axioms takeSample
#print axioms check
end Late
end Crossover
