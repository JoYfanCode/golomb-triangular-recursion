import Limit.RungStrip
import Limit.Reserve

/-! The two readings at every branch. The translation B cancels out
    of the major error term, so it only has to stay bounded. -/
noncomputable section
namespace Crossover.Quartic
open Boundary Cross Real
set_option Elab.async false
set_option maxHeartbeats 3200000
variable {d B s t y z : ℝ} {m n i : ℕ} {F : Op m}

def Tight (d B s y : ℝ) : Prop := |y-(s+B)| ≤ err d s

structure Frame (d B : ℝ) (m : ℕ) : Prop where
  pos : 0<d
  tiny : d≤1/1000000
  lags : d*m≤1
  lo : 0≤B
  hi : B≤1/16

namespace Frame
variable (f : Frame d B m)
include f

theorem clip (base : 1/256≤s) (cap : d*s≤1/1000000000000)
    (earlier : t≤s) (close : s-t≤d^2) (lag : Tight d B t y) :
    1/512≤s-d*y ∧ s-d*y<s ∧
    ∀ z, Tight d B (s-d*y) z →
      s+B-err d s ≤ (1+d)*z ∧ (1+d)*z+d^2 ≤ s+B+err d s := by
  have p := f.pos
  have tiny := f.tiny
  have size := (err_size p (by linarith : 1/512≤s) cap).2.1
  have ts : a0≤t := by unfold a0; linarith [mul_self_le_mul_self p.le tiny]
  have e := err_mono p ts earlier
  have l := abs_le.mp lag
  have yl : s-d^2-err d s ≤ y := by linarith [f.lo]
  have yh : y≤s+1/16+err d s := by linarith [f.hi]
  obtain ⟨a,b,c⟩ := reserve p tiny base cap yl yh
  refine ⟨a,b,?_⟩
  intro z h
  have g := abs_le.mp h
  have old := mul_le_mul_of_nonneg_left g.1 (show 0≤1+d by positivity)
  have later := mul_le_mul_of_nonneg_left g.2 (show 0≤1+d by positivity)
  have h1 := mul_le_mul_of_nonneg_left (show y ≤ s+B+err d s by linarith) p.le
  have h2 := mul_le_mul_of_nonneg_left (show s+B-d^2-err d s ≤ y by linarith) p.le
  have h3 := mul_le_mul_of_nonneg_left (show y≤2*s+3 by linarith) (sq_nonneg d)
  have h4 := mul_le_mul_of_nonneg_left (show d+1≤2*s+3+y by
    have := mul_self_le_mul_self p.le tiny
    linarith) (sq_nonneg d)
  constructor
  · linarith only [c,old,h1,h3]
  · linarith only [c,later,h2,h4]

theorem lag_time (base : 1/256 ≤ τ d n) (j : Fin m) :
    m<n ∧ n-(j.val+1)<n ∧ 1/512≤τ d (n-(j.val+1)) ∧
    τ d (n-(j.val+1))≤τ d n ∧ τ d n-τ d (n-(j.val+1))≤d^2 := by
  have p := f.pos
  have tiny := f.tiny
  have small : τ d m≤d^2 := by
    unfold τ
    linarith [mul_le_mul_of_nonneg_left f.lags (sq_nonneg d)]
  have mn : m<n := by
    apply Nat.lt_of_not_ge
    intro bad
    linarith [τ_mono p bad,mul_self_le_mul_self p.le tiny]
  have l := τ_mono p (show j.val+1≤m by omega)
  have b : τ d n-τ d (n-(j.val+1)) ≤ d^2 := by
    unfold τ at *
    rw [Nat.cast_sub (by omega : j.val+1≤n)]
    linarith
  exact ⟨mn,by omega,by linarith [mul_self_le_mul_self p.le tiny],
    τ_mono p (Nat.sub_le _ _),b⟩

theorem read (base : 1/256≤τ d n) (cap : d*τ d n ≤ 1/1000000000000)
    (ih : ∀ i, i<n → 1/512≤τ d i → Tight d B (τ d i) (Y d (seq F i))) (j : Fin m) :
    (1 ≤ address (seq F) n j ∧ address (seq F) n j < n) ∧
    τ d n+B-err d (τ d n) ≤ (1+d)*Y d (row m (seq F) n j) ∧
    (1+d)*Y d (row m (seq F) n j)+d^2 ≤ τ d n+B+err d (τ d n) := by
  obtain ⟨_,i1,i2,i3,i4⟩ := f.lag_time base j
  obtain ⟨a,b,c⟩ := f.clip base cap i3 i4 (ih _ i1 i2)
  let lag := seq F (n-(j.val+1))
  have p := f.pos
  have lower : 1/512≤τ d n-d*Y d lag := a
  have lt : lag<n := by
    have u : d^3*(lag:ℝ)<d^3*n := by
      unfold τ Y at lower
      linarith
    have := lt_of_mul_lt_mul_left u (by positivity)
    exact_mod_cast this
  have lp : 1≤lag := seq_pos _ _
  have addr : address (seq F) n j = n-lag := rfl
  have eq : τ d (address (seq F) n j) = τ d n-d*Y d lag := by
    rw [addr]
    unfold τ Y
    rw [Nat.cast_sub lt.le]
    ring
  have l : address (seq F) n j<n := by omega
  have prev := ih _ l (by rw [eq]; exact lower)
  rw [eq] at prev
  exact ⟨⟨by omega,l⟩,c _ prev⟩

end Frame

theorem pinch {x : Vec m} (hm : 1≤m) (dp : 0<d) (gate : Gate d F) (p : ∀ i, 1≤x i) :
    ∃ i j : Fin m, (1+d)*Y d (x i) ≤ Y d (F x+1) ∧
      Y d (F x+1) ≤ (1+d)*Y d (x j)+d^2 := by
  obtain ⟨i,l⟩ := min_index hm x
  obtain ⟨j,_,r⟩ := Finset.exists_max_image Finset.univ x
    ⟨back hm,Finset.mem_univ _⟩
  obtain ⟨hl,hu⟩ := gate.pinched x (x i) (x j) (p i) (fun k => ⟨l k,r k (Finset.mem_univ _)⟩)
  have bot : (1+d)*(x i:ℝ) ≤ ((F x+1:ℕ):ℝ) := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hl
    unfold step fl at h
    push_cast at h ⊢
    linarith [Nat.lt_floor_add_one (d*(x i:ℝ))]
  have top : ((F x+1:ℕ):ℝ) ≤ (1+d)*(x j:ℝ)+1 := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hu
    unfold step fl at h
    push_cast at h ⊢
    linarith [Nat.floor_le (by positivity : 0≤d*(x j:ℝ))]
  refine ⟨i,j,?_,?_⟩
  · unfold Y;linarith [mul_le_mul_of_nonneg_left bot (sq_nonneg d)]
  · unfold Y;linarith [mul_le_mul_of_nonneg_left top (sq_nonneg d)]

theorem move (hm : 1≤m) (f : Frame d B m) (gate : Gate d F)
    (base : 1/256≤τ d n) (cap : d*τ d n ≤ 1/1000000000000)
    (ih : ∀ i, i<n → 1/512≤τ d i → Tight d B (τ d i) (Y d (seq F i))) :
    (∀ j : Fin m, 1≤address (seq F) n j ∧ address (seq F) n j<n) ∧
    Tight d B (τ d n) (Y d (seq F n)) := by
  have mn := (f.lag_time base (back hm)).1
  have all := f.read base cap (F:=F) ih
  obtain ⟨i,j,l,u⟩ := pinch hm f.pos gate (x:=row m (seq F) n) (fun _ => seq_pos _ _)
  refine ⟨fun j => (all j).1,?_⟩
  rw [seq_update n mn]
  exact abs_le.mpr ⟨by linarith [(all i).2.1],by linarith [(all j).2.2]⟩

#print axioms Frame.clip
#print axioms Frame.read
#print axioms move
end Crossover.Quartic
