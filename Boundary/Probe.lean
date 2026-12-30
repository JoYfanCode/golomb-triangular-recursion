import Boundary.Tail

/-! A single binary tuple tests each *individual* block. No assumption
on the lengths of earlier blocks is necessary. -/
namespace Boundary
variable {m : Nat} {F : Op m} {a : Nat → Nat} {s k : Nat}
set_option Elab.async false
set_option maxHeartbeats 1000000

def probe (m p : Nat) : Vec m := fun j => if j.val < p then p else p+1

theorem probe_ordered (m p : Nat) (hp : 1≤p) : Ordered (probe m p) := by
  constructor
  · intro j;unfold probe;split <;> omega
  · intro i j ij;unfold probe;split <;> split <;> omega

theorem Regular.last (h : Regular m a) (law : Solution F a) {p : Nat} (hp : 1≤p)
    (w : first a (p+1+1) = first a (p+1)+(p+1)) :
    row m a (first a (p+1)+p) = probe m p := by
  let s := first a (p+1)
  have ss := h.starts (p+1) (by omega)
  have big : m<s := ss.later law (by omega)
  have hm := h.positive
  have eq : a (s+p) = p+1 := (h.interval (by omega) (by omega)).2 (by unfold s;omega)
  funext j
  change a (address a (s+p) j) = _
  have ok := law.legal (s+p) (by omega) j
  unfold probe
  split
  next v =>
    have u : a (s+p-(j.val+1)) = p+1 := (h.interval (by omega) (by omega)).2 (by unfold s;omega)
    unfold address
    rw [u,show s+p-(p+1) = s-1 by omega,ss.prev h.smooth (by omega)]
    omega
  next v =>
    have lag := ss.smaller (s+p-(j.val+1)) (by omega) (by unfold s;omega)
    have z := (h.smooth.compare (u:=s) (v:=address a (s+p) j) (by omega)
      (by unfold address;omega)).1
    have := (h.smooth.compare ok.1 (Nat.le_of_lt ok.2)).1
    have height : a s=p+1 := ss.atStart
    omega

/-- The test depends only on p, even if a different block was shortened earlier. -/
theorem single_test (hm : 1≤m) (law : Solution F a) (g : Internal F) (mono : Isotone F)
    {p : Nat} (hp : 1≤p) :
    first a (p+1+1) = first a (p+1)+(p+1) ↔ F (probe m p) = p := by
  have h := regular hm law g mono
  have ss := h.starts (p+1) (by omega)
  have big := ss.later law (by omega)
  have w := h.widths (p+1) (by omega)
  constructor
  · intro e
    have y := law.update (first a (p+1)+p) (by omega)
    rw [h.last law hp e] at y
    have z : a (first a (p+1)+p) = p+1 :=
      (h.interval (by omega) (by omega)).2 (by omega)
    omega
  intro test
  by_cases b : first a (p+1+1) < first a (p+1)+(p+1)
  · have tt := h.starts (p+1+1) (by omega)
    have u := tt.atStart
    have low (j : Fin m) : row m a (first a (p+1+1)) j ≤ probe m p j := by
      unfold probe
      split
      · have := ss.short law h.smooth (by omega) (Nat.le_of_lt w.1) b j (by omega)
        omega
      · have r := law.legal (first a (p+1+1)) (by omega) j
        have := tt.smaller _ r.1 r.2
        unfold row
        omega
    have sorted := row_sorted law g (n:=first a (p+1+1)) (by omega)
      (fun i l _ => h.smooth i l)
    have := mono _ _ sorted (probe_ordered m p hp) low
    have := law.update (first a (p+1+1)) (by omega)
    omega
  omega

def Standard (a : Nat → Nat) (m : Nat) : Prop :=
  ∀ k n, 2≤k → 1≤n → (a n=k ↔ 2*m+k*(k-1)≤2*n ∧ 2*n<2*m+k*(k+1))

theorem standard_iff (hm : 1≤m) (law : Solution F a) (g : Internal F) (mono : Isotone F) :
    Standard a m ↔ ∀ p, 1≤p → p<m → F (probe m p)=p := by
  have h := regular hm law g mono
  have plus (k : Nat) (lo : 2≤k) : (k+1)*((k+1)-1)=k*(k-1)+2*k := by
    have := Nat.mul_succ k (k-1)
    rw [show (k-1).succ=k by omega] at this
    rw [Nat.add_sub_cancel,Nat.succ_mul k k];omega
  have even (k : Nat) (hk : 2≤k) : ∃ t, k*(k-1)=2*t := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases small : k=1
      · subst k;exact ⟨1,rfl⟩
      obtain ⟨t,e⟩ := ih (by omega)
      exact ⟨t+k,by rw [plus _ (by omega)];omega⟩
  constructor
  · intro law' p hp _
    have formula (k : Nat) (hk : 2≤k) : 2*first a k=2*m+k*(k-1) := by
      have sk := h.starts k hk
      have u := sk.later law hk
      have v := sk.smaller (first a k-1) (by omega) (by omega)
      obtain ⟨hl,hu⟩ := (law' k (first a k) hk sk.pos).1 sk.atStart
      have bad := mt (law' k (first a k-1) hk (by omega)).2 (Nat.ne_of_lt v)
      have below : 2*(first a k-1)<2*m+k*(k-1) := by
        by_cases small : 2*m+k*(k-1) ≤ 2*(first a k-1)
        · exact False.elim (bad ⟨small,by omega⟩)
        omega
      obtain ⟨t,e⟩ := even k hk
      omega
    apply (single_test hm law g mono hp).1
    have := formula (p+1) (by omega)
    have f := formula (p+1+1) (by omega)
    rw [plus _ (by omega)] at f
    omega
  intro tests
  have formula (k : Nat) (hk : 2≤k) : 2*first a k=2*m+k*(k-1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases small : k=1
      · subst k
        change 2*first a 2=2*m+2*(2-1)
        rw [h.two];omega
      have := ih (by omega)
      have w : first a (k+1)=first a k+k := by
        by_cases big : m<k
        · exact h.full law g big
        cases k with
        | zero => omega
        | succ k => exact (single_test hm law g mono (by omega)).2 (tests k (by omega) (by omega))
      rw [plus _ (by omega)];omega
  intro k n hk hn
  have := formula k hk
  have w := formula (k+1) (by omega)
  rw [Nat.add_sub_cancel, Nat.mul_comm (k+1) k] at w
  rw [h.interval hk hn]
  omega

#print axioms single_test
#print axioms standard_iff
end Boundary
