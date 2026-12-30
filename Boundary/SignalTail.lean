import Boundary.SignalRead

/-! The two alternating square-root bounds persist forever. -/
namespace Boundary
namespace Signal
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {a : Nat → Nat} {n r : Nat}

theorem even (l : 178<r) (e : r%2=0) (w : ∀ i, Sample a r i) :
    High r (top (Row a r) 16+1) := by
  obtain ⟨i,u,v,h,f⟩ := supports ⟨r%16,by omega⟩
  dsimp only at u v h f
  have t := w i
  have z := t.phases l u
  have b := t.src.2.2.1 (by omega)
  have p := (t.post.2.1 (by rw [show dest a r i % 2 = (r%16)%2 from t.color l f (by omega)];omega)).2
    (by omega)
  have d : past r i≤r := by unfold past;omega
  have b' := high_read t.eq (by omega) p
  apply high_mono b'
  have := (includes (Row a r) 16 i i.isLt).2
  omega

theorem odd (l : 178<r) (e : r%2=1) (w : ∀ i, Sample a r i) :
    Low r (bot (Row a r) 16+1) := by
  obtain ⟨i,u,v,h,f⟩ := supports ⟨r%16,by omega⟩
  dsimp only at u v h f
  have t := w i
  have z := t.phases l u
  have b := (t.src.2.1 (by omega)).1
  have p := t.post.2.2.2 (by rw [show dest a r i % 2 = (r%16)%2 from t.color l f (by omega)];omega)
    (by omega)
  have d := large b
  have y : 4*(r+400) ≤ (delay a r i-11)*(delay a r i-11)+388 := by
    have := b.2
    rw [show delay a r i+15-26=delay a r i-11 by omega] at this
    unfold past at this
    omega
  have b' := low_read t.eq d y p
  apply low_mono b'
  have := (includes (Row a r) 16 i i.isLt).1
  omega

theorem wide (l : 178<r) (w : ∀ i, Sample a r i) :
    (bot (Row a r) 16+1)*(bot (Row a r) 16+1)≤r+400 ∧
    r+400≤(top (Row a r) 16+1)*(top (Row a r) 16+1) := by
  obtain ⟨⟨i,e⟩,⟨j,f⟩⟩ := colors ⟨r%16,by omega⟩
  have b := (w j).post.2.2.1 ((w j).color l f (by decide))
  have p := ((w i).post.2.1 ((w i).color l e (by decide))).1
  have x := includes (Row a r) 16 i i.isLt
  have y := includes (Row a r) 16 j j.isLt
  constructor
  · have h := Nat.succ_le_succ y.1
    have h' : bot (Row a r) 16+1≤col (Row a r) j+1 := h
    exact Nat.le_trans (Nat.mul_le_mul h' h') (by have := (w j).eq;omega)
  have h : col (Row a r) i+15-26≤top (Row a r) 16+1 := by omega
  exact Nat.le_trans (by have := (w i).depth;have := p.2;omega) (Nat.mul_le_mul h h)

theorem track (law : Solution rule a) (l : 81≤r) : Track r (a (178+r)) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases sm : r≤178
    · exact ready law l sm
    have u : 178<r := by omega
    have w := sample law u (fun s a b => ih s b a)
    have v := wide u w
    rw [run law (by omega)]
    change Track r (out (decode (Row a r)) (Row a r))
    rw [decode_late u w]
    by_cases b : r%2=0
    · exact from_high b (even u b w) v.1
    exact from_low (by omega) (odd u (by omega) w) v.2

theorem alternate (law : Solution rule a) (hr : 81≤r) :
    (r%2=0 → 4*(178+r)≤a (178+r)*a (178+r)) ∧
    (r%2=1 → a (178+r)*a (178+r)≤178+r+222) := by
  have h := track law hr
  constructor
  · intro l
    have t := (h.2.1 l).1
    have f : a (178+r)+15-26≤a (178+r) := by omega
    exact Nat.le_trans (by have := t.2;omega) (Nat.mul_le_mul f f)
  intro l
  have t := h.2.2.1 l
  have f : a (178+r) ≤ a (178+r)+1 := by omega
  exact Nat.le_trans (Nat.mul_le_mul f f) (by omega)

theorem separation_at_infinity :
    ∃ F : Op 178, Internal F ∧ (∃ a, Solution F a) ∧
    ∀ a, Solution F a → ∀ n, 259≤n →
      (n%2=0 → 4*n ≤ a n*a n) ∧ (n%2=1 → a n*a n≤n+222) := by
  refine ⟨rule,internal,⟨seq rule,canonical internal⟩,?_⟩
  intro a law n hn
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 178≤n by omega)
  rw [e]
  have z := alternate law (r:=r) (by omega)
  exact ⟨fun l => z.1 (by omega),fun l => z.2 (by omega)⟩

#check separation_at_infinity
#print axioms even
#print axioms odd
#print axioms track
#print axioms separation_at_infinity
end Signal
end Boundary
