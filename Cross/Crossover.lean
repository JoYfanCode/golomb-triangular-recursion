import Cross.Shadow

/-!
The discrete crossover estimate. This proves legality and the error bound
by a single induction. The recurrence beyond the horizon is not assumed.
-/
namespace Cross
open Boundary
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {m L A T y z : Nat} {g : Nat → Nat} {F : Op m}

theorem min_index (hm : 1≤m) (x : Vec m) : ∃ j, ∀ i, x j≤x i := by
  obtain ⟨v,_,⟨j,rfl⟩,q⟩ := least (fun v => ∃ j, x j=v) (n:=x (back hm)) ⟨_,rfl⟩
  exact ⟨j,fun i => Nat.le_of_not_gt (fun e => q _ e ⟨i,rfl⟩)⟩

theorem max_index (hm : 1≤m) (x : Vec m) {H} (b : ∀ i, x i≤H) :
    ∃ j, ∀ i, x i≤x j := by
  obtain ⟨j,q⟩ := min_index hm (fun i => H-x i)
  refine ⟨j,?_⟩
  intro i
  have := q i
  have := b i
  have := b j
  omega

theorem advance (w : Window m L A T) (h : Rate L g) (f : Pinched F g)
    (u : Isotone F) (n : Nat) (lo : 1≤n) (hi : n≤T*(L*L)) :
    Fits g L A n (seq F n) ∧ seq F n≤n ∧ seq F n≤A*L ∧
    (384*(L*L)≤n → 24*L≤seq F n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n≤512*(L*L)
    · exact opening w h f u lo small
    have d := w.space
    have wt := Nat.mul_le_mul_right L d.2.2.2.2
    have ll := Nat.mul_le_mul_left L h.size
    have lt : m<n := by omega
    let x := row m (seq F) n
    have sample (j : Fin m) : 24*L≤x j ∧ x j≤A*L ∧ Fits g L A n (x j+g (x j)) := by
      let i := n-(j.val+1)
      have late : 384*(L*L) ≤ i := by unfold i;omega
      have z := ih i (by unfold i;omega) (by omega) (by unfold i;omega)
      have b := z.2.2.2 late
      let t := n-seq F i
      have eq : t+seq F i=n := by unfold t;omega
      have v := ih t (by omega) (by omega) (by omega)
      have r := v.2.2.2 (by omega)
      exact ⟨r,v.2.2.1,Fits.step h w hi (by omega : j.val+1≤m) b z.2.2.1 eq z.1 r v.2.2.1 v.1⟩
    obtain ⟨i,b⟩ := min_index w.positive x
    obtain ⟨j,c⟩ := max_index w.positive x (fun i => (sample i).2.1)
    have bot := sample i
    have top := sample j
    have s := f x (x i) (x j) (by omega) (fun k => ⟨b k,c k⟩)
    have eq : seq F n = F x+1 := seq_update n lt
    have l : x i+g (x i) ≤ seq F n := by omega
    have r : seq F n ≤ x j+g (x j) := by omega
    have current : Fits g L A n (seq F n) := by
      have smallP := P_mono (g:=g) r
      have bigP := P_mono (g:=g) (Nat.sub_le_sub_right l A)
      have := bot.2.2.2
      have := top.2.2.1
      unfold Fits
      omega
    have safe := cap h w hi current
    exact ⟨current,by omega,safe,fun _ => by omega⟩

structure LegalTo (F : Op m) (a : Nat → Nat) (N : Nat) : Prop where
  initial : ∀ n, 1 ≤ n → n ≤ m → a n = 1
  legal : ∀ n, m < n → n ≤ N → ∀ j : Fin m, 1 ≤ address a n j ∧ address a n j < n
  update : ∀ n, m < n → n ≤ N → a n = F (row m a n)+1

theorem crossover (w : Window m L A T) (h : Rate L g) (f : Pinched F g)
    (u : Isotone F) :
    LegalTo F (seq F) (T*(L*L)) ∧ ∀ n, 1≤n → n≤T*(L*L) →
     seq F n≤A*L ∧ P g (seq F n) ≤ n+256*(A*2^T)*L ∧
     n ≤ P g (seq F n)+256*(A*2^T)*L := by
  have z := advance w h f u
  constructor
  · refine ⟨fun n _ p => seq_init n p, ?_, fun n p _ => seq_update n p⟩
    intro n p q j
    have := (z (n-(j.val+1)) (by omega) (by omega)).2.1
    have := seq_pos F (n-(j.val+1))
    unfold address
    omega
  intro n p q
  have e := (z n p q).1.plain
  have v := (w.uniform q).2.1
  exact ⟨(z n p q).2.2.1,by omega,by omega⟩

#check crossover
#print axioms advance
#print axioms crossover
end Cross
