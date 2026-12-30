import After.Start

/-! Legal initial segment of the unclipped sequence and agreement
with the triangular solution up to the end of row zero. -/
namespace After
open Boundary Cross
set_option Elab.async false
set_option maxHeartbeats 2300000
variable {m p q r i j k l u e h z s : Nat} {F : Op m}

variable {f : Nat → Nat}

theorem init_eq (hm : 1≤m) (g : Range m q f)
    {n : Nat} (lo : 1≤n) (hi : n<center m q+q) :
    seq (arith m f) n=seq (clipped hm (arith m f)) n := by
  let G := clipped hm (arith m f)
  let a := seq G
  have g0 : Internal G := clip_in hm
  have law : Solution G a := canonical g0
  have slow := stairs law g0 (clip_ord hm g)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n≤m
    · rw [seq_init n small,seq_init n small]
    have late : m<n := by omega
    have same : row m (seq (arith m f)) n = row m a n := by
      funext j
      have ok := law.legal n late j
      have e : address (seq (arith m f)) n j=address a n j := by
        unfold address
        rw [ih (n-(j.val+1)) (by omega) (by omega) (by omega)]
      unfold row
      rw [e]
      exact ih _ ok.2 ok.1 (by omega)
    rw [seq_update n late, same]
    change arith m f (row m a n)+1=a n
    have sort := row_sorted law g0 late (fun i p _ => slow i p)
    have old := old_read g law (clip_stairs hm g) slow late hi (back hm)
    rw [law.update n late, clip_equal hm g sort old]

theorem initial_row (g : Range m q f) :
    Finished (arith m f) (center m q) q 0 0 ∧
    seq (arith m f) (center m q-1)+1=q := by
  have b := g.many
  have lo := g.gap
  have hm : 1≤m := by omega
  have h := clip_stairs hm g
  have ci : Internal (clipped hm (arith m f)) := clip_in hm
  have law := canonical ci
  have s := stairs law ci (clip_ord hm g)
  have st : 2≤center m q := by unfold center;omega
  refine ⟨⟨⟨fun n _ l => seq_init n l,?_,fun n l _ => seq_update n l⟩,?_⟩,?_⟩
  · intro n l u j
    unfold address
    rw [init_eq hm g (by omega) (by omega)]
    exact law.legal n l j
  · intro r hr
    rw [init_eq hm g (by omega) (by omega)]
    exact critical_row h (by omega) hm r hr
  rw [init_eq hm g (by omega) (by omega)]
  exact before h s (by omega) b

#print axioms init_eq
#print axioms initial_row
end After
