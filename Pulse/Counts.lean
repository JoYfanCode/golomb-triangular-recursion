import Pulse.Repeats

/-! Exact frequencies are eventual values of prefix counts.
The three possible contributing rows for height h are h, h+1 and h+d.
-/
namespace Pulse
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {a b : Nat → Nat} {n i j k d H p z E h s K : Nat}

def marks (d s : Nat) : Nat → Nat
 | 0 => 0
 | l+1 => marks d s l+bit d s (l+1)

theorem marks_le (d s l : Nat) : marks d s l≤l := by
  induction l with
  | zero => rw [marks];omega
  | succ l ih => rw [marks,bit];split <;> omega

theorem single (a : Nat → Nat) (i h : Nat) (hi : 1≤i) :
    count a h i=count a h (i-1)+(if a i=h then 1 else 0) := by
  cases i with
  | zero => omega
  | succ i => rw [count,Nat.add_sub_cancel]

theorem row_count (r : Row a d s k E) (h : Nat) (l : Nat) (u : l<k) :
    count a h E=count a h (E-(l+1))+
      (if h=k then l-marks d s l else 0)+
      (if h+1=k then marks d s l else 0)+(if h+d=k then 1 else 0) := by
  have ke := r.1
  induction l with
  | zero =>
    have v := r.2 0 u
    rw [Nat.sub_zero,show loss d s 0=d by rfl] at v
    rw [single a E h (by omega),marks,Nat.zero_add]
    split <;> split <;> split <;> split <;> omega
  | succ l ih =>
    have f := r.2 (l+1) u
    rw [loss,if_neg (by omega)] at f
    have le := marks_le d s l
    rw [ih (by omega),single a (E-(l+1)) h (by omega),
      show E-(l+1)-1=E-(l+1+1) by omega,marks]
    have w : bit d s (l+1)≤1 := by rw [bit];split <;> omega
    by_cases hz : h=k
    · simp only [if_pos hz,if_neg (show h+1≠k by omega)]
      split <;> omega
    by_cases hp : h+1=k
    · simp only [if_neg hz,if_pos hp]
      split <;> omega
    simp only [if_neg hz,if_neg hp,if_neg (show a (E-(l+1))≠h by omega)]

def total (d s h k : Nat) :=
  (if h≤k then h-1-marks d s (h-1) else 0)+
  (if h+1≤k then marks d s h else 0)+(if h+d≤k then 1 else 0)

theorem one_more (r : Row a d s k E) (l : 1≤k)
    (earlier : count a h (E-k)=total d s h (k-1)) :
    count a h E=total d s h k := by
  have g := row_count r h (k-1) (by omega)
  rw [Nat.sub_add_cancel l,earlier] at g
  have fst : (if h≤k-1 then h-1-marks d s (h-1) else 0)+
      (if h=k then k-1-marks d s (k-1) else 0)=
      (if h≤k then h-1-marks d s (h-1) else 0) := by
    by_cases eq : h=k
    · subst h;rw [if_neg (show ¬k≤k-1 by omega),if_pos rfl,if_pos (Nat.le_refl k),Nat.zero_add]
    (repeat' split) <;> omega
  have snd : (if h+1≤k-1 then marks d s h else 0)+
      (if h+1=k then marks d s (k-1) else 0) =
      (if h+1≤k then marks d s h else 0) := by
    by_cases eq : h+1=k
    · rw [if_neg (show ¬h+1≤k-1 by omega),if_pos eq,if_pos (by omega),
        show k-1=h by omega,Nat.zero_add]
    (repeat' split) <;> omega
  have thd : (if h+d≤k-1 then 1 else 0)+(if h+d=k then 1 else 0)=
      (if h+d≤k then 1 else 0) := by
    (repeat' split) <;> omega
  unfold total at *
  omega

theorem eventual_count (dp : 1≤d) (hh : 1≤h) (last : h+d≤k) :
    total d s h k=h+bit d s h := by
  have v := marks_le d s (h-1)
  unfold total
  have t : marks d s h=marks d s (h-1)+bit d s h := by
    cases h with
    | zero => omega
    | succ i => rw [marks,Nat.add_sub_cancel]
  rw [if_pos (by omega),if_pos (by omega),if_pos last]
  omega

#print axioms row_count
#print axioms one_more
#print axioms eventual_count
end Pulse
