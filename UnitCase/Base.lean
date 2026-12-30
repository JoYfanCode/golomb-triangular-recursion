import UnitCase.Word
import Boundary.Probe
import Pulse.Core
import Cross.Arithmetic

/-! The integer floor of the arithmetic mean, standard rows with m initial
ones, and a single replacement. There is no assumption about the future. -/
namespace UnitCase
open Boundary
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {m H n k r p z : Nat} {e : Int} {a : Nat → Nat}

def avg (m : Nat) : Op m := fun x => Cross.total x / m
def base (m k : Nat) : Nat := m+Pulse.tri (k-1)
def index (m H r : Nat) := base m H+r
def value (H : Nat) (e : Int) := (H+e).toNat

theorem next_base (m k : Nat) (hk : 1≤k) : base m (k+1)=base m k+k := by
  unfold base
  rw [Nat.add_sub_cancel]
  cases k with
  | zero => omega
  | succ k => rw [Pulse.tri,Nat.add_sub_cancel];omega

theorem height (m k : Nat) : m+k≤base m k+1 := by
  have := Pulse.tri_ge (k-1)
  unfold base
  omega

theorem mono (m : Nat) {x y : Vec m} (h : ∀j, x j≤y j) : avg m x≤avg m y :=
  Cross.divmono (Cross.total_le h)

theorem inside (hm : 1≤m) : Internal (avg m) := by
  intro x l u _ h
  have low := mono m (x:=fun _ => l) (y:=x) (fun j => (h j).1)
  have high := mono m (x:=x) (y:=fun _ => u) (fun j => (h j).2)
  unfold avg at *
  rw [Cross.total_const,Nat.mul_div_cancel _ hm] at low
  rw [Cross.total_const,Nat.mul_div_cancel _ hm] at high
  exact ⟨low,high⟩

theorem smaller {x y : Vec m} (h : ∀ j, x j≤y j) (i : Fin m) (hi : x i<y i) :
    Cross.total x<Cross.total y := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    rw [Cross.total,Cross.total]
    cases i using Fin.cases with
    | zero =>
      have t := Cross.total_le (x:=fun j : Fin l => x j.succ)
        (y:=fun j : Fin l => y j.succ) (fun j => h j.succ)
      omega
    | succ i =>
      have t := ih (x:=fun j => x j.succ) (y:=fun j => y j.succ)
        (fun j => h j.succ) i hi
      have := h 0
      omega

theorem binary (hm : 1≤m) {x : Vec m} {b : Nat}
    (range : ∀ j, b≤x j ∧ x j≤b+1) (hit : ∃ j, x j=b) : avg m x=b := by
  obtain ⟨i,hi⟩ := hit
  have low := Cross.total_le (x:=fun _ : Fin m => b) (y:=x) (fun j => (range j).1)
  have high := smaller (x:=x) (y:=fun _ : Fin m => b+1) (fun j => (range j).2)
    i (show x i < b+1 by omega)
  rw [Cross.total_const] at low high
  unfold avg
  have h := (Nat.le_div_iff_mul_le hm).2 low
  have u := (Nat.div_lt_iff_lt_mul hm).2 high
  omega

theorem normal (hm : 1≤m) : Standard (Boundary.seq (avg m)) m := by
  refine (standard_iff hm (Boundary.canonical (inside hm)) (inside hm)
    (fun _ _ _ _ h => mono m h)).2 ?_
  intro p hp _
  apply binary hm
  · intro j;unfold probe;split <;> omega
  · exact ⟨⟨0,hm⟩,by simp [probe,show 0<p by omega]⟩

theorem ordinary (hm : 1≤m) (hk : 2≤k) (hn : 1≤n) :
    Boundary.seq (avg m) n=k ↔ base m k≤n ∧ n<base m (k+1) := by
  rw [normal hm _ _ hk hn]
  have low := Pulse.twice (k-1)
  rw [Nat.sub_add_cancel (by omega),Nat.mul_comm (k-1) k] at low
  have high := Pulse.twice k
  unfold base
  rw [Nat.add_sub_cancel]
  omega

def pert (m p z n : Nat) : Nat :=
  if n≤m then 1 else if n=p then z else
  avg m (row m (fun i => if _h : i<n then pert m p z i else 1) n)+1
termination_by n

structure Law (m p z : Nat) (a : Nat → Nat) : Prop where
  initial : ∀ n, 1≤n → n≤m → a n=1
  legal : ∀ n, m<n → ∀ j : Fin m, 1≤address a n j ∧ address a n j<n
  replace : a p=z
  step : ∀ n, m<n → n≠p → a n=avg m (row m a n)+1

theorem canonical (hm : 1≤m) (hp : m<p) (lz : 1≤z) (uz : z≤p) :
    Law m p z (pert m p z) := by
  have pos (i : Nat) : 1≤pert m p z i := by
    rw [pert]; split <;> try omega
    split <;> omega
  have step (i : Nat) (big : m<i) (ne : i≠p) :
      pert m p z i=avg m (row m (pert m p z) i)+1 := by
    conv => lhs;rw [pert,if_neg (by omega),if_neg ne]
    apply congrArg (· + 1)
    apply congrArg (avg m)
    funext j
    have := pos (i-(j.val+1))
    simp only [row,address,dif_pos (show i-(j.val+1)<i by omega),
      dif_pos (show i-pert m p z (i-(j.val+1))<i by omega)]
  have first (i : Nat) (h : i≤m) : pert m p z i=1 := by rw [pert,if_pos h]
  have atp : pert m p z p=z := by rw [pert,if_neg (by omega),if_pos rfl]
  have bd (n : Nat) (hn : 1≤n) : pert m p z n≤n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases small : n≤m
      · rw [first _ small];omega
      by_cases atP : n=p
      · subst n;rw [atp];omega
      rw [step n (by omega) atP]
      have r (j : Fin m) : 1≤row m (pert m p z) n j ∧ row m (pert m p z) n j≤n-1 := by
        have u := ih (n-(j.val+1)) (by omega) (by omega)
        have v := pos (n-(j.val+1))
        unfold row address
        exact ⟨pos _, Nat.le_trans (ih _ (by omega) (by omega)) (by omega)⟩
      have := (inside hm _ _ _ (by omega) r).2
      omega
  refine ⟨fun i _ h => first i h,?_,atp,step⟩
  intro i big j
  have := pos (i-(j.val+1))
  have := bd (i-(j.val+1)) (by omega)
  unfold address
  omega

theorem earlier (law : Law m p z a) (hm : 1≤m) (hn : 1≤n) (small : n<p) :
    a n=Boundary.seq (avg m) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases start : n≤m
    · rw [law.initial n hn start,seq_init n start]
    rw [law.step _ (by omega) (by omega),seq_update _ (by omega)]
    apply congrArg (· + 1)
    apply congrArg (avg m)
    funext j
    have ok := (Boundary.canonical (inside hm)).legal n (by omega) j
    simp only [row,address]
    rw [ih (n-(j.val+1)) (by omega) (by omega) (by omega)]
    exact ih _ ok.2 ok.1 (by unfold address at ok;omega)

#print axioms normal
#print axioms canonical
#print axioms earlier
end UnitCase
