import Boundary.Signal

/-!
Square barriers on alternate indices. The leading coefficients are
different. No square-root library or floating point comparison is used.
-/
namespace Boundary
namespace Signal
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {r s x y b : Nat}
def High (r x : Nat) := 26≤x ∧ 4*(r+400) ≤ (x-26)*(x-26)
def Low (r x : Nat) := (x+16)*(x+16) ≤ r+400

def Track (r x : Nat) :=
  (4≤r%16 → x%16=tag (r%16)) ∧
  (r%2=0 → High r (x+15) ∧ (r%16<4 → High r x)) ∧
  (r%2=1 → (x+1)*(x+1)≤r+400) ∧
  (r%2=1 → r%16<4 → Low r x)

theorem sq_le (h : x*x ≤ y*y) : x≤y := by
  by_cases b : y<x
  · have := Nat.mul_le_mul (show y+1≤x by omega) (show y+1≤x by omega)
    rw [Nat.succ_mul,Nat.mul_succ] at this
    omega
  omega

theorem sq4 (x : Nat) : (2*x)*(2*x) = 4*(x*x) := by
  rw [Nat.mul_mul_mul_comm]

theorem high_mono (e : High r x) (h : x≤y) : High r y := by
  have b : x-26≤y-26 := by omega
  exact ⟨Nat.le_trans e.1 h,Nat.le_trans e.2 (Nat.mul_le_mul b b)⟩

theorem low_mono (e : Low r y) (h : x≤y) : Low r x := by
  have b : x+16≤y+16 := by omega
  exact Nat.le_trans (Nat.mul_le_mul b b) e

theorem large (v : High r (x+15)) : 51≤x := by
  have := sq_le (x:=40) (y:=x+15-26) (by have := v.2;omega)
  omega

theorem high_read (e : s+b=r) (del : (b+1)*(b+1)≤r+400) (v : High s x) :
    High r (x+1) := by
  obtain ⟨p,q⟩ := v
  rw [Nat.succ_mul,Nat.mul_succ] at del
  have z : 2*b ≤ x-26 := sq_le (by rw [sq4];omega)
  refine ⟨by omega,?_⟩
  rw [show x+1-26=x-26+1 by omega,Nat.succ_mul (x-26),Nat.mul_succ (x-26)]
  omega

theorem low_read (e : s+b=r) (b0 : 51≤b)
    (w : 4*(r+400)≤(b-11)*(b-11)+388) (v : Low s y) :
    Low r (y+1) := by
  have u : 4*(r+400) ≤ (b-1)*(b-1) := by
    rw [show b-1=b-11+10 by omega,Nat.add_mul (b-11) 10,Nat.mul_add (b-11) (b-11) 10]
    omega
  have z : 2*(y+16) ≤ b-1 := sq_le (by rw [sq4];unfold Low at v;omega)
  unfold Low at *
  rw [show y+1+16=y+16+1 by omega,Nat.succ_mul (y+16),Nat.mul_succ (y+16)]
  omega

theorem separation {u : Nat} (i : High s (x+15)) (j : (y+1)*(y+1)≤u+400)
    (d : r≤2*s+180) (z : u≤r) :
    y+12≤x := by
  have := sq_le (x:=y+1) (y:=x+15-26) (by have := i.2;omega)
  omega

#print axioms high_read
#print axioms low_read
#print axioms separation
end Signal
end Boundary
