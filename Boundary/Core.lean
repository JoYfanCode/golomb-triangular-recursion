import Init

/-!
Critical triangular recursions with finitely many branches.
Coordinates start at zero in Fin m. Coordinate j has delay j.val + 1.
The operator is the integer part of the mean. Only positive integer
tuples are ever queried by a legal solution.
-/
namespace Boundary
set_option Elab.async false
set_option maxHeartbeats 900000
abbrev Vec (m : Nat) := Fin m → Nat
abbrev Op (m : Nat) := Vec m → Nat
variable {m : Nat} {F : Op m} {a : Nat → Nat}

def Internal (F : Op m) : Prop :=
  ∀ (x : Vec m) (l u : Nat), 1 ≤ l → (∀ j, l ≤ x j ∧ x j ≤ u) → l ≤ F x ∧ F x ≤ u

def Ordered (x : Vec m) : Prop :=
  (∀ j, 1 ≤ x j) ∧ ∀ i j : Fin m, i.val ≤ j.val → x i ≤ x j

/-- Only ordered positive inputs have to be compared. -/
def Isotone (F : Op m) : Prop :=
  ∀ x y, Ordered x → Ordered y → (∀ i, x i ≤ y i) → F x ≤ F y

def address (a : Nat → Nat) (n : Nat) (j : Fin m) := n - a (n - (j.val+1))
def row (m : Nat) (a : Nat → Nat) (n : Nat) : Vec m := fun j => a (address a n j)

structure Solution (F : Op m) (a : Nat → Nat) : Prop where
  initial : ∀ n, 1 ≤ n → n ≤ m → a n = 1
  legal : ∀ n, m < n → ∀ j : Fin m, 1 ≤ address a n j ∧ address a n j < n
  update : ∀ n, m < n → a n = F (row m a n)+1

def seq (F : Op m) (n : Nat) : Nat :=
  if n ≤ m then 1 else F (row m (fun i => if _h : i < n then seq F i else 1) n)+1
termination_by n

theorem seq_init (n : Nat) (hn : n ≤ m) : seq F n = 1 := by
  rw [seq,if_pos hn]

theorem seq_pos (F : Op m) (n : Nat) : 1 ≤ seq F n := by
  rw [seq];split <;> omega

theorem seq_update (n : Nat) (hn : m < n) :
    seq F n = F (row m (seq F) n)+1 := by
  conv => lhs;rw [seq,if_neg (by omega)]
  apply congrArg (· + 1)
  apply congrArg F
  funext j
  have p := seq_pos F (n-(j.val+1))
  simp only [row,address,dif_pos (show n-(j.val+1)<n by omega),
    dif_pos (show n-seq F (n-(j.val+1))<n by omega)]

theorem seq_upper (h : Internal F) (n : Nat) (hn : 1 ≤ n) : seq F n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ m
    · rw [seq_init n small];omega
    have inp (j : Fin m) : 1 ≤ row m (seq F) n j ∧ row m (seq F) n j ≤ n-1 := by
      let i := n-(j.val+1)
      have p := seq_pos F i
      have q := ih i (by unfold i;omega) (by unfold i;omega)
      have x : i<n := by unfold i;omega
      have z := ih (n-seq F i) (by omega) (by omega)
      exact ⟨seq_pos F _,Nat.le_trans z (by omega)⟩
    rw [seq_update n (by omega)]
    have := (h _ _ _ (by decide) inp).2
    omega

theorem canonical (h : Internal F) : Solution F (seq F) := by
  refine ⟨fun n _ l => seq_init n l, ?_, seq_update⟩
  intro n hn j
  have p := seq_pos F (n-(j.val+1))
  have b := seq_upper h (n-(j.val+1)) (by omega)
  unfold address
  omega

/-- Legality alone makes two solutions agree, including for operators
    outside the monotone class. No claim concerns the value at zero. -/
theorem Solution.unique (h : Solution F a) {b} (g : Solution F b) (n : Nat) (hn : 1 ≤ n) :
    a n = b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ m
    · rw [h.initial n hn small,g.initial n hn small]
    rw [h.update n (by omega),g.update n (by omega)]
    apply congrArg (· + 1)
    apply congrArg F
    funext j
    have e : address a n j = address b n j := by
      unfold address
      rw [ih (n-(j.val+1)) (by omega) (by omega)]
    have ok := g.legal n (by omega) j
    simp only [row,e]
    exact ih _ ok.2 ok.1

theorem Solution.bounds (h : Solution F a) (g : Internal F) (i : Nat) (p : 1≤i) :
    1 ≤ a i ∧ a i ≤ i := by
  rw [h.unique (canonical g) i p]
  exact ⟨seq_pos _ _,seq_upper g i p⟩

theorem Solution.second (h : Solution F a) (g : Internal F) (_hm : 1 ≤ m) :
    a (m+1) = 2 := by
  have r (j : Fin m) : 1 ≤ row m a (m+1) j ∧ row m a (m+1) j ≤ 1 := by
    have s := h.legal (m+1) (by omega) j
    unfold row
    rw [h.initial _ s.1 (by omega)]
    omega
  have := g _ _ _ (by decide) r
  rw [h.update _ (by omega)]
  omega

#print axioms canonical
#print axioms Solution.unique
end Boundary
