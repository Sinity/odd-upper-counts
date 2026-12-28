import Std
/- The meet used for the common tableau shape. All prefixes indexed from zero.
   A is the sorted first composition's prefix, U the conjugate second prefix.
   Height and width are proved from prefix bounds, without assuming them. -/
namespace JointDescents

def meet (n a : Nat) (U : Nat → Nat) (j : Nat) := min (U j) (min (n-a+j) n)

def Concave (U : Nat → Nat) : Prop :=
  ∀ j, U j + U (j+2) ≤ 2*U (j+1)

theorem shape {n a b : Nat} {A U : Nat → Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a+b ≤ n+1)
    (start : U 0 = 0) (width : U 1 = b)
    (mono : ∀ j, U j ≤ U (j+1)) (conc : Concave U)
    (dom : ∀ j, A j ≤ U j)
    (hook : ∀ j, A j ≤ n-a+j) (cap : ∀ j, A j ≤ n)
    (endA : ∀ j, a ≤ j → A j = n) :
    let L := meet n a U
    L 0 = 0 ∧ L 1 = b ∧ (∀ j, L j ≤ L (j+1)) ∧ Concave L ∧
    (∀ j, A j ≤ L j ∧ L j ≤ U j) ∧ (∀ j, L j = n ↔ a ≤ j) ∧
    (∀ j, L (j+2) - L (j+1) ≤ L (j+1) - L j) := by
  let L := meet n a U
  have hc : Concave L := by
    intro j
    have := conc j
    unfold L meet
    omega
  have hm (j : Nat) : L j ≤ L (j+1) := by
    have := mono j
    unfold L meet
    omega
  have hd (j : Nat) : A j ≤ L j ∧ L j ≤ U j := by
    have h := dom j
    have c := cap j
    have t := hook j
    unfold L meet
    omega
  dsimp only
  refine ⟨?_, ?_, hm, hc, hd, ?_, ?_⟩
  · unfold meet
    omega
  · unfold meet
    omega
  · intro j
    have := hd j
    constructor
    · unfold meet
      omega
    · intro h
      have := endA j h
      have h' := (hd j).1
      unfold L meet at h'
      unfold meet
      omega
  · intro j
    have h := hc j
    have h' := hm j
    have h'' := hm (j+1)
    change L (j+2) - L (j+1) ≤ L (j+1) - L j
    omega

/-- A witness in one direction forces the complementary part counts to
    violate the same necessary length bound in the opposite direction. -/
theorem witnessLength {n r q k l x y : Nat} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hx : x+r ≤ n+k) (hy : y+q ≤ n+l) (bad : n+k*l < x+y) :
    r+q ≤ n ∧ n < (n+1-q)+(n+1-r) := by
  have h := Nat.mul_le_mul_right (l-1) hk
  rw [Nat.one_mul, Nat.mul_sub, Nat.mul_one] at h
  have h' := Nat.mul_le_mul_left k hl
  rw [Nat.mul_one] at h'
  omega

#print axioms shape
#print axioms witnessLength
end JointDescents
