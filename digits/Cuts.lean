import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring


/- Last-cut recurrence: set mask 0 = 0 to suppress the empty prefix and
start at F 0 = 1. This file treats mask entries in any commutative ring. -/
namespace ActiveCuts
open Finset

def Recurrence {R : Type*} [CommRing R] (mask F : ℕ → R) : Prop :=
  ∀ k, F k = 1 - ∑ j ∈ range k, (k.choose j : R) * mask j * F j

theorem ignore {R : Type*} [CommRing R] (n : ℕ) {b c F G : ℕ → R}
    (hF : Recurrence b F) (hG : Recurrence c G)
    (same : ∀ j < n, (n.choose j : R) ≠ 0 → b j = c j) :
    F n = G n := by
  suffices ∀ k ≤ n, (n.choose k : R) * F k = (n.choose k : R) * G k by
    simpa using this n (le_refl n)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rw [hF k, hG k, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have lt := Finset.mem_range.mp hj
    have eq : (n.choose k : R) * (k.choose j : R) =
        (n.choose j : R) * ((n-j).choose (k-j) : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul lt.le]
    have transfer (x y : R) :
        (n.choose k : R) * ((k.choose j : R) * x * y) =
        ((n-j).choose (k-j) : R) * x * ((n.choose j : R) * y) := by
      rw [← mul_assoc, ← mul_assoc, eq]
      ring
    rw [transfer, transfer]
    by_cases hz : (n.choose j : R) = 0
    · simp [hz]
    · rw [same j (lt_of_lt_of_le lt hk) hz, ih j lt (le_trans lt.le hk)]

theorem fourteen {b c F G : ℕ → ZMod 4}
    (hF : Recurrence b F) (hG : Recurrence c G)
    (same : ∀ j < 14, j ≠ 3 → j ≠ 7 → j ≠ 11 → b j = c j) :
    F 14 = G 14 := by
  apply ignore 14 hF hG
  intro j hj h
  apply same j hj
  · intro he
    subst j
    exact h (by decide)
  · intro he
    subst j
    exact h (by decide)
  · intro he
    subst j
    exact h (by decide)

#print axioms ignore
#print axioms fourteen
end ActiveCuts
