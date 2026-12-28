import Cuts
import Fourteen
import Mathlib.Algebra.BigOperators.Fin

/-! Relate the ten-bit kernel computation to the full last-cut recurrence. -/
namespace ActiveCuts
open Finset

def solve (b : ℕ → ZMod 4) (n : ℕ) : ZMod 4 :=
  1 - ∑ j : Fin n, (n.choose j.val : ZMod 4) * b j.val * solve b j.val
termination_by n
decreasing_by exact j.isLt

theorem solves (b : ℕ → ZMod 4) : Recurrence b (solve b) := by
  intro n
  rw [← Fin.sum_univ_eq_sum_range]
  exact solve.eq_1 b n

/-- Entries at inactive cuts and at zero are set to zero. -/
def packed (m : ℕ) : ℕ → ZMod 4
  | 1 => ((m / 1 % 2 : ℕ) : ZMod 4)
  | 2 => ((m / 2 % 2 : ℕ) : ZMod 4)
  | 4 => ((m / 4 % 2 : ℕ) : ZMod 4)
  | 5 => ((m / 8 % 2 : ℕ) : ZMod 4)
  | 6 => ((m / 16 % 2 : ℕ) : ZMod 4)
  | 8 => ((m / 32 % 2 : ℕ) : ZMod 4)
  | 9 => ((m / 64 % 2 : ℕ) : ZMod 4)
  | 10 => ((m / 128 % 2 : ℕ) : ZMod 4)
  | 12 => ((m / 256 % 2 : ℕ) : ZMod 4)
  | 13 => ((m / 512 % 2 : ℕ) : ZMod 4)
  | _ => 0

set_option maxHeartbeats 4000000 in
theorem evaluate (m : ℕ) {F : ℕ → ZMod 4} (h : Recurrence (packed m) F) :
    F 14 = (Fourteen.residue m : ZMod 4) := by
  have b0 : packed m 0 = 0 := rfl
  have b1 : packed m 1 = ((m / 1 % 2 : ℕ) : ZMod 4) := rfl
  have b2 : packed m 2 = ((m / 2 % 2 : ℕ) : ZMod 4) := rfl
  have b3 : packed m 3 = 0 := rfl
  have b4 : packed m 4 = ((m / 4 % 2 : ℕ) : ZMod 4) := rfl
  have b5 : packed m 5 = ((m / 8 % 2 : ℕ) : ZMod 4) := rfl
  have b6 : packed m 6 = ((m / 16 % 2 : ℕ) : ZMod 4) := rfl
  have b7 : packed m 7 = 0 := rfl
  have b8 : packed m 8 = ((m / 32 % 2 : ℕ) : ZMod 4) := rfl
  have b9 : packed m 9 = ((m / 64 % 2 : ℕ) : ZMod 4) := rfl
  have b10 : packed m 10 = ((m / 128 % 2 : ℕ) : ZMod 4) := rfl
  have b11 : packed m 11 = 0 := rfl
  have b12 : packed m 12 = ((m / 256 % 2 : ℕ) : ZMod 4) := rfl
  have b13 : packed m 13 = ((m / 512 % 2 : ℕ) : ZMod 4) := rfl
  let x1 := (m / 1 % 2) * (1)
  have h1 : packed m 1 * F 1 = (x1 : ZMod 4) := by
    unfold x1
    rw [h 1]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, b1, zero_mul, mul_zero]
    push_cast
    ring
  let x2 := (m / 2 % 2) * (1 + 2*x1)
  have h2 : packed m 2 * F 2 = (x2 : ZMod 4) := by
    unfold x2
    rw [h 2]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, b2, zero_mul, mul_zero, zero_add]
    rw [show (Nat.choose 2 1 : ZMod 4) = -2 by decide]
    push_cast
    ring
  let x4 := (m / 4 % 2) * (1 + 2*x2)
  have h4 : packed m 4 * F 4 = (x4 : ZMod 4) := by
    unfold x4
    rw [h 4]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, b4, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 4 1 : ZMod 4) = 0 by decide,
        show (Nat.choose 4 2 : ZMod 4) = -2 by decide]
    push_cast
    ring
  let x5 := (m / 8 % 2) * (1 + 3*x1 + 2*x2 + 3*x4)
  have h5 : packed m 5 * F 5 = (x5 : ZMod 4) := by
    unfold x5
    rw [h 5]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, h4, b5, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 5 1 : ZMod 4) = -3 by decide,
        show (Nat.choose 5 2 : ZMod 4) = -2 by decide,
        show (Nat.choose 5 4 : ZMod 4) = -3 by decide]
    push_cast
    ring
  let x6 := (m / 16 % 2) * (1 + 2*x1 + 1*x2 + 1*x4 + 2*x5)
  have h6 : packed m 6 * F 6 = (x6 : ZMod 4) := by
    unfold x6
    rw [h 6]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, h4, h5, b6, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 6 1 : ZMod 4) = -2 by decide,
        show (Nat.choose 6 2 : ZMod 4) = -1 by decide,
        show (Nat.choose 6 4 : ZMod 4) = -1 by decide,
        show (Nat.choose 6 5 : ZMod 4) = -2 by decide]
    push_cast
    ring
  let x8 := (m / 32 % 2) * (1 + 2*x4)
  have h8 : packed m 8 * F 8 = (x8 : ZMod 4) := by
    unfold x8
    rw [h 8]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, h4, h5, h6, b7, b8, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 8 1 : ZMod 4) = 0 by decide,
        show (Nat.choose 8 2 : ZMod 4) = 0 by decide,
        show (Nat.choose 8 4 : ZMod 4) = -2 by decide,
        show (Nat.choose 8 5 : ZMod 4) = 0 by decide,
        show (Nat.choose 8 6 : ZMod 4) = 0 by decide]
    push_cast
    ring
  let x9 := (m / 64 % 2) * (1 + 3*x1 + 2*x4 + 2*x5 + 3*x8)
  have h9 : packed m 9 * F 9 = (x9 : ZMod 4) := by
    unfold x9
    rw [h 9]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, h4, h5, h6, b7, h8, b9, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 9 1 : ZMod 4) = -3 by decide,
        show (Nat.choose 9 2 : ZMod 4) = 0 by decide,
        show (Nat.choose 9 4 : ZMod 4) = -2 by decide,
        show (Nat.choose 9 5 : ZMod 4) = -2 by decide,
        show (Nat.choose 9 6 : ZMod 4) = 0 by decide,
        show (Nat.choose 9 8 : ZMod 4) = -3 by decide]
    push_cast
    ring
  let x10 := (m / 128 % 2) * (1 + 2*x1 + 3*x2 + 2*x4 + 2*x6 + 3*x8 + 2*x9)
  have h10 : packed m 10 * F 10 = (x10 : ZMod 4) := by
    unfold x10
    rw [h 10]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, h4, h5, h6, b7, h8, h9, b10, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 10 1 : ZMod 4) = -2 by decide,
        show (Nat.choose 10 2 : ZMod 4) = -3 by decide,
        show (Nat.choose 10 4 : ZMod 4) = -2 by decide,
        show (Nat.choose 10 5 : ZMod 4) = 0 by decide,
        show (Nat.choose 10 6 : ZMod 4) = -2 by decide,
        show (Nat.choose 10 8 : ZMod 4) = -3 by decide,
        show (Nat.choose 10 9 : ZMod 4) = -2 by decide]
    push_cast
    ring
  let x12 := (m / 256 % 2) * (1 + 2*x2 + 1*x4 + 1*x8 + 2*x10)
  have h12 : packed m 12 * F 12 = (x12 : ZMod 4) := by
    unfold x12
    rw [h 12]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, h4, h5, h6, b7, h8, h9, h10, b11, b12, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 12 1 : ZMod 4) = 0 by decide,
        show (Nat.choose 12 2 : ZMod 4) = -2 by decide,
        show (Nat.choose 12 4 : ZMod 4) = -1 by decide,
        show (Nat.choose 12 5 : ZMod 4) = 0 by decide,
        show (Nat.choose 12 6 : ZMod 4) = 0 by decide,
        show (Nat.choose 12 8 : ZMod 4) = -1 by decide,
        show (Nat.choose 12 9 : ZMod 4) = 0 by decide,
        show (Nat.choose 12 10 : ZMod 4) = -2 by decide]
    push_cast
    ring
  let x13 := (m / 512 % 2) * (1 + 3*x1 + 2*x2 + 1*x4 + 1*x5 + 1*x8 + 1*x9 + 2*x10 + 3*x12)
  have h13 : packed m 13 * F 13 = (x13 : ZMod 4) := by
    unfold x13
    rw [h 13]
    simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
    simp only [b0, h1, h2, b3, h4, h5, h6, b7, h8, h9, h10, b11, h12, b13, zero_mul, mul_zero, zero_add, add_zero]
    rw [show (Nat.choose 13 1 : ZMod 4) = -3 by decide,
        show (Nat.choose 13 2 : ZMod 4) = -2 by decide,
        show (Nat.choose 13 4 : ZMod 4) = -1 by decide,
        show (Nat.choose 13 5 : ZMod 4) = -1 by decide,
        show (Nat.choose 13 6 : ZMod 4) = 0 by decide,
        show (Nat.choose 13 8 : ZMod 4) = -1 by decide,
        show (Nat.choose 13 9 : ZMod 4) = -1 by decide,
        show (Nat.choose 13 10 : ZMod 4) = -2 by decide,
        show (Nat.choose 13 12 : ZMod 4) = -3 by decide]
    push_cast
    ring
  change F 14 = (((1 + 2*x1 + 1*x2 + 3*x4 + 2*x5 + 1*x6 + 1*x8 + 2*x9 + 3*x10 + 1*x12 + 2*x13) % 4 : ℕ) : ZMod 4)
  rw [ZMod.natCast_mod]
  rw [h 14]
  simp only [sum_range_succ, sum_range_zero, zero_add, mul_assoc]
  simp only [b0, h1, h2, b3, h4, h5, h6, b7, h8, h9, h10, b11, h12, h13, zero_mul, mul_zero, zero_add, add_zero]
  rw [show (Nat.choose 14 1 : ZMod 4) = -2 by decide,
      show (Nat.choose 14 2 : ZMod 4) = -1 by decide,
      show (Nat.choose 14 4 : ZMod 4) = -3 by decide,
      show (Nat.choose 14 5 : ZMod 4) = -2 by decide,
      show (Nat.choose 14 6 : ZMod 4) = -1 by decide,
      show (Nat.choose 14 8 : ZMod 4) = -1 by decide,
      show (Nat.choose 14 9 : ZMod 4) = -2 by decide,
      show (Nat.choose 14 10 : ZMod 4) = -3 by decide,
      show (Nat.choose 14 12 : ZMod 4) = -1 by decide,
      show (Nat.choose 14 13 : ZMod 4) = -2 by decide]
  push_cast
  ring

theorem from_mask (m : ℕ) {b F : ℕ → ZMod 4} (h : Recurrence b F)
    (same : ∀ j < 14, j ≠ 3 → j ≠ 7 → j ≠ 11 → b j = packed m j) :
    F 14 = (Fourteen.residue m : ZMod 4) :=
  (fourteen h (solves (packed m)) same).trans (evaluate m (solves (packed m)))

end ActiveCuts
#check @ActiveCuts.from_mask
#print axioms ActiveCuts.solves
#print axioms ActiveCuts.evaluate
#print axioms ActiveCuts.from_mask
