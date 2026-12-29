import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Basic

/-!
# Odd subsets of powers of a poset: the statements

Paper: *Counting subsets with odd upper counts*, `odd-upper-sets/odd-upper-sets.tex`,
Sinity/odd-upper-counts, commit 4e40e7b138bc74b6ca31793527e8c3cef60fcf08.

`Fin n → Q` carries the product order of Mathlib. `Set.ncard` is the number of
elements of a finite set. All sets below are finite.

The proofs are `OddPowers.main` and `OddPowers.exact` in `OddPowers/Main.lean` and `OddPowers/ExactMain.lean`.
-/

namespace OddPowers

/-- The number of odd subsets of `P`: every member has an odd number of members above it,
itself included. -/
noncomputable def oddCount (P : Type*) [PartialOrder P] : ℕ :=
  Set.ncard {S : Set P | ∀ p ∈ S, Odd (Set.ncard {q ∈ S | p ≤ q})}

/-- The number of exactly odd subsets of `P`: an element belongs to the subset if and only if
the number of members above it, itself included, is odd. -/
noncomputable def exactlyOddCount (P : Type*) [PartialOrder P] : ℕ :=
  Set.ncard {S : Set P | ∀ p, p ∈ S ↔ Odd (Set.ncard {q ∈ S | p ≤ q})}

open Classical in
/-- The matrix `T` over the field with two elements, with `T p q = 1` exactly for `p < q`. -/
noncomputable def strictMatrix (Q : Type*) [PartialOrder Q] : Matrix Q Q (ZMod 2) :=
  Matrix.of fun p q => if p < q then 1 else 0

/-- Theorem 1.1 (`t:main`): the number of odd subsets of `Q^n` is `(3/2 + o(1))^(|Q|^n)`. -/
def MainStatement.{u} : Prop :=
  ∀ (Q : Type u) [Fintype Q] [PartialOrder Q], (∃ a b : Q, a < b) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (3/2 - ε) ^ (Fintype.card Q ^ n) ≤ (oddCount (Fin n → Q) : ℝ) ∧
      (oddCount (Fin n → Q) : ℝ) ≤ (3/2 + ε) ^ (Fintype.card Q ^ n)

open Classical in
/-- Theorem 1.3 (`t:exact`): let `r` be the least power of two with `T^r = 0`. The number of
exactly odd subsets of `Q^n` is `2^((1/r + o(1)) |Q|^n)`. If `|Q| = 2 rank T^(r/2)`, then `r`
divides `|Q|^n` and the number is `2^(|Q|^n / r)` for every `n ≥ 1`. -/
def ExactStatement.{u} : Prop :=
  ∀ (Q : Type u) [Fintype Q] [PartialOrder Q], (∃ a b : Q, a < b) →
    ∃ r : ℕ, IsLeast {m : ℕ | (∃ s : ℕ, m = 2 ^ s) ∧ strictMatrix Q ^ m = 0} r ∧
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (2 : ℝ) ^ ((1 / r - ε) * (Fintype.card Q : ℝ) ^ n) ≤ exactlyOddCount (Fin n → Q) ∧
        (exactlyOddCount (Fin n → Q) : ℝ) ≤ 2 ^ ((1 / r + ε) * (Fintype.card Q : ℝ) ^ n)) ∧
      (Fintype.card Q = 2 * (strictMatrix Q ^ (r / 2)).rank → ∀ n ≥ 1,
        r ∣ Fintype.card Q ^ n ∧ exactlyOddCount (Fin n → Q) = 2 ^ (Fintype.card Q ^ n / r))

/-! ### The matrix form (Section 1, paragraph "Matrices") -/

/-- The `n`-th Kronecker power of a matrix. -/
def kroneckerPow {Q R : Type*} [CommMonoid R] (Z : Matrix Q Q R) (n : ℕ) :
    Matrix (Fin n → Q) (Fin n → Q) R :=
  Matrix.of fun i j => ∏ k, Z (i k) (j k)

/-- `Z` is upper triangular with ones on the diagonal, and is not the identity. -/
structure Admissible {q : ℕ} (Z : Matrix (Fin q) (Fin q) (ZMod 2)) : Prop where
  diag : ∀ i, Z i i = 1
  upper : ∀ i j, j < i → Z i j = 0
  ne_one : Z ≠ 1

/-- Theorem 1.1 in the matrix form: with `D = Z^(⊗n) + 1` it counts the vectors `x` with
`x i * (D x) i = 0` for all `i`. -/
def MainMatrixStatement : Prop :=
  ∀ (q : ℕ) (Z : Matrix (Fin q) (Fin q) (ZMod 2)), Admissible Z →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (3/2 - ε) ^ (q ^ n) ≤
        (Set.ncard {x | ∀ i, x i * (kroneckerPow Z n + 1).mulVec x i = 0} : ℝ) ∧
      (Set.ncard {x | ∀ i, x i * (kroneckerPow Z n + 1).mulVec x i = 0} : ℝ) ≤
        (3/2 + ε) ^ (q ^ n)

/-- Theorem 1.3 in the matrix form: with `T = Z + 1` it counts the vectors `x` with
`D x = 0`. -/
def ExactMatrixStatement : Prop :=
  ∀ (q : ℕ) (Z : Matrix (Fin q) (Fin q) (ZMod 2)), Admissible Z →
    ∃ r : ℕ, IsLeast {m : ℕ | (∃ s : ℕ, m = 2 ^ s) ∧ (Z + 1) ^ m = 0} r ∧
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (2 : ℝ) ^ ((1 / r - ε) * (q : ℝ) ^ n) ≤
          Set.ncard {x | (kroneckerPow Z n + 1).mulVec x = 0} ∧
        (Set.ncard {x | (kroneckerPow Z n + 1).mulVec x = 0} : ℝ) ≤
          2 ^ ((1 / r + ε) * (q : ℝ) ^ n)) ∧
      (q = 2 * ((Z + 1) ^ (r / 2)).rank → ∀ n ≥ 1,
        r ∣ q ^ n ∧ Set.ncard {x | (kroneckerPow Z n + 1).mulVec x = 0} = 2 ^ (q ^ n / r))

end OddPowers
