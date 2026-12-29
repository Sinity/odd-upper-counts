import OddPowers.Upper
import OddPowers.Lower
import OddPowers.ExactMain

/-!
# Theorem 1.1 of the paper
-/

namespace OddPowers

/-- Theorem 1.1 for a matrix whose nonzero entries increase some rank function. -/
theorem main_general {Q : Type*} [Fintype Q] [DecidableEq Q] (T : Matrix Q Q F2) (ρ : Q → ℕ)
    (hρ : Up T ρ) (hT : T ≠ 0) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (3/2 - ε) ^ (Fintype.card Q ^ n) ≤
        (Set.ncard {x | ∀ i, x i * (dmat T n).mulVec x i = 0} : ℝ) ∧
      (Set.ncard {x | ∀ i, x i * (dmat T n).mulVec x i = 0} : ℝ) ≤
        (3/2 + ε) ^ (Fintype.card Q ^ n) := by
  obtain ⟨ht, a, b, H⟩ := exists_heights T ρ hρ hT
  obtain ⟨n₁, h₁⟩ := lower_general H ε hε hε1
  obtain ⟨n₂, h₂⟩ := upper_general H ε hε
  exact ⟨max n₁ n₂, fun n hn =>
    ⟨h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)⟩⟩

/-- Theorem 1.1 in the matrix form. -/
theorem main_matrix : MainMatrixStatement := by
  intro q Z hZ ε hε hε1
  have h := main_general (Z + 1) _ hZ.up hZ.ne_zero ε hε hε1
  simp only [dmat_matrix, Fintype.card_fin] at h
  exact h

/-- Theorem 1.1. -/
theorem main.{u} : MainStatement.{u} := by
  classical
  intro Q _ _ hQ ε hε hε1
  obtain ⟨ρ, hρ⟩ := strictMatrix_up (Q := Q)
  have h := main_general (strictMatrix Q) ρ hρ (strictMatrix_ne_zero hQ) ε hε hε1
  have e : ∀ n, oddCount (Fin n → Q) =
      Set.ncard {x | ∀ i, x i * (dmat (strictMatrix Q) n).mulVec x i = 0} := fun n =>
    oddCount_eq (P := Fin n → Q) _ (fun i j => dmat_strict i j)
  simp only [e]
  exact h

end OddPowers
