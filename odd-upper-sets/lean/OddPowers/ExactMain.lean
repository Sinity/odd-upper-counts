import OddPowers.Exact
import OddPowers.Posets

/-!
# Theorem 1.3 of the paper
-/

namespace OddPowers

lemma Admissible.up {q : ℕ} {Z : Matrix (Fin q) (Fin q) (ZMod 2)} (h : Admissible Z) :
    Up (Z + 1) (fun p : Fin q => (p : ℕ)) := by
  intro i j hne
  by_contra hle
  apply hne
  rw [Matrix.add_apply, Matrix.one_apply]
  rcases (Nat.le_of_not_lt hle).eq_or_lt with e | e
  · rw [Fin.ext e, h.diag, ite_eq_left rfl]
    exact F2.add_self 1
  · rw [h.upper i j e, ite_eq_right (fun h' => by rw [h'] at e; exact lt_irrefl _ e), add_zero]

lemma Admissible.ne_zero {q : ℕ} {Z : Matrix (Fin q) (Fin q) (ZMod 2)} (h : Admissible Z) :
    Z + 1 ≠ 0 := by
  intro h0
  apply h.ne_one
  have : Z + 1 + 1 = 1 := by rw [h0, zero_add]
  rwa [add_assoc, mat_add_self, add_zero] at this

lemma dmat_matrix {q : ℕ} (Z : Matrix (Fin q) (Fin q) (ZMod 2)) (n : ℕ) :
    dmat (Z + 1) n = kroneckerPow Z n + 1 := by
  rw [dmat, add_assoc, mat_add_self, add_zero]

/-- Theorem 1.3 in the matrix form. -/
theorem exact_matrix : ExactMatrixStatement := by
  intro q Z hZ
  have h := exact_general (Z + 1) _ hZ.up hZ.ne_zero
  simp only [dmat_matrix, Fintype.card_fin] at h
  exact h

/-- Theorem 1.3. -/
theorem exact.{u} : ExactStatement.{u} := by
  classical
  intro Q _ _ hQ
  obtain ⟨ρ, hρ⟩ := strictMatrix_up (Q := Q)
  have h := exact_general (strictMatrix Q) ρ hρ (strictMatrix_ne_zero hQ)
  have e : ∀ n, exactlyOddCount (Fin n → Q) =
      Set.ncard {x | (dmat (strictMatrix Q) n).mulVec x = 0} := fun n =>
    exactlyOddCount_eq (P := Fin n → Q) _ (fun i j => dmat_strict i j)
  simp only [e]
  convert h

end OddPowers
