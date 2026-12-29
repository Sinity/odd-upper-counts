import OddPowers.Statement
import OddPowers.Letters
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Kronecker powers, the matrix `D` and grades

Formula (frob) of the paper and the bounds on the grade in Sections 2.2 and 7.1.
-/

set_option linter.unusedSectionVars false

namespace OddPowers

open Finset

abbrev F2 := ZMod 2

/-- The index words of the `n`-th power. -/
abbrev Site (Q : Type*) (n : ℕ) := Fin n → Q

lemma F2.eq_one {x : F2} (h : x ≠ 0) : x = 1 := by
  revert x
  decide

lemma F2.add_self (x : F2) : x + x = 0 := by
  revert x
  decide

section Kronecker

variable {Q R : Type*} {n : ℕ}

lemma kroneckerPow_apply [CommMonoid R] (Z : Matrix Q Q R) (i j : Site Q n) :
    kroneckerPow Z n i j = ∏ k, Z (i k) (j k) := rfl

lemma kroneckerPow_mul [Fintype Q] [DecidableEq Q] [CommSemiring R] (A B : Matrix Q Q R) :
    kroneckerPow (A * B) n = kroneckerPow A n * kroneckerPow B n := by
  ext i j
  simp only [kroneckerPow_apply, Matrix.mul_apply, ← prod_mul_distrib]
  rw [Fintype.prod_sum fun k m => A (i k) m * B m (j k)]

lemma kroneckerPow_one [DecidableEq Q] [CommSemiring R] :
    kroneckerPow (1 : Matrix Q Q R) n = 1 := by
  ext i j
  rw [kroneckerPow_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ k) (Matrix.one_apply_ne hk)

lemma kroneckerPow_pow [Fintype Q] [DecidableEq Q] [CommSemiring R] (A : Matrix Q Q R) (m : ℕ) :
    kroneckerPow (A ^ m) n = kroneckerPow A n ^ m := by
  induction m with
  | zero => simp [kroneckerPow_one]
  | succ m ih => rw [pow_succ, pow_succ, kroneckerPow_mul, ih]

end Kronecker

section Frobenius

variable {ι : Type*}

lemma mat_add_self (M : Matrix ι ι F2) : M + M = 0 := by
  ext i j
  exact F2.add_self _

variable [Fintype ι] [DecidableEq ι]

lemma add_one_sq (M : Matrix ι ι F2) : (M + 1) ^ 2 = M ^ 2 + 1 := by
  have h : (M + 1) ^ 2 = M ^ 2 + (M + M) + 1 := by
    rw [sq, sq, add_mul, mul_add]
    simp only [mul_one, one_mul]
    abel
  rw [h, mat_add_self, add_zero]

lemma add_one_pow (M : Matrix ι ι F2) (e : ℕ) : (M + 1) ^ (2 ^ e) = M ^ (2 ^ e) + 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_mul, ih, add_one_sq, ← pow_mul]

end Frobenius

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- The matrix `D = (1 + S)^(⊗n) + 1`. -/
def dmat (S : Matrix Q Q F2) (n : ℕ) : Matrix (Site Q n) (Site Q n) F2 :=
  kroneckerPow (S + 1) n + 1

/-- Formula (frob): `D^(2^e) = (1 + T^(2^e))^(⊗n) + 1`. -/
lemma dmat_pow (T : Matrix Q Q F2) (e : ℕ) : dmat T n ^ (2 ^ e) = dmat (T ^ (2 ^ e)) n := by
  rw [dmat, add_one_pow, ← kroneckerPow_pow, add_one_pow, dmat]

omit [Fintype Q] in
lemma dmat_zero : dmat (0 : Matrix Q Q F2) n = 0 := by
  rw [dmat, zero_add, kroneckerPow_one, mat_add_self]

/-- The grade of a site: the sum of the heights of its letters. -/
def grade (ht : Q → ℕ) (i : Site Q n) : ℕ := ∑ k, ht (i k)

/-- `S` only has entries that increase the height. -/
def Up {Q : Type*} (S : Matrix Q Q F2) (ht : Q → ℕ) : Prop := ∀ p q, S p q ≠ 0 → ht p < ht q

/-- Every entry of `S` raises the height by at least `δ`. -/
def Raises {Q : Type*} (S : Matrix Q Q F2) (ht : Q → ℕ) (δ : ℕ) : Prop :=
  ∀ p q, S p q ≠ 0 → ht p + δ ≤ ht q

lemma Raises.up {Q : Type*} {S : Matrix Q Q F2} {ht : Q → ℕ} {δ : ℕ} (hδ : 0 < δ)
    (h : Raises S ht δ) : Up S ht := fun p q hs => by
  have := h p q hs
  omega

lemma Up.pow {T : Matrix Q Q F2} {ht : Q → ℕ} (h : Up T ht) {m : ℕ} (hm : 0 < m) :
    Up (T ^ m) ht := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using h
    intro p q hne
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact (ih hm' _ _ (left_ne_zero_of_mul hx)).trans (h _ _ (right_ne_zero_of_mul hx))

omit [Fintype Q] [DecidableEq Q] in
lemma Up.diag {S : Matrix Q Q F2} {ht : Q → ℕ} (h : Up S ht) (p : Q) : S p p = 0 := by
  by_contra hne
  exact lt_irrefl _ (h _ _ hne)

omit [Fintype Q] in
/-- The entries of `D`. -/
lemma dmat_apply {S : Matrix Q Q F2} {ht : Q → ℕ} (h : Up S ht) (i j : Site Q n) :
    dmat S n i j = if i = j then 0 else ∏ k, if i k = j k then 1 else S (i k) (j k) := by
  have loc : ∀ k, (S + 1) (i k) (j k) = if i k = j k then 1 else S (i k) (j k) := by
    intro k
    rw [Matrix.add_apply, Matrix.one_apply]
    split_ifs with e
    · rw [← e, h.diag, zero_add]
    · rw [add_zero]
  rw [dmat, Matrix.add_apply, kroneckerPow_apply, Matrix.one_apply, prod_congr rfl fun k _ => loc k]
  split_ifs with e
  · subst e
    simpa using F2.add_self 1
  · rw [add_zero]

lemma dmat_ne_zero {S : Matrix Q Q F2} {ht : Q → ℕ} (h : Up S ht) {i j : Site Q n} :
    dmat S n i j ≠ 0 ↔ i ≠ j ∧ ∀ k, i k = j k ∨ S (i k) (j k) ≠ 0 := by
  rw [dmat_apply h]
  split_ifs with e
  · simp [e]
  · rw [prod_ne_zero_iff]
    refine ⟨fun hk => ⟨e, fun k => ?_⟩, fun hk k _ => ?_⟩
    · have := hk k (mem_univ k)
      split_ifs at this with e'
      · exact Or.inl e'
      · exact Or.inr this
    · split_ifs with e'
      · exact one_ne_zero
      · exact (hk.2 k).resolve_left e'

/-- Along a nonzero entry of `D` no letter gets lower. -/
lemma dmat_le {S : Matrix Q Q F2} {ht : Q → ℕ} (h : Up S ht) {i j : Site Q n}
    (hne : dmat S n i j ≠ 0) (k : Fin n) : ht (i k) ≤ ht (j k) := by
  rcases ((dmat_ne_zero h).mp hne).2 k with e | e
  · rw [e]
  · exact (h _ _ e).le

/-- If every entry of `S` raises the height by at least `δ`, a nonzero entry of `D` raises the
grade by at least `δ`. -/
lemma dmat_grade {S : Matrix Q Q F2} {ht : Q → ℕ} {δ : ℕ} (hδ : 0 < δ)
    (h : Raises S ht δ) {i j : Site Q n} (hne : dmat S n i j ≠ 0) :
    grade ht i + δ ≤ grade ht j := by
  have up : Up S ht := h.up hδ
  obtain ⟨hij, hk⟩ := (dmat_ne_zero up).mp hne
  obtain ⟨k, hkne⟩ := Function.ne_iff.mp hij
  have hk1 := h _ _ ((hk k).resolve_left hkne)
  unfold grade
  rw [← add_sum_erase univ (fun l => ht (i l)) (mem_univ k),
    ← add_sum_erase univ (fun l => ht (j l)) (mem_univ k)]
  have := sum_le_sum fun l (_ : l ∈ univ.erase k) => dmat_le up hne l
  omega

/-- If the grade is raised by exactly `δ`, a single letter is changed, by an entry of `S` that
raises the height by `δ`. -/
lemma dmat_grade_eq {S : Matrix Q Q F2} {ht : Q → ℕ} {δ : ℕ} (hδ : 0 < δ)
    (h : Raises S ht δ) {i j : Site Q n} (hne : dmat S n i j ≠ 0)
    (hg : grade ht j = grade ht i + δ) :
    ∃ k, S (i k) (j k) ≠ 0 ∧ ht (j k) = ht (i k) + δ ∧ j = Function.update i k (j k) := by
  have up : Up S ht := h.up hδ
  obtain ⟨hij, hk⟩ := (dmat_ne_zero up).mp hne
  obtain ⟨k, hkne⟩ := Function.ne_iff.mp hij
  have hs := (hk k).resolve_left hkne
  have hk1 := h _ _ hs
  unfold grade at hg
  rw [← add_sum_erase univ (fun l => ht (i l)) (mem_univ k),
    ← add_sum_erase univ (fun l => ht (j l)) (mem_univ k)] at hg
  have hle := sum_le_sum fun l (_ : l ∈ univ.erase k) => dmat_le up hne l
  refine ⟨k, hs, by omega, ?_⟩
  have heq := (sum_eq_sum_iff_of_le fun l (_ : l ∈ univ.erase k) => dmat_le up hne l).mp (by omega)
  ext l
  by_cases hl : l = k
  · subst hl
    simp
  · rw [Function.update_of_ne hl]
    rcases hk l with e | e
    · exact e.symm
    · exact absurd (heq l (mem_erase.mpr ⟨hl, mem_univ l⟩)) (up _ _ e).ne

omit [Fintype Q] [DecidableEq Q] in
lemma grade_update (ht : Q → ℕ) (i : Site Q n) (k : Fin n) (q : Q) :
    grade ht (Function.update i k q) + ht (i k) = grade ht i + ht q := by
  unfold grade
  rw [← add_sum_erase univ (fun l => ht (i l)) (mem_univ k),
    ← add_sum_erase univ (fun l => ht (Function.update i k q l)) (mem_univ k)]
  have : ∑ l ∈ univ.erase k, ht (Function.update i k q l) = ∑ l ∈ univ.erase k, ht (i l) :=
    sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
  rw [this, Function.update_self]
  omega

/-- The entry of `D` for a single change of a letter. -/
lemma dmat_update {S : Matrix Q Q F2} {ht : Q → ℕ} (h : Up S ht) (i : Site Q n) (k : Fin n)
    {q : Q} (hq : S (i k) q ≠ 0) : dmat S n i (Function.update i k q) = 1 := by
  apply F2.eq_one
  rw [dmat_ne_zero h]
  refine ⟨fun e => ?_, fun l => ?_⟩
  · have := congrFun e k
    rw [Function.update_self] at this
    rw [← this, h.diag] at hq
    exact hq rfl
  · by_cases hl : l = k
    · subst hl
      right
      rwa [Function.update_self]
    · left
      rw [Function.update_of_ne hl]

end OddPowers
