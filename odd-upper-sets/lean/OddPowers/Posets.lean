import OddPowers.Power
import Mathlib.Algebra.BigOperators.Pi

/-!
# Subsets of a poset as vectors

The translation in the paragraph "Matrices" of Section 1: for the order matrix, the vectors with
`x i * (D x) i = 0` are the odd subsets and those with `D x = 0` the exactly odd ones.
-/

namespace OddPowers

open Finset

section Encoding

variable {P : Type*}

open Classical in
/-- The indicator vector of a subset. -/
noncomputable def enc (S : Set P) (p : P) : F2 := if p ∈ S then 1 else 0

lemma enc_bijective : Function.Bijective (enc (P := P)) := by
  classical
  constructor
  · intro S S' h
    ext p
    have hp := congrFun h p
    by_cases h1 : p ∈ S <;> by_cases h2 : p ∈ S' <;> simp_all [enc]
  · intro x
    refine ⟨{p | x p = 1}, ?_⟩
    funext p
    by_cases h : x p = 0
    · simp [enc, h]
    · simp [enc, F2.eq_one h]

lemma ncard_enc (A : Set P → Prop) (B : (P → F2) → Prop) (h : ∀ S, A S ↔ B (enc S)) :
    Set.ncard {S | A S} = Set.ncard {x | B x} := by
  have : {S | A S} = enc ⁻¹' {x | B x} := by
    ext S
    exact h S
  rw [this]
  apply Set.ncard_preimage_of_injective_subset_range enc_bijective.1
  rw [enc_bijective.2.range_eq]
  exact Set.subset_univ _

variable [PartialOrder P] [Fintype P]

/-- The upper count modulo two. -/
lemma odd_upper (M : Matrix P P F2)
    (hM : ∀ p q, M p q = 1 ∧ p < q ∨ M p q = 0 ∧ ¬ p < q) (S : Set P) (p : P) :
    Odd (Set.ncard {q ∈ S | p ≤ q}) ↔ enc S p + M.mulVec (enc S) p = 1 := by
  classical
  have h1 : (Set.ncard {q ∈ S | p ≤ q} : F2) = enc S p + M.mulVec (enc S) p := by
    have hs : {q ∈ S | p ≤ q} = ((univ.filter fun q => q ∈ S ∧ p ≤ q : Finset P) : Set P) := by
      ext q
      simp
    have h2 : enc S p = ∑ q, if q = p then enc S q else 0 := by simp
    rw [hs, Set.ncard_coe_finset, card_filter, Nat.cast_sum, Matrix.mulVec, dotProduct, h2,
      ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases he : q = p
    · subst he
      have h0 : M q q = 0 := by
        rcases hM q q with ⟨_, h'⟩ | ⟨h, _⟩
        · exact absurd h' (lt_irrefl _)
        · exact h
      by_cases hq : q ∈ S <;> simp [enc, hq, h0]
    · by_cases hq : q ∈ S
      · rcases hM p q with ⟨h, h'⟩ | ⟨h, h'⟩
        · simp [enc, hq, he, h, h'.le]
        · have : ¬ p ≤ q := fun hle => h' (lt_of_le_of_ne hle (Ne.symm he))
          simp [enc, hq, he, h, this]
      · simp [enc, hq, he]
  rw [← ZMod.natCast_eq_one_iff_odd, h1]

lemma oddCount_eq (M : Matrix P P F2) (hM : ∀ p q, M p q = 1 ∧ p < q ∨ M p q = 0 ∧ ¬ p < q) :
    oddCount P = Set.ncard {x | ∀ p, x p * M.mulVec x p = 0} := by
  refine ncard_enc _ (fun x => ∀ p, x p * M.mulVec x p = 0) fun S => forall_congr' fun p => ?_
  rw [odd_upper M hM]
  have : ∀ y : F2, 1 + y = 1 ↔ 1 * y = 0 := by decide
  by_cases hp : p ∈ S
  · simp only [hp, true_imp_iff, enc, ite_true]
    exact this _
  · simp [hp, enc]

lemma exactlyOddCount_eq (M : Matrix P P F2)
    (hM : ∀ p q, M p q = 1 ∧ p < q ∨ M p q = 0 ∧ ¬ p < q) :
    exactlyOddCount P = Set.ncard {x | M.mulVec x = 0} := by
  refine ncard_enc _ (fun x => M.mulVec x = 0) fun S => ?_
  rw [funext_iff]
  refine forall_congr' fun p => ?_
  rw [odd_upper M hM, Pi.zero_apply]
  have h1 : ∀ y : F2, 1 + y = 1 ↔ y = 0 := by decide
  have h0 : ∀ y : F2, ¬ (0 + y = 1) ↔ y = 0 := by decide
  by_cases hp : p ∈ S
  · simp only [hp, true_iff, enc, ite_true]
    exact h1 _
  · simp only [hp, false_iff, enc, ite_false]
    exact h0 _

end Encoding

variable {Q : Type*} [Fintype Q] [DecidableEq Q] [PartialOrder Q] {n : ℕ}

omit [DecidableEq Q] in
/-- A rank function of a finite poset. -/
lemma strictMatrix_up : ∃ ρ : Q → ℕ, Up (strictMatrix Q) ρ := by
  classical
  refine ⟨fun p => (univ.filter fun q => q < p).card, fun p q h => ?_⟩
  have hpq : p < q := by
    by_contra hn
    exact h (by simp [strictMatrix, hn])
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun he => ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans hpq
  · have : p ∈ univ.filter fun q => q < p := by rw [he]; simpa using hpq
    simp at this

omit [Fintype Q] [DecidableEq Q] in
lemma strictMatrix_ne_zero (h : ∃ a b : Q, a < b) : strictMatrix Q ≠ 0 := by
  obtain ⟨a, b, hab⟩ := h
  intro h0
  have := congrFun (congrFun h0 a) b
  simp [strictMatrix, hab] at this

/-- `D` is the matrix of the strict order of the power. -/
lemma dmat_strict (i j : Site Q n) :
    dmat (strictMatrix Q) n i j = 1 ∧ i < j ∨ dmat (strictMatrix Q) n i j = 0 ∧ ¬ i < j := by
  obtain ⟨ρ, hρ⟩ := strictMatrix_up (Q := Q)
  have h : dmat (strictMatrix Q) n i j ≠ 0 ↔ i < j := by
    rw [dmat_ne_zero hρ, lt_iff_le_and_ne, and_comm]
    refine and_congr_left fun _ => forall_congr' fun k => ?_
    rw [le_iff_eq_or_lt]
    refine or_congr_right ?_
    by_cases hk : i k < j k <;> simp [strictMatrix, hk]
  by_cases hij : i < j
  · exact Or.inl ⟨F2.eq_one (h.mpr hij), hij⟩
  · exact Or.inr ⟨not_not.mp (mt h.mp hij), hij⟩

end OddPowers
