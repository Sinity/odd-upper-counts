import OddPowers.Power
import Mathlib.Logic.Equiv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting sites by conditions on disjoint groups of places

The conditions on disjoint groups of places are independent for a uniformly random site.
This replaces all probability estimates of Section 7.1 of the paper.
-/

namespace OddPowers

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- The sites whose restrictions to the groups `e (j, ·)` all lie in `A`. -/
lemma density {J H : Type*} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    (e : J × H ↪ Fin n) (A : Finset (H → Q)) :
    (univ.filter fun i : Site Q n => ∀ j, (fun h => i (e (j, h))) ∈ A).card *
      (Fintype.card Q ^ Fintype.card H) ^ Fintype.card J =
      A.card ^ Fintype.card J * Fintype.card Q ^ n := by
  classical
  let p : Fin n → Prop := fun k => k ∈ Set.range e
  let f1 : Site Q n ≃ ({k // p k} → Q) × ({k // ¬ p k} → Q) := Equiv.piEquivPiSubtypeProd p _
  let f2 : ({k // p k} → Q) ≃ (J → H → Q) :=
    ((Equiv.ofInjective e e.injective).arrowCongr (Equiv.refl Q)).symm.trans (Equiv.curry J H Q)
  let f := f1.trans (f2.prodCongr (Equiv.refl _))
  have hf : ∀ i j h, (f i).1 j h = i (e (j, h)) := fun i j h => rfl
  have hc : (univ.filter fun i : Site Q n => ∀ j, (fun h => i (e (j, h))) ∈ A).card =
      ((Fintype.piFinset fun _ : J => A) ×ˢ (univ : Finset ({k // ¬ p k} → Q))).card := by
    apply card_equiv f
    intro i
    simp only [mem_filter, mem_univ, true_and, mem_product, Fintype.mem_piFinset, and_true]
    exact forall_congr' fun j => by rw [show (f i).1 j = fun h => i (e (j, h)) from rfl]
  have hN : Fintype.card Q ^ n = (Fintype.card Q ^ Fintype.card H) ^ Fintype.card J *
      Fintype.card ({k // ¬ p k} → Q) := by
    have h1 := Fintype.card_congr f
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fun]
      at h1
    exact h1
  rw [hc, card_product, Fintype.card_piFinset, prod_const, card_univ, hN, card_univ]
  ring

/-- The same as a proportion. -/
lemma density_real [Nonempty Q] {J H : Type*} [Fintype J] [DecidableEq J] [Fintype H]
    [DecidableEq H] (e : J × H ↪ Fin n) (A : Finset (H → Q)) :
    ((univ.filter fun i : Site Q n => ∀ j, (fun h => i (e (j, h))) ∈ A).card : ℝ) =
      ((A.card : ℝ) / (Fintype.card Q : ℝ) ^ Fintype.card H) ^ Fintype.card J *
        (Fintype.card Q : ℝ) ^ n := by
  have h := density e A
  have hq : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have h' : ((univ.filter fun i : Site Q n => ∀ j, (fun h => i (e (j, h))) ∈ A).card : ℝ) *
      ((Fintype.card Q : ℝ) ^ Fintype.card H) ^ Fintype.card J =
      (A.card : ℝ) ^ Fintype.card J * (Fintype.card Q : ℝ) ^ n := by exact_mod_cast h
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity), h']

/-- For most sites every one of finitely many long groups of places contains a prescribed
letter. -/
lemma groups_contain [Nonempty Q] {K : Type*} [Fintype K] (x : K → Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ (n : ℕ) (e : K × Fin m ↪ Fin n),
      ((univ.filter fun i : Site Q n => ∃ κ, ∀ l, i (e (κ, l)) ≠ x κ).card : ℝ) ≤
        ε * (Fintype.card Q : ℝ) ^ n := by
  classical
  have hq : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hq1 : 1 ≤ Fintype.card Q := Fintype.card_pos
  let c : ℝ := ((Fintype.card Q - 1 : ℕ) : ℝ) / Fintype.card Q
  have hc : c < 1 := (div_lt_one hq).mpr (by exact_mod_cast (by omega : Fintype.card Q - 1 < _))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := c) (by positivity) hc).const_mul
    (Fintype.card K : ℝ)
  rw [mul_zero] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨m, fun n e => ?_⟩
  have hone : ∀ κ, ((univ.filter fun i : Site Q n => ∀ l, i (e (κ, l)) ≠ x κ).card : ℝ) =
      c ^ m * (Fintype.card Q : ℝ) ^ n := by
    intro κ
    let e' : Fin m × Unit ↪ Fin n := ⟨fun l => e (κ, l.1), fun l l' h => by
      have := e.injective h
      simp only [Prod.mk.injEq, true_and] at this
      exact Prod.ext this rfl⟩
    have h := density_real e' (univ.filter fun f : Unit → Q => f () ≠ x κ)
    have hA : (univ.filter fun f : Unit → Q => f () ≠ x κ).card = Fintype.card Q - 1 := by
      rw [← card_univ, ← card_erase_of_mem (mem_univ (x κ))]
      apply card_equiv (Equiv.funUnique Unit Q)
      intro f
      simp
    rw [hA] at h
    simp only [mem_filter, mem_univ, true_and, Fintype.card_unit, pow_one, Fintype.card_fin] at h
    exact h
  have hsub : (univ.filter fun i : Site Q n => ∃ κ, ∀ l, i (e (κ, l)) ≠ x κ) ⊆
      univ.biUnion fun κ => univ.filter fun i : Site Q n => ∀ l, i (e (κ, l)) ≠ x κ := by
    intro i hi
    simpa using hi
  calc _ ≤ ((∑ κ : K, (univ.filter fun i : Site Q n => ∀ l, i (e (κ, l)) ≠ x κ).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = (Fintype.card K * c ^ m) * (Fintype.card Q : ℝ) ^ n := by
        rw [Nat.cast_sum]
        simp only [hone, sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right hm.le (by positivity)

/-- For every `K` most sites have at least `K` places with a given letter. -/
lemma few_letters [Nonempty Q] (x : Q) (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((univ.filter fun i : Site Q n => (univ.filter fun k => i k = x).card < K).card : ℝ) ≤
        ε * (Fintype.card Q : ℝ) ^ n := by
  classical
  obtain ⟨m, hm⟩ := groups_contain (Q := Q) (K := Fin K) (fun _ => x) ε hε
  refine ⟨K * m, fun n hn => ?_⟩
  let e : Fin K × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hn)
  have hb := hm n e
  refine le_trans ?_ hb
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  have hi' := (mem_filter.mp hi).2
  simp only [mem_filter, mem_univ, true_and]
  by_contra! h
  choose l hl using h
  apply absurd hi'
  rw [not_lt]
  calc K = (univ : Finset (Fin K)).card := by simp
    _ ≤ _ := card_le_card_of_injOn (fun κ => e (κ, l κ)) (fun κ _ => by simp [hl κ])
      (fun κ _ κ' _ h => (Prod.ext_iff.mp (e.injective h)).1)

end OddPowers
