import OddPowers.Power

/-!
# Counting blockwise

Section 4 of the paper: if `D` is block triangular, the number of vectors with
`x i * (D x) i = 0` is at most the product of the bounds for the diagonal blocks.
-/

namespace OddPowers

open Finset

variable {ι C : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq C]

/-- The affine problem on one block: the number of `x` with `x i = 0` or `(D x) i + c i = 0`. -/
def blockCount {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ F2) (c : κ → F2) : ℕ :=
  (univ.filter fun x : κ → F2 => ∀ i, x i = 0 ∨ M.mulVec x i + c i = 0).card

/-- The diagonal block of `D` for the value `γ` of `φ`. -/
def block (D : Matrix ι ι F2) (φ : ι → C) (γ : C) : Matrix {i // φ i = γ} {i // φ i = γ} F2 :=
  Matrix.of fun i j => D i.1 j.1

/-- Vectors supported on the blocks in `U` that are valid there. -/
def validOn (D : Matrix ι ι F2) (φ : ι → C) (U : Finset C) : Finset (ι → F2) :=
  univ.filter fun x => (∀ i, φ i ∉ U → x i = 0) ∧ ∀ i, φ i ∈ U → x i = 0 ∨ D.mulVec x i = 0

theorem validOn_card (D : Matrix ι ι F2) (φ : ι → C) (ρ : C → ℕ)
    (hD : ∀ i j, D i j ≠ 0 → φ i = φ j ∨ ρ (φ i) < ρ (φ j)) (β : C → ℕ)
    (m : ℕ) : ∀ U : Finset C, U.card = m → (∀ i j, D i j ≠ 0 → φ i ∈ U → φ j ∈ U) →
      (∀ γ ∈ U, ∀ c, blockCount (block D φ γ) c ≤ β γ) →
      (validOn D φ U).card ≤ ∏ γ ∈ U, β γ := by
  induction m with
  | zero =>
    intro U hU _ _
    rw [card_eq_zero.mp hU, prod_empty]
    refine card_le_one.mpr fun x hx y hy => ?_
    have h1 := (mem_filter.mp hx).2.1
    have h2 := (mem_filter.mp hy).2.1
    ext i
    rw [h1 i (notMem_empty _), h2 i (notMem_empty _)]
  | succ m ih =>
    intro U hU hclosed hβ
    obtain ⟨γ, hγ, hmin⟩ := exists_min_image U ρ (card_pos.mp (by omega))
    let U' := U.erase γ
    have hU' : U'.card = m := by rw [card_erase_of_mem hγ, hU]; rfl
    have hγ' : γ ∉ U' := notMem_erase _ _
    have hclosed' : ∀ i j, D i j ≠ 0 → φ i ∈ U' → φ j ∈ U' := by
      intro i j hne hi
      obtain ⟨hi1, hi2⟩ := mem_erase.mp hi
      refine mem_erase.mpr ⟨fun hj => ?_, hclosed i j hne hi2⟩
      rcases hD i j hne with h | h
      · exact hi1 (h.trans hj)
      · rw [hj] at h
        exact absurd (hmin _ hi2) (not_le.mpr h)
    -- forget the values on the block `γ`
    let r : (ι → F2) → ι → F2 := fun x i => if φ i = γ then 0 else x i
    have hr : ∀ x i, φ i ∈ U' → D.mulVec (r x) i = D.mulVec x i := by
      intro x i hi
      refine sum_congr rfl fun j _ => ?_
      by_cases hne : D i j = 0
      · simp only [hne, zero_mul]
      · have : φ j ≠ γ := fun h => hγ' (h ▸ hclosed' i j hne hi)
        simp only [r, this, ite_false]
    have hmaps : ∀ x ∈ validOn D φ U, r x ∈ validOn D φ U' := by
      intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases h : φ i = γ
        · simp [r, h]
        · simp only [r, h, ite_false]
          exact h1 i fun h' => hi (mem_erase.mpr ⟨h, h'⟩)
      · rw [hr x i hi]
        have h : φ i ≠ γ := (mem_erase.mp hi).1
        simp only [r, h, ite_false]
        exact h2 i (mem_erase.mp hi).2
    have hfibre : ∀ y ∈ validOn D φ U',
        ((validOn D φ U).filter fun x => r x = y).card ≤ β γ := by
      intro y _
      refine le_trans ?_ (hβ γ hγ fun i => D.mulVec y i)
      refine card_le_card_of_injOn (fun x (i : {i // φ i = γ}) => x i.1) ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        have h := (mem_filter.mp hx1).2.2 i.1 (by rw [i.2]; exact hγ)
        have hsplit : D.mulVec x i.1 = (block D φ γ).mulVec (fun i : {i // φ i = γ} => x i.1) i + D.mulVec y i.1 := by
          have h1 : ∑ j : {j // φ j = γ}, D i.1 j.1 * x j.1 =
              ∑ j, if φ j = γ then D i.1 j * x j else 0 := by
            rw [← sum_filter]
            exact (sum_subtype _ (by simp) fun j => D i.1 j * x j).symm
          change ∑ j, D i.1 j * x j = ∑ j : {j // φ j = γ}, D i.1 j.1 * x j.1 + ∑ j, D i.1 j * y j
          rw [h1, ← sum_add_distrib, ← hx2]
          refine sum_congr rfl fun j _ => ?_
          by_cases h : φ j = γ <;> simp [r, h]
        rwa [hsplit] at h
      · intro x hx x' hx' h
        have e := (mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm
        ext i
        by_cases hi : φ i = γ
        · exact congrFun h ⟨i, hi⟩
        · have := congrFun e i
          simpa only [r, hi, ite_false] using this
    calc _ ≤ β γ * (validOn D φ U').card := card_le_mul_card_image_of_maps_to hmaps _ hfibre
      _ ≤ β γ * ∏ γ ∈ U', β γ := Nat.mul_le_mul_left _ (ih U' hU' hclosed'
          fun γ' h => hβ γ' (mem_erase.mp h).2)
      _ = _ := mul_prod_erase U β hγ

/-- The number of valid vectors for a block triangular matrix. -/
theorem valid_card (D : Matrix ι ι F2) (φ : ι → C) (ρ : C → ℕ)
    (hD : ∀ i j, D i j ≠ 0 → φ i = φ j ∨ ρ (φ i) < ρ (φ j)) (β : C → ℕ)
    (hβ : ∀ γ ∈ univ.image φ, ∀ c, blockCount (block D φ γ) c ≤ β γ) :
    Set.ncard {x : ι → F2 | ∀ i, x i * D.mulVec x i = 0} ≤ ∏ γ ∈ univ.image φ, β γ := by
  have h := validOn_card D φ ρ hD β _ (univ.image φ) rfl
    (fun _ j _ _ => mem_image_of_mem _ (mem_univ j)) hβ
  refine le_trans (le_of_eq ?_) h
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [validOn]

end OddPowers
