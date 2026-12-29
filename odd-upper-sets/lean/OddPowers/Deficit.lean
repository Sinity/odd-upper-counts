import OddPowers.Cubes
import OddPowers.Density
import OddPowers.Descent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The numbers `b_j` over all cubes

Section 7.2 of the paper, "The numbers b_j". The part of `D` between two consecutive grades is a
direct sum over the cubes, and in each cube it is the matrix between two consecutive layers of a
Boolean lattice. The rank deficits are compared by the left kernels.
-/

set_option linter.unusedSectionVars false

namespace OddPowers

open Finset Module
open scoped BigOperators
open Parity.Labels (Label)

section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vectors on the rows `R` that are orthogonal to the columns `V`. -/
def leftKer (D : Matrix ι ι F2) (R V : Finset ι) : Submodule F2 (ι → F2) where
  carrier := {y | (∀ i, i ∉ R → y i = 0) ∧ ∀ j ∈ V, ∑ i, y i * D i j = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro y y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun i hi => by simp [h1 i hi, h1' i hi], fun j hj => ?_⟩
    simp only [Pi.add_apply, add_mul, sum_add_distrib, h2 j hj, h2' j hj, add_zero]
  smul_mem' := by
    rintro c y ⟨h1, h2⟩
    refine ⟨fun i hi => by simp [h1 i hi], fun j hj => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h2 j hj, mul_zero]

lemma finrank_leftKer (D : Matrix ι ι F2) (R V : Finset ι) :
    finrank F2 (leftKer D R V) = R.card - Descent.boundaryRank D R V := by
  classical
  let A : Matrix V R F2 := Matrix.of fun j i => D i j
  have hA : A.rank = Descent.boundaryRank D R V := by
    rw [← Matrix.finrank_span_range_row, Descent.boundaryRank, Set.image_eq_range]
    rfl
  let f : leftKer D R V →ₗ[F2] LinearMap.ker A.mulVecLin :=
    { toFun := fun y => ⟨fun i => y.1 i, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        funext j
        have h := y.2.2 j.1 j.2
        rw [← sum_subset (subset_univ R) (fun i _ hi => by rw [y.2.1 i hi, zero_mul]),
          ← sum_coe_sort] at h
        change ∑ i : R, D i j * y.1 i = 0
        rw [← h]
        exact sum_congr rfl fun i _ => mul_comm _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro y y' h
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ R
      · exact congrFun (congrArg Subtype.val h) ⟨i, hi⟩
      · rw [y.2.1 i hi, y'.2.1 i hi]
    · intro z
      let y : ι → F2 := fun i => if h : i ∈ R then z.1 ⟨i, h⟩ else 0
      have hy0 : ∀ i, i ∉ R → y i = 0 := fun i hi => dite_eq_right hi
      have hy1 : ∀ i : R, y i = z.1 i := fun i => dite_eq_left i.2
      refine ⟨⟨y, hy0, fun j hj => ?_⟩, ?_⟩
      · have h := congrFun (LinearMap.mem_ker.mp z.2) ⟨j, hj⟩
        change ∑ i : R, D i j * z.1 i = 0 at h
        rw [← sum_subset (subset_univ R) (fun i _ hi => by rw [hy0 i hi, zero_mul]),
          ← sum_coe_sort, ← h]
        exact sum_congr rfl fun i _ => by rw [hy1, mul_comm]
      · apply Subtype.ext
        funext i
        exact hy1 i
  have h1 := (LinearEquiv.ofBijective f hf).finrank_eq
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hA, Module.finrank_pi, Fintype.card_coe] at h2
  rw [h1]
  omega

end Kernel

/-- The matrix of the strict order on the subsets of a `d`-element set. -/
def cubeMat (d : ℕ) : Matrix (Parity.Site d) (Parity.Site d) F2 :=
  Matrix.of fun i j => if i ⊂ j then 1 else 0

lemma layers_deficit (d : ℕ) (w : Parity.Layers.Labelling d) (s : ℕ) :
    Parity.Layers.deficit w s =
      finrank F2 (leftKer (cubeMat d) (Parity.Layers.B w s) (Parity.Layers.B w (s+1))) := by
  rw [finrank_leftKer]
  rfl

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
variable {T : Matrix Q Q F2} {ht : Q → ℕ} {a b : Q}

lemma mem_frames (H : Heights T ht a b) {γ : Site Q n}
    (h : γ ∈ univ.image (frame (n := n) a b)) (k : Fin n) : γ k ≠ b := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact frame_ne H i k

/-- The labels on a cube. -/
noncomputable def cubeLabels (a b : Q) (w : Site Q n → Label) (γ : Site Q n) :
    Parity.Layers.Labelling (dim a γ) := fun s => w (ofCoord a b γ s)

/-- One rank deficit is at most the sum of the rank deficits over the cubes. -/
lemma deficit_le (H : Heights T ht a b) (w : Site Q n → Label) (r : ℕ) :
    Descent.deficit (dmat T n) (grade ht) w r ≤
      ∑ γ ∈ univ.image (frame (n := n) a b), if grade ht γ ≤ r then
        Parity.Layers.deficit (cubeLabels a b w γ) (r - grade ht γ) else 0 := by
  classical
  have hT : Raises T ht 1 := fun p q h => H.up _ _ h
  let Γ := {γ // γ ∈ univ.image (frame (n := n) a b)}
  let R (γ : Γ) (r : ℕ) : Finset (Parity.Site (dim a γ.1)) :=
    univ.filter fun t => grade ht γ.1 + t.card = r ∧ cubeLabels a b w γ.1 t = 1
  have hfr : ∀ (γ : Γ) (t : Parity.Site (dim a γ.1)), frame a b (ofCoord a b γ.1 t) = γ.1 :=
    fun γ t => frame_ofCoord γ.1 (mem_frames H γ.2) t
  have hco : ∀ (γ : Γ) (t : Parity.Site (dim a γ.1)), coord a b γ.1 (ofCoord a b γ.1 t) = t :=
    fun γ t => (cubeEquiv H γ.1 (mem_frames H γ.2)).apply_symm_apply t
  have hgr : ∀ (γ : Γ) (t : Parity.Site (dim a γ.1)),
      grade ht (ofCoord a b γ.1 t) = grade ht γ.1 + t.card := by
    intro γ t
    rw [grade_cube H γ.1 _ (hfr γ t), hco]
  have hmem : ∀ (γ : Γ) (r : ℕ) (t : Parity.Site (dim a γ.1)),
      t ∈ R γ r ↔ ofCoord a b γ.1 t ∈ Descent.B (grade ht) w r := by
    intro γ r t
    rw [Descent.mem_B, hgr]
    simp only [R, mem_filter, mem_univ, true_and]
    rfl
  -- a nonzero entry between consecutive grades stays in one cube
  have hsame : ∀ i j : Site Q n, dmat T n i j ≠ 0 → grade ht j = grade ht i + 1 →
      frame a b i = frame a b j := by
    intro i j hne hg
    obtain ⟨k, k1, k2, k3⟩ := dmat_grade_eq one_pos hT hne hg
    obtain ⟨k4, k5⟩ := H.diff (H.up _ _ k1) H.lt (by have := H.next; omega)
    funext l
    unfold frame
    by_cases hl : l = k
    · subst hl
      rw [k4, k5]
      simp [H.ne]
    · rw [k3, Function.update_of_ne hl]
  let Φ : leftKer (dmat T n) (Descent.B (grade ht) w r) (Descent.B (grade ht) w (r+1)) →ₗ[F2]
      ((γ : Γ) → leftKer (cubeMat (dim a γ.1)) (R γ r) (R γ (r+1))) :=
    { toFun := fun y γ => ⟨fun t => y.1 (ofCoord a b γ.1 t), by
        constructor
        · intro t h
          exact y.2.1 _ fun h' => h ((hmem γ r t).mpr h')
        · intro t h
          let E := cubeEquiv H γ.1 (mem_frames H γ.2)
          let j := ofCoord a b γ.1 t
          have hj := (hmem γ (r+1) t).mp h
          rw [← y.2.2 _ hj]
          have h1 : ∑ s, y.1 (ofCoord a b γ.1 s) * cubeMat (dim a γ.1) s t =
              ∑ i : {i : Site Q n // frame a b i = γ.1}, y.1 i.1 * dmat T n i.1 j := by
            symm
            refine Fintype.sum_equiv E _ _ fun i => ?_
            have e1 := block_apply H γ.1 (mem_frames H γ.2) i (E.symm t)
            change dmat T n i.1 j = _ at e1
            rw [e1]
            have e2 : ofCoord a b γ.1 (E i) = i.1 := congrArg Subtype.val (E.symm_apply_apply i)
            rw [e2]
            change _ * (if E i ⊂ E (E.symm t) then (1 : F2) else 0) = _
            rw [Equiv.apply_symm_apply]
            rfl
          rw [h1]
          have h2 : ∑ i : {i : Site Q n // frame a b i = γ.1}, y.1 i.1 * dmat T n i.1 j =
              ∑ i ∈ univ.filter fun i : Site Q n => frame a b i = γ.1, y.1 i * dmat T n i j :=
            (sum_subtype _ (by simp) fun i => y.1 i * dmat T n i j).symm
          refine h2.trans (sum_subset (subset_univ _) fun i _ hi => ?_)
          by_contra hne
          apply hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hiB : i ∈ Descent.B (grade ht) w r := by
            by_contra hn
            exact left_ne_zero_of_mul hne (y.2.1 i hn)
          rw [hsame i j (right_ne_zero_of_mul hne)
            (by rw [((Descent.mem_B _).mp hj).1, ((Descent.mem_B _).mp hiB).1])]
          exact hfr γ t⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := by
    intro y y' h
    apply Subtype.ext
    funext i
    let γ : Γ := ⟨frame a b i, mem_image_of_mem _ (mem_univ i)⟩
    have h1 := congrFun (congrArg Subtype.val (congrFun h γ)) (coord a b γ.1 i)
    change y.1 (ofCoord a b γ.1 (coord a b γ.1 i)) = y'.1 (ofCoord a b γ.1 (coord a b γ.1 i)) at h1
    have h2 : ofCoord a b γ.1 (coord a b γ.1 i) = i :=
      congrArg Subtype.val ((cubeEquiv H γ.1 (mem_frames H γ.2)).symm_apply_apply ⟨i, rfl⟩)
    rwa [h2] at h1
  have h1 := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [finrank_leftKer, Module.finrank_pi_fintype] at h1
  refine h1.trans (le_of_eq ?_)
  refine sum_bij (fun γ _ => γ.1) (fun γ _ => γ.2) (fun γ _ γ' _ h => Subtype.ext h)
    (fun γ h => ⟨⟨γ, h⟩, mem_univ _, rfl⟩) fun γ _ => ?_
  split_ifs with hle
  · rw [layers_deficit]
    have hR : ∀ s, R γ (grade ht γ.1 + s) = Parity.Layers.B (cubeLabels a b w γ.1) s := by
      intro s
      ext t
      simp [R]
    rw [← hR, ← hR, show grade ht γ.1 + (r - grade ht γ.1) = r by omega,
      show grade ht γ.1 + (r - grade ht γ.1 + 1) = r + 1 by omega]
  · rw [finrank_leftKer]
    have : R γ r = ∅ := by
      ext t
      simp only [R, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      omega
    rw [this, card_empty, Nat.zero_sub]

/-- The sum of all rank deficits. -/
lemma deficit_sum_le (H : Heights T ht a b) (w : Site Q n → Label) (M : ℕ) :
    ∑ r ∈ range (M+1), Descent.deficit (dmat T n) (grade ht) w r ≤
      ∑ γ ∈ univ.image (frame (n := n) a b),
        ∑ s ∈ range (dim a γ + 1), Parity.Layers.deficit (cubeLabels a b w γ) s := by
  refine (sum_le_sum fun r _ => deficit_le H w r).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun γ _ => ?_
  have hzero : ∀ s, dim a γ < s → Parity.Layers.deficit (cubeLabels a b w γ) s = 0 := by
    intro s hs
    have : Parity.Layers.B (cubeLabels a b w γ) s = ∅ := by
      ext t
      simp only [Parity.Layers.mem_B, notMem_empty, iff_false, not_and]
      intro h
      have := card_le_univ t
      rw [Fintype.card_fin] at this
      omega
    unfold Parity.Layers.deficit
    rw [this, card_empty, Nat.zero_sub]
  rw [← sum_filter]
  calc _ = ∑ s ∈ ((range (M+1)).filter fun r => grade ht γ ≤ r).image (fun r => r - grade ht γ),
        Parity.Layers.deficit (cubeLabels a b w γ) s := by
        rw [sum_image]
        intro r hr r' hr' h
        have h1 := (mem_filter.mp hr).2
        have h2 := (mem_filter.mp hr').2
        simp only at h
        omega
    _ ≤ _ := by
        apply sum_le_sum_of_ne_zero
        intro s _ hs
        rw [mem_range]
        by_contra hn
        exact hs (hzero s (by omega))

/-- Averaging over the labels of all sites, for a function of the labels on part of the sites. -/
lemma expect_comp_injective {A B L : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [Fintype L] [Nonempty L] (ψ : A → B) (hψ : Function.Injective ψ)
    (f : (A → L) → ℝ) : 𝔼 w : B → L, f (fun x => w (ψ x)) = 𝔼 w : A → L, f w := by
  classical
  let p : B → Prop := fun k => k ∈ Set.range ψ
  let f1 : (B → L) ≃ ({k // p k} → L) × ({k // ¬ p k} → L) := Equiv.piEquivPiSubtypeProd p _
  let f2 : ({k // p k} → L) ≃ (A → L) :=
    ((Equiv.ofInjective ψ hψ).arrowCongr (Equiv.refl L)).symm
  let e := f1.trans (f2.prodCongr (Equiv.refl _))
  rw [Fintype.expect_equiv e (fun w => f fun x => w (ψ x)) (fun x => f x.1) (fun w => rfl),
    ← univ_product_univ, expect_product]
  simp

/-- The expected sum of the numbers `b_j` is `o(N)`. -/
theorem mean_deficit (H : Heights T ht a b) (hR : Parity.Layers.RankEstimate) (ε : ℝ)
    (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : ℕ,
      𝔼 w : Site Q n → Label,
        ((∑ r ∈ range (M+1), Descent.deficit (dmat T n) (grade ht) w r : ℕ) : ℝ) ≤
      ε * (Fintype.card Q : ℝ) ^ n := by
  classical
  have : Nonempty Q := ⟨a⟩
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.mp (hR (ε/2) (by positivity))
  obtain ⟨n₀, hn₀⟩ := few_letters a d₀ (ε/2) (by positivity)
  refine ⟨n₀, fun n hn M => ?_⟩
  let v : Site Q n → ℝ := fun γ => ε/2 + if dim a γ < d₀ then 1 else 0
  have hone : ∀ γ ∈ univ.image (frame (n := n) a b),
      𝔼 w : Site Q n → Label,
        ((∑ s ∈ range (dim a γ + 1), Parity.Layers.deficit (cubeLabels a b w γ) s : ℕ) : ℝ) ≤
      2 ^ dim a γ * v γ := by
    intro γ hγ
    have hψ : Function.Injective (ofCoord a b γ) := fun s s' h =>
      (cubeEquiv H γ (mem_frames H hγ)).symm.injective (Subtype.ext h)
    have h1 := expect_comp_injective (L := Label) (ofCoord a b γ) hψ (fun w' =>
      ((∑ s ∈ range (dim a γ + 1), Parity.Layers.deficit w' s : ℕ) : ℝ))
    refine (le_of_eq h1).trans ?_
    change Parity.Layers.meanDeficit (dim a γ) ≤ _
    change _ ≤ _ * (ε/2 + if dim a γ < d₀ then 1 else 0)
    split_ifs with hd
    · have h2 : Parity.Layers.meanDeficit (dim a γ) ≤ 2 ^ dim a γ := by
        apply expect_le univ_nonempty
        intro w _
        have h3 : ∑ s ∈ range (dim a γ + 1), Parity.Layers.deficit w s ≤ 2 ^ dim a γ := by
          calc _ ≤ ∑ s ∈ range (dim a γ + 1), (Parity.Layers.slice univ s).card :=
                sum_le_sum fun s _ => (Nat.sub_le _ _).trans (card_le_card fun i hi =>
                  mem_filter.mpr ⟨mem_univ _, (Parity.Layers.mem_B.mp hi).1⟩)
            _ ≤ (univ : Finset (Parity.Site (dim a γ))).card := Parity.Layers.slice_card_le _ _
            _ = _ := by rw [card_univ, Parity.site_card]
        exact_mod_cast h3
      refine h2.trans ?_
      rw [mul_add, mul_one]
      exact le_add_of_nonneg_left (by positivity)
    · rw [add_zero, mul_comm]
      exact hd₀ _ (not_lt.mp hd)
  have hfew : ((univ.filter fun i : Site Q n => dim a (frame a b i) < d₀).card : ℝ) ≤
      ε/2 * (Fintype.card Q : ℝ) ^ n := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hn₀ n hn)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (card_le_card ?_) (mem_filter.mp hi).2⟩
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, frame_eq_a.mpr (Or.inl (mem_filter.mp hk).2)⟩
  calc _ ≤ 𝔼 w : Site Q n → Label, ∑ γ ∈ univ.image (frame (n := n) a b),
        ((∑ s ∈ range (dim a γ + 1), Parity.Layers.deficit (cubeLabels a b w γ) s : ℕ) : ℝ) :=
        expect_le_expect fun w _ => by exact_mod_cast deficit_sum_le H w M
    _ = ∑ γ ∈ univ.image (frame (n := n) a b), 𝔼 w : Site Q n → Label,
        ((∑ s ∈ range (dim a γ + 1), Parity.Layers.deficit (cubeLabels a b w γ) s : ℕ) : ℝ) :=
        expect_sum_comm _ _ _
    _ ≤ ∑ γ ∈ univ.image (frame (n := n) a b), 2 ^ dim a γ * v γ := sum_le_sum hone
    _ = ∑ i : Site Q n, v (frame a b i) := sum_cubes H v
    _ ≤ _ := by
        simp only [v]
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ← sum_filter,
          sum_const, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        linarith

end OddPowers
