import OddPowers.Blockwise
import OddPowers.Cube

/-!
# Cubes inside a power

Section 2.2 of the paper. The sites that agree after replacing `b` by `a` form a cube. `D` is
block triangular, and its diagonal blocks are the matrices of the strict order on the subsets of
a `d`-element set.
-/

set_option linter.unusedSectionVars false

namespace OddPowers

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- Replace the letter `b` by `a`. The sites with the same value form a cube. -/
def frame (a b : Q) (i : Site Q n) : Site Q n := fun k => if i k = b then a else i k

/-- The places of a cube at which the letter `a` or `b` is free. -/
def free (a : Q) (γ : Site Q n) : Finset (Fin n) := univ.filter fun k => γ k = a

/-- The dimension of a cube. -/
abbrev dim (a : Q) (γ : Site Q n) : ℕ := (free a γ).card

variable {T : Matrix Q Q F2} {ht : Q → ℕ} {a b : Q}

lemma Heights.isUp (H : Heights T ht a b) : Up T ht := H.up

/-- `D` is block triangular with respect to the cubes. -/
lemma frame_mono (H : Heights T ht a b) {i j : Site Q n} (hne : dmat T n i j ≠ 0) :
    frame a b i = frame a b j ∨ grade ht (frame a b i) < grade ht (frame a b j) := by
  have hle : ∀ k, ht (frame a b i k) ≤ ht (frame a b j k) := by
    intro k
    unfold frame
    rcases ((dmat_ne_zero H.isUp).mp hne).2 k with e | e
    · rw [e]
    · have h1 := H.up _ _ e
      have h2 := H.next
      split_ifs with h3 h4 h4
      · exact le_rfl
      · rw [h3] at h1; omega
      · rw [h4] at h1; omega
      · exact h1.le
  by_cases he : frame a b i = frame a b j
  · exact Or.inl he
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp he
    exact Or.inr (sum_lt_sum (fun k _ => hle k)
      ⟨k, mem_univ k, lt_of_le_of_ne (hle k) fun h => hk (H.injective h)⟩)

lemma frame_ne (H : Heights T ht a b) (i : Site Q n) (k : Fin n) : frame a b i k ≠ b := by
  unfold frame
  split_ifs with h
  · exact H.ne
  · exact h

lemma frame_eq_a {i : Site Q n} {k : Fin n} : frame a b i k = a ↔ i k = a ∨ i k = b := by
  unfold frame
  split_ifs with h <;> simp [h]

lemma frame_of_ne {i : Site Q n} {k : Fin n} (h : frame a b i k ≠ a) : i k = frame a b i k := by
  unfold frame at *
  split_ifs at * with h'
  · exact absurd rfl h
  · rfl

/-- The coordinates of a cube: the set of the free places with the letter `b`. -/
noncomputable def coord (a b : Q) (γ : Site Q n) (i : Site Q n) : Finset (Fin (dim a γ)) :=
  univ.filter fun l => i ((free a γ).equivFin.symm l) = b

lemma mem_coord {γ i : Site Q n} (k : free a γ) :
    (free a γ).equivFin k ∈ coord a b γ i ↔ i k = b := by
  simp [coord]

/-- The site of a cube with given coordinates. -/
noncomputable def ofCoord (a b : Q) (γ : Site Q n) (s : Finset (Fin (dim a γ))) : Site Q n :=
  fun k => if h : k ∈ free a γ then (if (free a γ).equivFin ⟨k, h⟩ ∈ s then b else a) else γ k

lemma frame_ofCoord (γ : Site Q n) (hγ : ∀ k, γ k ≠ b)
    (s : Finset (Fin (dim a γ))) : frame a b (ofCoord a b γ s) = γ := by
  funext k
  unfold frame ofCoord
  by_cases h : k ∈ free a γ
  · have h' : γ k = a := (mem_filter.mp h).2
    rw [dite_eq_left h, h']
    split_ifs with h1 h2 <;> simp_all
  · rw [dite_eq_right h, ite_eq_right (hγ k)]

/-- A cube is the set of the subsets of its free places. -/
noncomputable def cubeEquiv (H : Heights T ht a b) (γ : Site Q n) (hγ : ∀ k, γ k ≠ b) :
    {i : Site Q n // frame a b i = γ} ≃ Finset (Fin (dim a γ)) where
  toFun i := coord a b γ i.1
  invFun s := ⟨ofCoord a b γ s, frame_ofCoord γ hγ s⟩
  left_inv := by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    funext k
    change ofCoord a b γ (coord a b γ i) k = i k
    unfold ofCoord
    by_cases h : k ∈ free a γ
    · rw [dite_eq_left h]
      have h1 := mem_coord (b := b) (i := i) (⟨k, h⟩ : free a γ)
      have h2 : frame a b i k = a := by rw [hi]; exact (mem_filter.mp h).2
      rcases frame_eq_a.mp h2 with e | e
      · rw [ite_eq_right (fun h' => H.ne (e.symm.trans (h1.mp h'))), e]
      · rw [ite_eq_left (h1.mpr e), e]
    · rw [dite_eq_right h]
      have h2 : frame a b i k ≠ a := by
        rw [hi]
        exact fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
      rw [frame_of_ne h2, hi]
  right_inv := by
    intro s
    ext l
    obtain ⟨k, rfl⟩ := (free a γ).equivFin.surjective l
    rw [mem_coord]
    change ofCoord a b γ s k = b ↔ _
    unfold ofCoord
    rw [dite_eq_left k.2]
    by_cases h : (free a γ).equivFin k ∈ s
    · simp [h]
    · simp [h, H.ne]

/-- The diagonal blocks of `D`. -/
lemma block_apply (H : Heights T ht a b) (γ : Site Q n) (hγ : ∀ k, γ k ≠ b)
    (i j : {i : Site Q n // frame a b i = γ}) :
    dmat T n i.1 j.1 = if cubeEquiv H γ hγ i ⊂ cubeEquiv H γ hγ j then 1 else 0 := by
  have key : dmat T n i.1 j.1 ≠ 0 ↔ cubeEquiv H γ hγ i ⊂ cubeEquiv H γ hγ j := by
    rw [dmat_ne_zero H.isUp, Finset.ssubset_iff_subset_ne, (cubeEquiv H γ hγ).injective.ne_iff,
      and_comm, ← Subtype.coe_injective.ne_iff]
    refine and_congr_left fun _ => ⟨fun h l hl => ?_, fun h k => ?_⟩
    · obtain ⟨k, rfl⟩ := (free a γ).equivFin.surjective l
      have hi : i.1 k = b := (mem_coord k).mp hl
      refine (mem_coord k).mpr ?_
      rcases h k with e | e
      · rw [← e, hi]
      · have h1 := H.up _ _ e
        have h2 : frame a b j.1 k = a := by rw [j.2]; exact (mem_filter.mp k.2).2
        rcases frame_eq_a.mp h2 with e' | e'
        · rw [hi, e'] at h1
          exact absurd h1 (by have := H.next; omega)
        · exact e'
    · by_cases hk : k ∈ free a γ
      · have hk' : γ k = a := (mem_filter.mp hk).2
        have h1 : frame a b i.1 k = a := by rw [i.2, hk']
        have h2 : frame a b j.1 k = a := by rw [j.2, hk']
        rcases frame_eq_a.mp h1 with e | e
        · rcases frame_eq_a.mp h2 with e' | e'
          · exact Or.inl (e.trans e'.symm)
          · right
            rw [e, e', H.edge]
            exact one_ne_zero
        · left
          have := h ((mem_coord (b := b) (i := i.1) (⟨k, hk⟩ : free a γ)).mpr e)
          rw [e, (mem_coord (b := b) (i := j.1) (⟨k, hk⟩ : free a γ)).mp this]
      · left
        have hk' : γ k ≠ a := fun h' => hk (mem_filter.mpr ⟨mem_univ _, h'⟩)
        rw [frame_of_ne (a := a) (b := b) (i := i.1) (by rw [i.2]; exact hk'),
          frame_of_ne (a := a) (b := b) (i := j.1) (by rw [j.2]; exact hk'), i.2, j.2]
  split_ifs with h
  · exact F2.eq_one (key.mpr h)
  · exact not_not.mp (mt key.mp h)

lemma cube_card (H : Heights T ht a b) (γ : Site Q n) (hγ : ∀ k, γ k ≠ b) :
    (univ.filter fun i : Site Q n => frame a b i = γ).card = 2 ^ dim a γ := by
  rw [← Fintype.card_subtype, Fintype.card_congr (cubeEquiv H γ hγ)]
  simp

/-- The grade of a site of a cube is the grade of the cube plus the number of coordinates. -/
lemma grade_cube (H : Heights T ht a b) (γ : Site Q n) (i : Site Q n)
    (hi : frame a b i = γ) : grade ht i = grade ht γ + (coord a b γ i).card := by
  have h1 : (coord a b γ i).card = (univ.filter fun k => i k = b).card := by
    refine card_bij (fun l _ => ((free a γ).equivFin.symm l : Fin n)) ?_ ?_ ?_
    · intro l hl
      simpa [coord] using hl
    · intro l _ l' _ h
      exact (free a γ).equivFin.symm.injective (Subtype.ext h)
    · intro k hk
      have hk' : i k = b := (mem_filter.mp hk).2
      have hf : k ∈ free a γ := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [← hi]
        exact frame_eq_a.mpr (Or.inr hk')
      exact ⟨(free a γ).equivFin ⟨k, hf⟩, (mem_coord ⟨k, hf⟩).mpr hk', by simp⟩
  rw [h1, card_filter, grade, grade, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← hi]
  unfold frame
  split_ifs with h
  · rw [h, H.next]
  · rfl

/-- A sum over the cubes, weighted by their sizes, is a sum over the sites. -/
lemma sum_cubes (H : Heights T ht a b) (w : Site Q n → ℝ) :
    ∑ γ ∈ univ.image (frame (n := n) a b), (2:ℝ) ^ dim a γ * w γ =
      ∑ i : Site Q n, w (frame a b i) := by
  rw [← sum_fiberwise_of_maps_to (g := frame a b) (t := univ.image (frame (n := n) a b))
    (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun γ h => ?_
  have hγ : ∀ k, γ k ≠ b := by
    intro k
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact frame_ne H i k
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, cube_card H γ hγ,
    nsmul_eq_mul]
  push_cast
  rfl

end OddPowers
