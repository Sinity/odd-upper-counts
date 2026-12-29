import Mathlib

/-! # Reading random bits one after the other

`E` is a nonempty finite set of assignments `S → Bool`. The uniform distribution on `E` is
the ν of the paper. The bits are read in the order of an injective rank `ρ : S → ℕ`. The
assignments that agree with `x` on all bits read before the time `θ` form a class. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace DescentParity
open Finset
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- What is known at time θ. -/
def trunc (ρ : S → ℕ) (θ : ℕ) (x : S → Bool) : S → Bool := fun u => if ρ u < θ then x u else false

lemma trunc_eq {ρ : S → ℕ} {θ : ℕ} {x y : S → Bool} :
    trunc ρ θ y = trunc ρ θ x ↔ ∀ u, ρ u < θ → y u = x u := by
  constructor
  · intro h u hu
    simpa [trunc, hu] using congrFun h u
  · intro h
    funext u
    by_cases hu : ρ u < θ
    · simp [trunc, hu, h u hu]
    · simp [trunc, hu]

lemma trunc_mono {ρ : S → ℕ} {θ θ' : ℕ} (h : θ ≤ θ') {x y : S → Bool}
    (e : trunc ρ θ' y = trunc ρ θ' x) : trunc ρ θ y = trunc ρ θ x :=
  trunc_eq.mpr fun u hu => trunc_eq.mp e u (hu.trans_le h)

/-- The members of E that agree with x on the bits read before θ. -/
def cls (ρ : S → ℕ) (E : Finset (S → Bool)) (θ : ℕ) (x : S → Bool) : Finset (S → Bool) :=
  E.filter fun y => trunc ρ θ y = trunc ρ θ x

lemma mem_cls {ρ : S → ℕ} {E : Finset (S → Bool)} {θ : ℕ} {x y : S → Bool} :
    y ∈ cls ρ E θ x ↔ y ∈ E ∧ trunc ρ θ y = trunc ρ θ x := mem_filter

lemma cls_congr {ρ : S → ℕ} {E : Finset (S → Bool)} {θ : ℕ} {x y : S → Bool}
    (h : trunc ρ θ y = trunc ρ θ x) : cls ρ E θ y = cls ρ E θ x := by
  simp only [cls, h]

/-- The site v gets a mark: given the bits before it, one of the values of its bit has
conditional probability less than 1/4. -/
def mark (ρ : S → ℕ) (E : Finset (S → Bool)) (v : S) (x : S → Bool) : Prop :=
  ∃ b : Bool, 4 * ((cls ρ E (ρ v) x).filter fun y => y v = b).card < (cls ρ E (ρ v) x).card

lemma mark_congr {ρ : S → ℕ} {E : Finset (S → Bool)} {v : S} {x y : S → Bool}
    (h : trunc ρ (ρ v) y = trunc ρ (ρ v) x) : mark ρ E v y ↔ mark ρ E v x := by
  simp only [mark, cls_congr h]

/-- Averaging over what is known at time θ. -/
lemma sum_le_of_cls (ρ : S → ℕ) (D : Finset (S → Bool)) (θ : ℕ) (f g : (S → Bool) → ℝ)
    (h : ∀ x ∈ D, ∑ y ∈ cls ρ D θ x, f y ≤ ∑ y ∈ cls ρ D θ x, g y) :
    ∑ y ∈ D, f y ≤ ∑ y ∈ D, g y := by
  have maps : ∀ y ∈ D, trunc ρ θ y ∈ D.image (trunc ρ θ) := fun y hy => mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  exact h x hx

section step
variable {ρ : S → ℕ} (hρ : Function.Injective ρ) (E : Finset (S → Bool))

include hρ in
lemma cls_succ (v : S) (x : S → Bool) (b : Bool) :
    (cls ρ E (ρ v) x).filter (fun y => y v = b) = cls ρ E (ρ v + 1) (Function.update x v b) := by
  ext y
  simp only [mem_filter, mem_cls, and_assoc, trunc_eq]
  refine and_congr_right fun _ => ⟨fun ⟨h, hb⟩ u hu => ?_, fun h => ⟨fun u hu => ?_, ?_⟩⟩
  · rcases (Nat.lt_succ_iff.mp hu).lt_or_eq with hlt | heq
    · rw [Function.update_of_ne (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt), h u hlt]
    · rw [hρ heq, Function.update_self, hb]
  · have := h u (hu.trans (Nat.lt_succ_self _))
    rwa [Function.update_of_ne (fun e => by rw [e] at hu; exact lt_irrefl _ hu)] at this
  · simpa using h v (Nat.lt_succ_self _)

lemma cls_skip {θ : ℕ} (h : ∀ v, ρ v ≠ θ) (x : S → Bool) :
    cls ρ E (θ + 1) x = cls ρ E θ x := by
  ext y
  simp only [mem_cls, trunc_eq]
  refine and_congr_right fun _ => ⟨fun h' u hu => h' u (hu.trans (Nat.lt_succ_self _)),
    fun h' u hu => h' u ((Nat.lt_succ_iff.mp hu).lt_of_ne (h u))⟩

lemma card_two (C : Finset (S → Bool)) (v : S) (P : (S → Bool) → Prop) :
    (C.filter P).card = ((C.filter fun y => y v = true).filter P).card +
      ((C.filter fun y => y v = false).filter P).card := by
  rw [← card_filter_add_card_filter_not (s := C.filter P) (fun y => y v = true)]
  congr 2
  · ext y; simp only [mem_filter]; tauto
  · ext y; simp only [mem_filter, Bool.not_eq_true]; tauto

end step

/-- Induction from the last bit to the first. -/
lemma backward (ρ : S → ℕ) {P : ℕ → Prop} (last : ∀ θ, (∀ v, ρ v < θ) → P θ)
    (step : ∀ θ, P (θ + 1) → P θ) (θ : ℕ) : P θ := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ v, ρ v < m :=
    ⟨univ.sup ρ + 1, fun v => Nat.lt_succ_of_le (le_sup (f := ρ) (mem_univ v))⟩
  have base : ∀ j, P (m + θ - j) := by
    intro j
    induction j with
    | zero => exact last _ fun v => by have := hm v; omega
    | succ j ih =>
      by_cases h : m + θ - j = 0
      · rwa [show m + θ - (j + 1) = m + θ - j by omega]
      · exact step _ (by rwa [show m + θ - (j + 1) + 1 = m + θ - j by omega])
  simpa using base m

/-! ## Few sums vanish -/

/-- Go through the sites. A site v touches the sums in `N v`, at most two. For the last site
that touches a sum at most one value of the bit allows this sum to vanish. If no touching site
has a mark, every two sums that are touched after θ cost a factor 3/4 ≤ (7/8)². -/
theorem zero_run {J : Type*} [DecidableEq J] {ρ : S → ℕ} (hρ : Function.Injective ρ)
    (E : Finset (S → Bool)) (B : (S → Bool) → Prop) (N : S → Finset J)
    (two : ∀ v, (N v).card ≤ 2)
    (free : ∀ v, (N v).Nonempty → ∀ y ∈ E, B y → ¬ mark ρ E v y)
    (last : ∀ v, ∀ j ∈ N v, (∀ u, ρ v < ρ u → j ∉ N u) → ∀ y ∈ E, ∀ y' ∈ E, B y → B y' →
      trunc ρ (ρ v) y = trunc ρ (ρ v) y' → y v = y' v)
    (θ : ℕ) (x : S → Bool) :
    (((cls ρ E θ x).filter B).card : ℝ) ≤
      (7 / 8 : ℝ) ^ (((univ.filter fun v => θ ≤ ρ v).biUnion N).card) * (cls ρ E θ x).card := by
  revert x
  refine backward ρ (P := fun θ => ∀ x : S → Bool, (((cls ρ E θ x).filter B).card : ℝ) ≤
      (7 / 8 : ℝ) ^ (((univ.filter fun v => θ ≤ ρ v).biUnion N).card) * (cls ρ E θ x).card)
      ?_ ?_ θ
  · intro θ h x
    have : (univ.filter fun v => θ ≤ ρ v) = ∅ :=
      filter_eq_empty_iff.mpr fun v _ => not_le.mpr (h v)
    simp only [this, biUnion_empty, card_empty, pow_zero, one_mul]
    exact_mod_cast card_filter_le _ _
  · intro θ ih x
    by_cases hv : ∃ v, ρ v = θ
    swap
    · push Not at hv
      have e : (univ.filter fun v => θ ≤ ρ v) = univ.filter fun v => θ + 1 ≤ ρ v := by
        ext v
        have := hv v
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [e, ← cls_skip E hv]
      exact ih x
    obtain ⟨v, rfl⟩ := hv
    set C := cls ρ E (ρ v) x with hC
    set T := (univ.filter fun u => ρ v + 1 ≤ ρ u).biUnion N with hT
    have hsplit : (univ.filter fun u => ρ v ≤ ρ u).biUnion N = N v ∪ T := by
      ext j
      simp only [hT, mem_biUnion, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨u, hu, hj⟩
        rcases hu.lt_or_eq with h | h
        · exact Or.inr ⟨u, h, hj⟩
        · exact Or.inl (hρ h ▸ hj)
      · rintro (h | ⟨u, hu, hj⟩)
        · exact ⟨v, le_rfl, h⟩
        · exact ⟨u, by omega, hj⟩
    have part : ∀ b : Bool, ((((C.filter fun y => y v = b).filter B).card : ℕ) : ℝ) ≤
        (7 / 8 : ℝ) ^ T.card * (C.filter fun y => y v = b).card := by
      intro b
      rw [hC, cls_succ hρ E v x b]
      exact ih _
    have total : ((C.filter fun y => y v = true).card : ℝ) +
        (C.filter fun y => y v = false).card = C.card := by
      have := card_two C v (fun _ => True)
      simp only [filter_true] at this
      exact_mod_cast this.symm
    have both : ((C.filter B).card : ℝ) = ((C.filter fun y => y v = true).filter B).card +
        ((C.filter fun y => y v = false).filter B).card := by
      exact_mod_cast card_two C v B
    rw [hsplit]
    have q0 : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ T.card := by positivity
    by_cases hN : N v ⊆ T
    · rw [union_eq_right.mpr hN, both, ← total, mul_add]
      exact add_le_add (part true) (part false)
    obtain ⟨j, hj, hjT⟩ := not_subset.mp hN
    have hjl : ∀ u, ρ v < ρ u → j ∉ N u := fun u hu hju =>
      hjT (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, hju⟩)
    have hcard : (N v ∪ T).card ≤ T.card + 2 := by
      have := card_union_le (N v) T
      have := two v
      omega
    have hpow : (7 / 8 : ℝ) ^ T.card * (3 / 4) ≤ (7 / 8 : ℝ) ^ (N v ∪ T).card := by
      calc (7 / 8 : ℝ) ^ T.card * (3 / 4) ≤ (7 / 8 : ℝ) ^ T.card * (7 / 8) ^ 2 :=
            mul_le_mul_of_nonneg_left (by norm_num) q0
        _ = (7 / 8 : ℝ) ^ (T.card + 2) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    by_cases hne : (C.filter B).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp only [card_empty, Nat.cast_zero]
      positivity
    obtain ⟨y, hy⟩ := hne
    obtain ⟨hyC, hyB⟩ := mem_filter.mp hy
    obtain ⟨hyE, hyx⟩ := mem_cls.mp hyC
    have only : C.filter B = (C.filter fun z => z v = y v).filter B := by
      ext z
      simp only [mem_filter]
      constructor
      · rintro ⟨hz, hzB⟩
        obtain ⟨hzE, hzx⟩ := mem_cls.mp hz
        exact ⟨⟨hz, last v j hj hjl z hzE y hyE hzB hyB (hzx.trans hyx.symm)⟩, hzB⟩
      · rintro ⟨⟨hz, _⟩, hzB⟩
        exact ⟨hz, hzB⟩
    have nomark := free v ⟨j, hj⟩ y hyE hyB
    rw [mark_congr hyx] at nomark
    simp only [mark, not_exists, not_lt, ← hC] at nomark
    have q3 : ((C.filter fun z => z v = y v).card : ℝ) ≤ 3 / 4 * C.card := by
      have h1 := nomark (!(y v))
      have h2 : (C.card : ℝ) ≤ 4 * (C.filter fun z => z v = !(y v)).card := by exact_mod_cast h1
      cases h : y v <;> simp only [h, Bool.not_true, Bool.not_false] at h2 ⊢ <;> linarith
    rw [only]
    calc _ ≤ (7 / 8 : ℝ) ^ T.card * (C.filter fun z => z v = y v).card := part _
      _ ≤ (7 / 8 : ℝ) ^ T.card * (3 / 4 * C.card) := mul_le_mul_of_nonneg_left q3 q0
      _ = (7 / 8 : ℝ) ^ T.card * (3 / 4) * C.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)

end DescentParity
end
