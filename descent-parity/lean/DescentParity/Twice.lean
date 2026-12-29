import DescentParity.Spread

/-! # Reading the same bits twice

Lemma 4.3 (label l:twice), with all expectations multiplied by |E|. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace DescentParity
open Finset Real
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## The two orders -/

/-- First the sets outside `Blk` by size, then those in `Blk` by size. -/
def reading (Blk : Finset Ω → Prop) (up : ∀ u v, u ⊆ v → Blk u → Blk v) : Reading Ω where
  rank u := ((if Blk u then Fintype.card Ω + 1 else 0) + u.card) * Fintype.card (Finset Ω) +
    (Fintype.equivFin (Finset Ω) u).val
  inj u v h := by
    have hu := (Fintype.equivFin (Finset Ω) u).isLt
    have hv := (Fintype.equivFin (Finset Ω) v).isLt
    have := congrArg (· % Fintype.card (Finset Ω)) h
    simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
    exact (Fintype.equivFin (Finset Ω)).injective (Fin.ext this)
  Blk := Blk
  start s := (Fintype.card Ω + 1 + s) * Fintype.card (Finset Ω)
  sub u v h := by
    have hu := (Fintype.equivFin (Finset Ω) u).isLt
    have hc := card_lt_card h
    have hb : (if Blk u then Fintype.card Ω + 1 else 0) ≤ if Blk v then Fintype.card Ω + 1 else 0 := by
      by_cases hu : Blk u
      · simp [hu, up u v h.subset hu]
      · simp [hu]
    have := Nat.mul_le_mul_right (Fintype.card (Finset Ω)) (show
      (if Blk u then Fintype.card Ω + 1 else 0) + u.card + 1 ≤
        (if Blk v then Fintype.card Ω + 1 else 0) + v.card by omega)
    rw [Nat.add_mul _ 1] at this
    omega
  up := up
  spec u s := by
    have hu := (Fintype.equivFin (Finset Ω) u).isLt
    have hk : u.card ≤ Fintype.card Ω := card_le_univ u
    have key : ∀ a b : ℕ, a * Fintype.card (Finset Ω) + (Fintype.equivFin (Finset Ω) u).val <
        b * Fintype.card (Finset Ω) ↔ a < b := by
      intro a b
      constructor
      · intro h
        by_contra hab
        have := Nat.mul_le_mul_right (Fintype.card (Finset Ω)) (not_lt.mp hab)
        omega
      · intro h
        have := Nat.mul_le_mul_right (Fintype.card (Finset Ω)) (show a + 1 ≤ b from h)
        rw [Nat.add_mul] at this
        omega
    rw [key]
    by_cases h : Blk u
    · simp [h]
    · simp [h]
      omega

/-- The order by size. -/
def bySize (Ω : Type*) [Fintype Ω] [DecidableEq Ω] : Reading Ω :=
  reading (fun _ => True) fun _ _ _ _ => trivial

/-- The order in two blocks for the element i. -/
def twoBlocks (i : Ω) : Reading Ω := reading (fun u => i ∈ u) fun _ _ h hi => h hi

lemma twoBlocks_blk {i : Ω} {u : Finset Ω} : (twoBlocks i).Blk u ↔ i ∈ u := Iff.rfl

lemma bySize_blk {u : Finset Ω} : (bySize Ω).Blk u := trivial

attribute [irreducible] twoBlocks bySize

/-! ## Stop before the first active site of some kind -/

/-- Some site has the property q. -/
def Hits (q : Finset Ω → (Finset Ω → Bool) → Prop) (x : Finset Ω → Bool) : Prop := ∃ A, q A x

/-- Some site A has the property q, and there is a mark in F(A, V). -/
def Near (R : Reading Ω) (E : Finset (Finset Ω → Bool)) (V : Finset Ω)
    (q : Finset Ω → (Finset Ω → Bool) → Prop) (x : Finset Ω → Bool) : Prop :=
  ∃ A, q A x ∧ ∃ X ∈ marks R.rank E x, X ⊂ V ∧ (A \ X).card ≤ 1

theorem first_active (R : Reading Ω) (E : Finset (Finset Ω → Bool)) (V : Finset Ω)
    (q : Finset Ω → (Finset Ω → Bool) → Prop)
    (known : ∀ A x y, trunc R.rank (R.rank A) y = trunc R.rank (R.rank A) x → q A x → q A y)
    (good : ∀ A x, q A x → A ⊂ V ∧ R.Blk A ∧ z x A = 1) :
    eta * (E.filter (Hits q)).card ≤ (E.filter fun x => z x V = 1).card +
      (E.filter (Near R E V q)).card := by
  let stop : Finset Ω → (Finset Ω → Bool) → Prop := fun A x =>
    q A x ∧ ∀ A', R.rank A' < R.rank A → ¬ q A' x
  have first : ∀ x, (∃ A, q A x) → ∃ A, stop A x := by
    rintro x ⟨A, hA⟩
    obtain ⟨B, hB, hmin⟩ := exists_min_image (univ.filter fun A => q A x) R.rank
      ⟨A, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
    exact ⟨B, (mem_filter.mp hB).2, fun A' hA' h =>
      absurd (hmin A' (mem_filter.mpr ⟨mem_univ _, h⟩)) (not_le.mpr hA')⟩
  have s := stopping R.rank E stop (fun A y => z y V = 1 ∨
      ∃ X ∈ marks R.rank E y, X ⊂ V ∧ (A \ X).card ≤ 1) eta ?_ ?_ ?_
  · have e : (E.filter (Hits q)) = E.filter fun x => ∃ A, stop A x :=
      filter_congr fun x _ => ⟨first x, fun ⟨A, h⟩ => ⟨A, h.1⟩⟩
    have s' : eta * (E.filter fun x => ∃ A, stop A x).card ≤ ((E.filter fun x => ∃ A, stop A x ∧
        (z x V = 1 ∨ ∃ X ∈ marks R.rank E x, X ⊂ V ∧ (A \ X).card ≤ 1)).card : ℝ) := by
      convert s
    rw [e]
    refine s'.trans ?_
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((card_le_card fun x hx => ?_).trans (card_union_le _ _))
    obtain ⟨hE, A, hA, h⟩ := mem_filter.mp hx
    rcases h with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hE, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hE, A, hA.1, h⟩)
  · intro x _ A A' h h'
    rcases lt_trichotomy (R.rank A) (R.rank A') with l | l | l
    · exact absurd h.1 (h'.2 A l)
    · exact R.inj l
    · exact absurd h'.1 (h.2 A' l)
  · intro A x y e h
    exact ⟨known A x y e h.1, fun A' l h' =>
      h.2 A' l (known A' y x (trunc_mono l.le e).symm h')⟩
  · intro A x _ h
    obtain ⟨h1, h2, h3⟩ := good A x h.1
    convert spread E h1 h2 x h3

/-! ## Counting -/

lemma few_sets {S : Type*} [Fintype S] [DecidableEq S] (H : ℕ) :
    (univ.filter fun F : Finset S => F.card ≤ H).card ≤ (Fintype.card S + 1) ^ H := by
  induction H with
  | zero =>
    simp only [Nat.le_zero, card_eq_zero, pow_zero]
    exact card_le_one.mpr fun a ha b hb => by
      rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
  | succ H ih =>
    let g : Option S × Finset S → Finset S := fun p => p.1.elim p.2 fun a => insert a p.2
    have sub : (univ.filter fun F : Finset S => F.card ≤ H + 1) ⊆
        ((univ : Finset (Option S)) ×ˢ univ.filter fun F : Finset S => F.card ≤ H).image g := by
      intro F hF
      have hF := (mem_filter.mp hF).2
      rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact mem_image.mpr ⟨(none, ∅), by simp, rfl⟩
      · refine mem_image.mpr ⟨(some a, F.erase a), ?_, insert_erase ha⟩
        have := card_erase_of_mem ha
        simp only [mem_product, mem_univ, true_and, mem_filter]
        omega
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_product, card_univ, Fintype.card_option, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ ih

/-- The number of V with given X and Y. -/
lemma few_targets (T : Finset (Finset Ω)) (X Y : Finset Ω) :
    (T.filter fun V => X ⊆ V ∧ Y ⊆ V ∧ (V \ (X ∪ Y)).card ≤ 2).card ≤ (Fintype.card Ω + 1) ^ 2 := by
  refine le_trans ?_ (few_sets (S := Ω) 2)
  refine card_le_card_of_injOn (fun V => V \ (X ∪ Y)) ?_ ?_
  · intro V hV
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hV)).2.2.2⟩)
  · intro V hV V' hV' e
    obtain ⟨_, h1, h2, _⟩ := mem_filter.mp (mem_coe.mp hV)
    obtain ⟨_, h1', h2', _⟩ := mem_filter.mp (mem_coe.mp hV')
    simp only at e
    rw [← sdiff_union_of_subset (union_subset h1 h2), e,
      sdiff_union_of_subset (union_subset h1' h2')]

/-- The entropy of a function with at most m values is at most log m. -/
lemma entropy_values {X Y : Type*} [DecidableEq Y] (E : Finset X) (hE : E.Nonempty) (L : X → Y)
    (m : ℝ) (hm : ((E.image L).card : ℝ) ≤ m) :
    ∑ l ∈ E.image L, ((E.filter fun x => L x = l).card : ℝ) *
      (-log (E.filter fun x => L x = l).card) ≤ E.card * (log m - log E.card) := by
  have hn : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hi : (0 : ℝ) < (E.image L).card := by exact_mod_cast (hE.image L).card_pos
  have hm0 : 0 < m := hi.trans_le hm
  have total : ∑ l ∈ E.image L, ((E.filter fun x => L x = l).card : ℝ) = E.card := by
    exact_mod_cast (card_eq_sum_card_image L E).symm
  have each : ∀ l ∈ E.image L, ((E.filter fun x => L x = l).card : ℝ) *
      (log E.card - log m + -log (E.filter fun x => L x = l).card) ≤
      E.card / m - (E.filter fun x => L x = l).card := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    have ha : (0 : ℝ) < (E.filter fun y => L y = L x).card := by
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)
    set a : ℝ := ((E.filter fun y => L y = L x).card : ℝ)
    have h := log_le_sub_one_of_pos (show 0 < E.card / (m * a) by positivity)
    rw [log_div hn.ne' (by positivity), log_mul hm0.ne' ha.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h ha.le
    have e : a * (E.card / (m * a) - 1) = E.card / m - a := by field_simp
    rw [e] at h'
    linarith
  have s := sum_le_sum each
  rw [sum_sub_distrib, total, sum_const, nsmul_eq_mul] at s
  simp only [mul_add, sum_add_distrib] at s
  rw [← sum_mul, total] at s
  have : (E.image L).card * ((E.card : ℝ) / m) ≤ E.card := by
    rw [mul_div_assoc', div_le_iff₀ hm0, mul_comm]
    exact mul_le_mul_of_nonneg_left hm hn.le
  linarith

/-! ## The deficit Θ -/

/-- Θ = M − log₂ |E|, where M is the number of all bits. -/
def theta {S : Type*} [Fintype S] (E : Finset (S → Bool)) : ℝ :=
  Fintype.card S - log E.card / log 2

lemma log_two_pos : (0 : ℝ) < log 2 := log_pos (by norm_num)

lemma theta_nonneg {S : Type*} [Fintype S] [DecidableEq S] (E : Finset (S → Bool)) :
    0 ≤ theta E := by
  have h : (E.card : ℝ) ≤ 2 ^ Fintype.card S := by
    have := card_le_univ E
    rw [Fintype.card_fun, Fintype.card_bool] at this
    exact_mod_cast this
  rw [theta, sub_nonneg, div_le_iff₀ log_two_pos]
  rcases Nat.eq_zero_or_pos E.card with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) log_two_pos.le
  · have := log_le_log (by exact_mod_cast h0) h
    rwa [log_pow] at this

lemma marks_sum {S : Type*} [Fintype S] [DecidableEq S] {ρ : S → ℕ} (hρ : Function.Injective ρ)
    (E : Finset (S → Bool)) :
    ∑ y ∈ E, ((marks ρ E y).card : ℝ) ≤
      16 / 3 * (E.card * (Fintype.card S + -log E.card / log 2)) := by
  have h := marks_bound hρ E
  have l := log_two_pos
  have e : (E.card : ℝ) * (Fintype.card S * log 2 - log E.card) =
      log 2 * (E.card * (Fintype.card S + -log E.card / log 2)) := by
    field_simp
    ring
  rw [e, mul_comm (3 / 16 : ℝ), mul_assoc] at h
  have := le_of_mul_le_mul_left h l
  linarith

lemma by_value {X Y : Type*} [DecidableEq Y] (E : Finset X) (L : X → Y) (P : X → Prop)
    [DecidablePred P] :
    ((E.filter P).card : ℝ) =
      ∑ l ∈ E.image L, (((E.filter fun x => L x = l).filter P).card : ℝ) := by
  rw [card_eq_sum_card_fiberwise (f := L) (t := E.image L)
    fun x hx => mem_coe.mpr (mem_image_of_mem L (mem_filter.mp (mem_coe.mp hx)).1)]
  push_cast
  refine sum_congr rfl fun l _ => ?_
  congr 2
  ext x
  simp only [mem_filter]
  tauto

lemma eta_pos : 0 < eta := by norm_num [eta]

/-- The event in (e:first). An active B and a member X of the list cover V up to one element. -/
def First (L : (Finset Ω → Bool) → Finset (Finset Ω)) (V : Finset Ω) (x : Finset Ω → Bool) : Prop :=
  ∃ B, B ⊂ V ∧ z x B = 1 ∧ ∃ X ∈ L x, X ⊂ V ∧ (V \ (B ∪ X)).card ≤ 1

/-- The marks of the second reading, by size and given the value of the list. -/
def again (E : Finset (Finset Ω → Bool)) (L : (Finset Ω → Bool) → Finset (Finset Ω))
    (x : Finset Ω → Bool) : Finset (Finset Ω) :=
  marks (bySize Ω).rank (E.filter fun y => L y = L x) x

/-- X in the list and Y marked in the second reading cover V up to two elements. -/
def Second (E : Finset (Finset Ω → Bool)) (L : (Finset Ω → Bool) → Finset (Finset Ω))
    (V : Finset Ω) (x : Finset Ω → Bool) : Prop :=
  ∃ X ∈ L x, ∃ Y ∈ again E L x, X ⊆ V ∧ Y ⊆ V ∧ (V \ (X ∪ Y)).card ≤ 2

/-- First reading, in two blocks. -/
theorem first_reading (E : Finset (Finset Ω → Bool)) {V : Finset Ω} {i : Ω} (hiV : i ∈ V)
    (L : (Finset Ω → Bool) → Finset (Finset Ω)) (short : (Finset Ω → Bool) → Prop)
    (hL : ∀ x, short x → L x = marks (twoBlocks i).rank E x) :
    eta * (E.card - (E.filter fun x => z x V = 1).card) ≤ (E.filter fun x => z x V = 1).card +
      (((E.filter (First L V)).card : ℝ) + (E.filter fun x => ¬ short x).card) := by
  have fa := first_active (twoBlocks i) E V
    (fun A x => i ∈ A ∧ A ⊂ V ∧ z x A = 1 ∧ z x (V \ A) = 1) ?_ ?_
  · have some : (E.card : ℝ) - (E.filter fun x => z x V = 1).card ≤
        (E.filter (Hits fun A x => i ∈ A ∧ A ⊂ V ∧ z x A = 1 ∧ z x (V \ A) = 1)).card := by
      have c := card_filter_add_card_filter_not (s := E) fun x => z x V = 1
      have c : ((E.filter fun x => z x V = 1).card : ℝ) + (E.filter fun x => ¬ z x V = 1).card =
          E.card := by exact_mod_cast c
      have : ((E.filter fun x => ¬ z x V = 1).card : ℝ) ≤
          (E.filter (Hits fun A x => i ∈ A ∧ A ⊂ V ∧ z x A = 1 ∧ z x (V \ A) = 1)).card := by
        refine Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun x _ hx => ?_))
        obtain ⟨A, hA, h1, h2⟩ := split_point x (ne_empty_of_mem hiV)
          ((bit_cases _).resolve_right hx)
        by_cases hiA : i ∈ A
        · exact ⟨A, hiA, hA, h1, h2⟩
        · refine ⟨V \ A, mem_sdiff.mpr ⟨hiV, hiA⟩, ?_, h2, ?_⟩
          · exact sdiff_ssubset hA.subset (ne_empty_iff_nonempty.mp (z_ne h1))
          · rwa [Finset.sdiff_sdiff_eq_self hA.subset]
      linarith
    have into : ((E.filter (Near (twoBlocks i) E V fun A x =>
        i ∈ A ∧ A ⊂ V ∧ z x A = 1 ∧ z x (V \ A) = 1)).card : ℝ) ≤
        (E.filter (First L V)).card + (E.filter fun x => ¬ short x).card := by
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr ((card_le_card fun x hx => ?_).trans (card_union_le _ _))
      obtain ⟨hxE, A, ⟨hiA, hA, h1, h2⟩, X, hX, hXV, hc⟩ := mem_filter.mp hx
      by_cases c : short x
      · refine mem_union_left _ (mem_filter.mpr ⟨hxE, V \ A,
          sdiff_ssubset hA.subset ⟨i, hiA⟩, h2, X, by rw [hL x c]; exact hX, hXV, ?_⟩)
        refine (card_le_card fun j hj => ?_).trans hc
        obtain ⟨hjV, hj⟩ := mem_sdiff.mp hj
        simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at hj
        exact mem_sdiff.mpr ⟨hj.1 hjV, hj.2⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨hxE, c⟩)
    exact (mul_le_mul_of_nonneg_left some eta_pos.le).trans (fa.trans (add_le_add le_rfl into))
  · rintro A x y e ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [Reading.z_known e fun u hu => (twoBlocks i).sub u A hu, h3]
    · have : ∀ u, u ⊂ V \ A → (twoBlocks i).rank u < (twoBlocks i).rank A := by
        intro u hu
        have s1 : (twoBlocks i).rank u < (twoBlocks i).start 0 :=
          ((twoBlocks i).spec u 0).mpr fun hb =>
            absurd h1 (mem_sdiff.mp (hu.subset (twoBlocks_blk.mp hb))).2
        have b : (twoBlocks i).Blk A := twoBlocks_blk.mpr h1
        have s2 : (twoBlocks i).start 0 ≤ (twoBlocks i).rank A :=
          not_lt.mp fun hlt => Nat.not_lt_zero A.card (((twoBlocks i).spec A 0).mp hlt b)
        exact s1.trans_le s2
      rw [Reading.z_known e this, h4]
  · rintro A x ⟨h1, h2, h3, _⟩
    exact ⟨h2, twoBlocks_blk.mpr h1, h3⟩

/-- Second reading, by size, for each value of the list. -/
theorem second_reading (E : Finset (Finset Ω → Bool)) (V : Finset Ω)
    (L : (Finset Ω → Bool) → Finset (Finset Ω)) :
    eta * ((E.filter (First L V)).card : ℝ) ≤
      (E.filter fun x => z x V = 1).card + (E.filter (Second E L V)).card := by
  rw [by_value E L (First L V), by_value E L (fun x => z x V = 1), by_value E L (Second E L V),
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  have fa := first_active (bySize Ω) (E.filter fun x => L x = l) V
    (fun B x => B ⊂ V ∧ z x B = 1 ∧ ∃ X ∈ l, X ⊂ V ∧ (V \ (B ∪ X)).card ≤ 1) ?_ ?_
  · refine le_trans (le_of_eq ?_) (fa.trans (add_le_add le_rfl (Nat.cast_le.mpr
      (card_le_card fun x hx => ?_))))
    · refine congrArg (fun c : ℕ => eta * (c : ℝ)) (congrArg card (filter_congr fun x hx => ?_))
      rw [First, Hits, (mem_filter.mp hx).2]
    · obtain ⟨hxE, B, ⟨hB, _, X, hX, hXV, hc⟩, Y, hY, hYV, hc'⟩ := mem_filter.mp hx
      have hL := (mem_filter.mp hxE).2
      refine mem_filter.mpr ⟨hxE, X, by rw [hL]; exact hX, Y, ?_, hXV.subset, hYV.subset, ?_⟩
      · rw [again, hL]; exact hY
      · have : V \ (X ∪ Y) ⊆ V \ (B ∪ X) ∪ B \ Y := by
          intro j hj
          simp only [mem_union, mem_sdiff, not_or] at hj ⊢
          tauto
        have := (card_le_card this).trans (card_union_le _ _)
        omega
  · rintro B x y e ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [Reading.z_known e fun u hu => (bySize Ω).sub u B hu, h2], h3⟩
  · rintro B x ⟨h1, h2, _⟩
    exact ⟨h1, bySize_blk, h2⟩

/-- The expected number of marks in the second reading. -/
theorem second_marks (E : Finset (Finset Ω → Bool)) (hE : E.Nonempty)
    (L : (Finset Ω → Bool) → Finset (Finset Ω)) {h : ℝ} (h0 : 0 ≤ h)
    (Lcard : ∀ x, ((L x).card : ℝ) ≤ h) :
    ∑ x ∈ E, ((again E L x).card : ℝ) ≤
      16 / 3 * (E.card * (theta E + ((Fintype.card Ω : ℝ) + 1) * h)) := by
  set k : ℝ := (Fintype.card Ω : ℝ) with hk
  have maps : ∀ x ∈ E, L x ∈ E.image L := fun x hx => mem_image_of_mem L hx
  rw [← sum_fiberwise_of_maps_to maps]
  have each : ∀ l ∈ E.image L, ∑ x ∈ E.filter (fun x => L x = l), ((again E L x).card : ℝ) ≤
      16 / 3 * (((E.filter fun x => L x = l).card : ℝ) * Fintype.card (Finset Ω) +
        (E.filter fun x => L x = l).card * (-log (E.filter fun x => L x = l).card) / log 2) := by
    intro l _
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      ((marks_sum (bySize Ω).inj (E.filter fun x => L x = l)).trans (le_of_eq ?_))
    · rw [again, (mem_filter.mp hx).2]
    · ring
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_div]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have total : ∑ l ∈ E.image L, ((E.filter fun x => L x = l).card : ℝ) = E.card := by
    exact_mod_cast (card_eq_sum_card_image L E).symm
  have values : ((E.image L).card : ℝ) ≤ (2 : ℝ) ^ ((k + 1) * h) := by
    have c1 : (E.image L).card ≤ (Fintype.card (Finset Ω) + 1) ^ ⌊h⌋₊ := by
      refine (card_le_card fun l hl => ?_).trans (few_sets (S := Finset Ω) ⌊h⌋₊)
      obtain ⟨x, _, rfl⟩ := mem_image.mp hl
      exact mem_filter.mpr ⟨mem_univ _, Nat.le_floor (Lcard x)⟩
    have c2 : Fintype.card (Finset Ω) + 1 ≤ 2 ^ (Fintype.card Ω + 1) := by
      rw [Fintype.card_finset, pow_succ]
      have := Nat.one_le_two_pow (n := Fintype.card Ω)
      omega
    have c3 : ((E.image L).card : ℝ) ≤ ((2 : ℝ) ^ (Fintype.card Ω + 1)) ^ ⌊h⌋₊ := by
      exact_mod_cast c1.trans (Nat.pow_le_pow_left c2 _)
    refine c3.trans ?_
    rw [← pow_mul, ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le h0) (by positivity)
  have ent := entropy_values E hE L _ values
  rw [log_rpow (by norm_num)] at ent
  have ent := div_le_div_of_nonneg_right ent log_two_pos.le
  rw [total]
  refine (add_le_add le_rfl ent).trans (le_of_eq ?_)
  rw [theta]
  have := log_two_pos.ne'
  field_simp
  ring

/-- Double counting of the targets V with given X and Y. -/
theorem count_targets (E : Finset (Finset Ω → Bool)) (T : Finset (Finset Ω))
    (L : (Finset Ω → Bool) → Finset (Finset Ω)) {h : ℝ} (Lcard : ∀ x, ((L x).card : ℝ) ≤ h) :
    ∑ V ∈ T, ((E.filter (Second E L V)).card : ℝ) ≤
      ((Fintype.card Ω : ℝ) + 1) ^ 2 * h * ∑ x ∈ E, ((again E L x).card : ℝ) := by
  have swap : ∑ V ∈ T, ((E.filter (Second E L V)).card : ℝ) =
      ∑ x ∈ E, ((T.filter fun V => Second E L V x).card : ℝ) := by
    simp only [← sum_boole]
    exact sum_comm
  rw [swap, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have sub : (T.filter fun V => Second E L V x) ⊆ (L x ×ˢ again E L x).biUnion fun p =>
      T.filter fun V => p.1 ⊆ V ∧ p.2 ⊆ V ∧ (V \ (p.1 ∪ p.2)).card ≤ 2 := by
    intro V hV
    obtain ⟨hVT, X, hX, Y, hY, h1⟩ := mem_filter.mp hV
    exact mem_biUnion.mpr ⟨(X, Y), mem_product.mpr ⟨hX, hY⟩, mem_filter.mpr ⟨hVT, h1⟩⟩
  have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun p _ => few_targets T p.1 p.2)
  rw [card_product] at c
  have c : ((T.filter fun V => Second E L V x).card : ℝ) ≤
      (L x).card * (again E L x).card * ((Fintype.card Ω : ℝ) + 1) ^ 2 := by
    exact_mod_cast c
  refine c.trans ?_
  have := mul_le_mul_of_nonneg_right (Lcard x)
    (show (0 : ℝ) ≤ (again E L x).card * ((Fintype.card Ω : ℝ) + 1) ^ 2 by positivity)
  linarith

/-- The constant C of Lemma 4.3. -/
def K₀ : ℝ := 512 / (9 * eta) * (1 + 32 / (3 * eta))

/-- Lemma 4.3. -/
theorem twice (E : Finset (Finset Ω → Bool)) (hE : E.Nonempty) (T : Finset (Finset Ω)) (i : Ω)
    (hi : ∀ V ∈ T, i ∈ V) :
    eta ^ 2 / 2 * T.card * E.card ≤
      (1 + eta + eta ^ 2) * ∑ V ∈ T, ((E.filter fun x => z x V = 1).card : ℝ) +
        K₀ * ((Fintype.card Ω : ℝ) + 1) ^ 3 * theta E ^ 2 * E.card := by
  have e0 := eta_pos
  have T0 := theta_nonneg E
  have n0 : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have thetaE : (E.card : ℝ) * (Fintype.card (Finset Ω) + -log E.card / log 2) =
      E.card * theta E := by
    rw [theta]; ring
  set Θ := theta E with hΘ
  set k : ℝ := (Fintype.card Ω : ℝ) with hk
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  set h : ℝ := 32 / 3 * Θ / eta with hh
  have h0 : 0 ≤ h := by positivity
  let short : (Finset Ω → Bool) → Prop := fun x =>
    ((marks (twoBlocks i).rank E x).card : ℝ) ≤ h
  let L : (Finset Ω → Bool) → Finset (Finset Ω) := fun x =>
    if short x then marks (twoBlocks i).rank E x else ∅
  have Lcard : ∀ x, ((L x).card : ℝ) ≤ h := by
    intro x
    by_cases c : short x
    · simp only [L, ite_eq_left c]; exact c
    · simp only [L, ite_eq_right c, card_empty, Nat.cast_zero]; exact h0
  -- the list is rarely replaced
  have large : ((E.filter fun x => ¬ short x).card : ℝ) ≤ eta / 2 * E.card := by
    have m := marks_sum (twoBlocks i).inj E
    rw [thetaE] at m
    set F := E.filter fun x => ¬ short x with hF
    have low : ∑ x ∈ F, ((marks (twoBlocks i).rank E x).card : ℝ) ≤ 16 / 3 * (E.card * Θ) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _).trans m
    rcases T0.lt_or_eq with pos | zero
    · have a : (F.card : ℝ) * h ≤ 16 / 3 * (E.card * Θ) := by
        refine le_trans ?_ low
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun x hx => (not_le.mp (mem_filter.mp hx).2).le
      have hpos : 0 < h := by positivity
      rw [← le_div_iff₀ hpos] at a
      refine a.trans (le_of_eq ?_)
      rw [hh]
      field_simp
      ring
    · have F0 : F = ∅ := by
        refine filter_eq_empty_iff.mpr fun x hx => not_not.mpr ?_
        rw [← zero, mul_zero, mul_zero] at m
        exact ((single_le_sum (f := fun x => ((marks (twoBlocks i).rank E x).card : ℝ))
          (fun _ _ => Nat.cast_nonneg _) hx).trans m).trans h0
      rw [F0, card_empty, Nat.cast_zero]
      positivity
  let a : Finset Ω → ℝ := fun V => ((E.filter fun x => z x V = 1).card : ℝ)
  have both : ∀ V ∈ T, eta ^ 2 / 2 * E.card ≤
      (1 + eta + eta ^ 2) * a V + (E.filter (Second E L V)).card := by
    intro V hV
    have s1 : eta * (E.card - a V) ≤ a V + (((E.filter (First L V)).card : ℝ) + eta / 2 * E.card) :=
      (first_reading E (hi V hV) L short fun x c => ite_eq_left c).trans
        (add_le_add le_rfl (add_le_add le_rfl large))
    have s2 : eta * ((E.filter (First L V)).card : ℝ) ≤ a V + (E.filter (Second E L V)).card :=
      second_reading E V L
    have s3 : eta / 2 * E.card - (1 + eta) * a V ≤ ((E.filter (First L V)).card : ℝ) := by linarith
    have := (mul_le_mul_of_nonneg_left s3 e0.le).trans s2
    linarith
  have s := sum_le_sum both
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at s
  have Ksum := second_marks E hE L h0 Lcard
  have step3 := count_targets E T L Lcard
  rw [← hk, ← hΘ] at Ksum
  rw [← hk] at step3
  have last : (k + 1) ^ 2 * h * ∑ x ∈ E, ((again E L x).card : ℝ) ≤
      K₀ * (k + 1) ^ 3 * Θ ^ 2 * E.card := by
    refine (mul_le_mul_of_nonneg_left Ksum (by positivity)).trans ?_
    have le1 : Θ + (k + 1) * h ≤ (k + 1) * (Θ * (1 + 32 / (3 * eta))) := by
      have : (k + 1) * h = (k + 1) * (Θ * (32 / (3 * eta))) := by
        rw [hh]; field_simp
      rw [this]
      nlinarith [mul_nonneg k0 T0]
    calc (k + 1) ^ 2 * h * (16 / 3 * (E.card * (Θ + (k + 1) * h)))
        ≤ (k + 1) ^ 2 * h * (16 / 3 * (E.card * ((k + 1) * (Θ * (1 + 32 / (3 * eta)))))) := by
          gcongr
      _ = K₀ * (k + 1) ^ 3 * Θ ^ 2 * E.card := by
          rw [K₀, hh]
          field_simp
          ring
  have := step3.trans last
  calc eta ^ 2 / 2 * T.card * E.card = T.card * (eta ^ 2 / 2 * E.card) := by ring
    _ ≤ _ := s
    _ ≤ _ := add_le_add le_rfl this

end DescentParity
end
