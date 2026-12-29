import OddPowers.GuardMove
import OddPowers.Density
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Lemma 7.2 of the paper: a sparse upper set

The paper takes a random collection of sets of places. Here the sets are disjoint blocks, as in the
Lean proof for families of sets: `G` consists of the sites for which all letters of one of the
blocks are at least as high as `b`. The choices below do not depend on `n`.
-/

set_option linter.unusedSectionVars false

namespace OddPowers

open Finset Filter

/-- The number and the size of the blocks. -/
lemma block_params (K : ℕ) (hK : 0 < K) (M q : ℝ) (hM : 0 < M) (hq : M < q) (η : ℝ) (hη : 0 < η) :
    ∃ h m : ℕ, 0 < h ∧ K * m * (M / q) ^ h ≤ η ∧
      K * Real.exp (-(m * (h * (M / q) ^ h / M))) ≤ η := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hq0 : 0 < q := hM.trans hq
  let c := η / K
  have hc : 0 < c := by positivity
  have l1 : Tendsto (fun h : ℕ => (M / q) ^ h) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hq0).mpr hq)
  have l2 : Tendsto (fun h : ℕ => (h : ℝ) * (c / (2 * M))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have l3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp l2
  obtain ⟨h, hh1, hh2, hh3⟩ := ((l1.eventually (gt_mem_nhds hc)).and
    ((l3.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 0))).exists
  let ρ := (M / q) ^ h
  have hρ : 0 < ρ := by positivity
  change ρ < c at hh1
  have h1 : 1 ≤ c / ρ := (one_le_div hρ).mpr hh1.le
  have h2 := Nat.floor_le (show 0 ≤ c / ρ by positivity)
  have h3 : c / ρ < 2 * (⌊c / ρ⌋₊ : ℝ) := by
    have h4 := Nat.lt_floor_add_one (c / ρ)
    have h5 : (1:ℝ) ≤ ⌊c / ρ⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr h1
    linarith
  refine ⟨h, ⌊c / ρ⌋₊, hh3, ?_, ?_⟩
  · rw [le_div_iff₀ hρ] at h2
    calc _ = K * ((⌊c / ρ⌋₊ : ℝ) * ρ) := by ring
      _ ≤ K * c := mul_le_mul_of_nonneg_left h2 hK'.le
      _ = η := by simp only [c]; field_simp
  · rw [div_lt_iff₀ hρ] at h3
    have h4 : (h:ℝ) * (c / (2 * M)) ≤ (⌊c / ρ⌋₊ : ℝ) * (h * ρ / M) := by
      calc (h:ℝ) * (c / (2 * M)) = (h / (2 * M)) * c := by ring
        _ ≤ (h / (2 * M)) * (2 * (⌊c / ρ⌋₊ : ℝ) * ρ) :=
          mul_le_mul_of_nonneg_left h3.le (by positivity)
        _ = _ := by field_simp
    calc _ ≤ K * Real.exp (-((h:ℝ) * (c / (2 * M)))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h4)) hK'.le
      _ ≤ K * c := mul_le_mul_of_nonneg_left hh2.le hK'.le
      _ = η := by simp only [c]; field_simp

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The letters that are at least as high as `b`. -/
def marked (ht : Q → ℕ) (b : Q) : Finset Q := univ.filter fun p => ht b ≤ ht p

/-- One letter `a`, all other letters marked. -/
def Near (ht : Q → ℕ) (a b : Q) {h : ℕ} (f : Fin h → Q) : Prop :=
  ∃ x, f x = a ∧ ∀ y, y ≠ x → f y ∈ marked ht b

open Classical in
lemma near_card (ht : Q → ℕ) (a b : Q) (hab : ht a < ht b) (h : ℕ) :
    h * (marked ht b).card ^ (h - 1) ≤ (univ.filter fun f : Fin h → Q => Near ht a b f).card := by
  let A : Fin h → Finset (Fin h → Q) := fun x =>
    Fintype.piFinset fun y => if y = x then {a} else marked ht b
  have ha : a ∉ marked ht b := by simp [marked, hab]
  have hA : ∀ x, (A x).card = (marked ht b).card ^ (h - 1) := by
    intro x
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ x), ite_eq_left rfl, card_singleton,
      one_mul, prod_congr rfl fun y hy => by rw [ite_eq_right (ne_of_mem_erase hy)], prod_const,
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
  have hdis : ((univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint A := by
    intro x _ x' _ hne
    refine Finset.disjoint_left.mpr fun f hf hf' => ?_
    have h1 := Fintype.mem_piFinset.mp hf x
    have h2 := Fintype.mem_piFinset.mp hf' x
    rw [ite_eq_left rfl, mem_singleton] at h1
    rw [ite_eq_right hne, h1] at h2
    exact ha h2
  calc h * (marked ht b).card ^ (h - 1) = ∑ x : Fin h, (A x).card := by simp [hA]
    _ = (univ.biUnion A).card := (card_biUnion hdis).symm
    _ ≤ _ := by
      apply card_le_card
      intro f hf
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp hf
      have hx' := Fintype.mem_piFinset.mp hx
      refine mem_filter.mpr ⟨mem_univ _, x, ?_, fun y hy => ?_⟩
      · simpa using hx' x
      · simpa [hy] using hx' y

open Classical in
/-- Lemma 7.2. -/
theorem exists_upper (T : Matrix Q Q F2) (ht : Q → ℕ) (hT : Up T ht) (a b : Q)
    (hab : ht a < ht b) (S : ℕ) (hS : 0 < S) (α : ℕ → Q) (K : ℕ) (hK : 0 < K) (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G bad : Finset (Site Q n),
      (∀ i ∈ G, ∀ j, dmat T n i j ≠ 0 → j ∈ G) ∧ G ⊆ bad ∧
      (∀ u, u ∉ bad → Good a b S α G K u) ∧
      (bad.card : ℝ) ≤ η * (Fintype.card Q : ℝ) ^ n := by
  have : Nonempty Q := ⟨a⟩
  let M := (marked ht b).card
  have hM0 : 0 < M := card_pos.mpr ⟨b, by simp [marked]⟩
  have hMq : M < Fintype.card Q := by
    rw [← card_univ]
    exact card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by
      have : a ∈ marked ht b := by rw [h]; exact mem_univ a
      simp only [marked, mem_filter, mem_univ, true_and] at this
      omega)
  have hq0 : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  obtain ⟨h, m, hh, hp1, hp2⟩ := block_params K hK M (Fintype.card Q) (by exact_mod_cast hM0)
    (by exact_mod_cast hMq) (η / 3) (by positivity)
  obtain ⟨L, hL⟩ := groups_contain (K := Fin K × Fin S) (fun x => α x.2) (η / 3) (by positivity)
  let I := ((Fin K × Fin m) × Fin h) ⊕ ((Fin K × Fin S) × Fin L)
  refine ⟨Fintype.card I, fun n hn => ?_⟩
  obtain ⟨e⟩ : Nonempty (I ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let e₁ : (Fin K × Fin m) × Fin h → Fin n := fun x => e (Sum.inl x)
  let e₂ : (Fin K × Fin S) × Fin L → Fin n := fun x => e (Sum.inr x)
  have he₁ : Function.Injective e₁ := e.injective.comp Sum.inl_injective
  have he₂ : Function.Injective e₂ := e.injective.comp Sum.inr_injective
  have he : ∀ x y, e₁ x ≠ e₂ y := fun x y h => Sum.inl_ne_inr (e.injective h)
  let G : Finset (Site Q n) := univ.filter fun i => ∃ B, ∀ x, i (e₁ (B, x)) ∈ marked ht b
  let N₁ : Finset (Site Q n) :=
    univ.filter fun i => ∃ t, ∀ l : Fin m, ¬ Near ht a b fun x => i (e₁ ((t, l), x))
  let N₂ : Finset (Site Q n) :=
    univ.filter fun i => ∃ κ : Fin K × Fin S, ∀ l, i (e₂ (κ, l)) ≠ α κ.2
  refine ⟨G, G ∪ (N₁ ∪ N₂), ?_, subset_union_left, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨B, hB⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, B, fun x => ?_⟩
    have h1 := (mem_filter.mp (hB x)).2
    exact mem_filter.mpr ⟨mem_univ _, h1.trans (dmat_le hT hj _)⟩
  · intro u hu
    simp only [mem_union, not_or] at hu
    obtain ⟨hu0, hu1, hu2⟩ := hu
    have hu1' : ∀ t, ∃ l : Fin m, Near ht a b fun x => u (e₁ ((t, l), x)) := by
      by_contra! hn
      exact hu1 (mem_filter.mpr ⟨mem_univ _, hn⟩)
    have hu2' : ∀ κ : Fin K × Fin S, ∃ l, u (e₂ (κ, l)) = α κ.2 := by
      by_contra! hn
      exact hu2 (mem_filter.mpr ⟨mem_univ _, hn⟩)
    choose l₁ x₁ hx₁ hx₁' using hu1'
    choose l₂ hl₂ using hu2'
    let p : Fin K → ℕ → Fin n := fun t l =>
      if hl : l - 1 < S ∧ l ≠ 0 then e₂ ((t, ⟨l - 1, hl.1⟩), l₂ (t, ⟨l - 1, hl.1⟩))
      else e₁ ((t, l₁ t), x₁ t)
    have p0 : ∀ t, p t 0 = e₁ ((t, l₁ t), x₁ t) := fun t => dite_eq_right (by simp)
    have pe : ∀ t l (hl : l < S), p t (l+1) = e₂ ((t, ⟨l, hl⟩), l₂ (t, ⟨l, hl⟩)) := by
      intro t l hl
      exact dite_eq_left ⟨by simpa using hl, by simp⟩
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · intro t t' l l' hl hl' heq
      rcases Nat.eq_zero_or_pos l with rfl | h1 <;> rcases Nat.eq_zero_or_pos l' with rfl | h2
      · rw [p0, p0] at heq
        have := he₁ heq
        simp only [Prod.mk.injEq] at this
        exact ⟨this.1.1, rfl⟩
      · obtain ⟨l', rfl⟩ : ∃ j, l' = j + 1 := ⟨l'-1, by omega⟩
        rw [p0, pe t' l' (by omega)] at heq
        exact absurd heq (he _ _)
      · obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l-1, by omega⟩
        rw [p0, pe t l (by omega)] at heq
        exact absurd heq.symm (he _ _)
      · obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l-1, by omega⟩
        obtain ⟨l', rfl⟩ : ∃ j, l' = j + 1 := ⟨l'-1, by omega⟩
        rw [pe t l (by omega), pe t' l' (by omega)] at heq
        have := he₂ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at this
        exact ⟨this.1.1, by omega⟩
    · intro t
      rw [p0]
      refine ⟨hx₁ t, mem_filter.mpr ⟨mem_univ _, (t, l₁ t), fun x => ?_⟩⟩
      by_cases hx : x = x₁ t
      · rw [hx, Function.update_self]
        simp [marked]
      · rw [Function.update_of_ne fun h' => hx (Prod.ext_iff.mp (he₁ h')).2]
        exact hx₁' t x hx
    · intro t l hl
      rw [pe t l hl]
      exact hl₂ (t, ⟨l, hl⟩)
    · intro t h'
      rw [← zero_add 1, pe t 0 hS] at h'
      obtain ⟨B, hB⟩ := (mem_filter.mp h').2
      refine hu0 (mem_filter.mpr ⟨mem_univ _, B, fun x => ?_⟩)
      have := hB x
      rwa [Function.update_of_ne (he _ _)] at this
  · -- the three proportions
    have hG : (G.card : ℝ) ≤ η / 3 * (Fintype.card Q : ℝ) ^ n := by
      have hone : ∀ B : Fin K × Fin m,
          ((univ.filter fun i : Site Q n => ∀ x, i (e₁ (B, x)) ∈ marked ht b).card : ℝ) =
            ((M:ℝ) / Fintype.card Q) ^ h * (Fintype.card Q : ℝ) ^ n := by
        intro B
        let e' : Unit × Fin h ↪ Fin n := ⟨fun x => e₁ (B, x.2), fun x y hxy => by
          have := he₁ hxy
          simp only [Prod.mk.injEq, true_and] at this
          exact Prod.ext rfl this⟩
        have hd := density_real e' (Fintype.piFinset fun _ : Fin h => marked ht b)
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Fintype.card_unit,
          pow_one] at hd
        simp only [Fintype.mem_piFinset, Unique.forall_iff (α := Unit)] at hd
        rw [div_pow]
        push_cast at hd
        exact hd
      have hsub : G ⊆ univ.biUnion fun B : Fin K × Fin m =>
          univ.filter fun i : Site Q n => ∀ x, i (e₁ (B, x)) ∈ marked ht b := by
        intro i hi
        obtain ⟨B, hB⟩ := (mem_filter.mp hi).2
        exact mem_biUnion.mpr ⟨B, mem_univ _, mem_filter.mpr ⟨mem_univ _, hB⟩⟩
      calc _ ≤ ((∑ B : Fin K × Fin m,
            (univ.filter fun i : Site Q n => ∀ x, i (e₁ (B, x)) ∈ marked ht b).card : ℕ) : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        _ = K * m * ((M:ℝ) / Fintype.card Q) ^ h * (Fintype.card Q : ℝ) ^ n := by
            rw [Nat.cast_sum]
            simp only [hone, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
            push_cast
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp1 (by positivity)
    have hN₁ : (N₁.card : ℝ) ≤ η / 3 * (Fintype.card Q : ℝ) ^ n := by
      let A : Finset (Fin h → Q) := univ.filter fun f => ¬ Near ht a b f
      have hA : (A.card : ℝ) / (Fintype.card Q : ℝ) ^ h ≤
          1 - h * ((M:ℝ) / Fintype.card Q) ^ h / M := by
        have h1 := near_card ht a b hab h
        have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin h → Q)))
          (fun f => Near ht a b f)
        rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h2
        have h3 : (A.card : ℝ) + h * (M:ℝ) ^ (h-1) ≤ (Fintype.card Q : ℝ) ^ h := by
          exact_mod_cast (by rw [← h2, add_comm]; exact Nat.add_le_add_right h1 _)
        have h4 : (M:ℝ) ^ h = M ^ (h-1) * M := by rw [← pow_succ, Nat.sub_add_cancel hh]
        have hM' : (0:ℝ) < M := by exact_mod_cast hM0
        rw [div_pow, h4, div_le_iff₀ (by positivity), sub_mul, one_mul]
        have h5 : (h:ℝ) * ((M:ℝ) ^ (h-1) * M / (Fintype.card Q : ℝ) ^ h) / M *
            (Fintype.card Q : ℝ) ^ h = h * (M:ℝ) ^ (h-1) := by field_simp
        rw [h5]
        linarith
      have hone : ∀ t : Fin K, ((univ.filter fun i : Site Q n =>
          ∀ l : Fin m, ¬ Near ht a b fun x => i (e₁ ((t, l), x))).card : ℝ) ≤
            Real.exp (-(m * (h * ((M:ℝ) / Fintype.card Q) ^ h / M))) * (Fintype.card Q : ℝ) ^ n := by
        intro t
        let e' : Fin m × Fin h ↪ Fin n := ⟨fun x => e₁ ((t, x.1), x.2), fun x y hxy => by
          have := he₁ hxy
          simp only [Prod.mk.injEq, true_and] at this
          exact Prod.ext this.1 this.2⟩
        have hd := density_real e' A
        rw [Fintype.card_fin, Fintype.card_fin] at hd
        simp only [A, mem_filter, mem_univ, true_and] at hd
        refine (le_of_eq hd).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        calc _ ≤ (1 - h * ((M:ℝ) / Fintype.card Q) ^ h / M) ^ m :=
              pow_le_pow_left₀ (by positivity) hA _
          _ ≤ (Real.exp (-(h * ((M:ℝ) / Fintype.card Q) ^ h / M))) ^ m :=
              pow_le_pow_left₀ (le_trans (by positivity) hA) (Real.one_sub_le_exp_neg _) _
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
      have hsub : N₁ ⊆ univ.biUnion fun t : Fin K => univ.filter fun i : Site Q n =>
          ∀ l : Fin m, ¬ Near ht a b fun x => i (e₁ ((t, l), x)) := by
        intro i hi
        obtain ⟨t, h'⟩ := (mem_filter.mp hi).2
        exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, h'⟩⟩
      calc _ ≤ ((∑ t : Fin K, (univ.filter fun i : Site Q n =>
            ∀ l : Fin m, ¬ Near ht a b fun x => i (e₁ ((t, l), x))).card : ℕ) : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _t : Fin K, Real.exp (-(m * (h * ((M:ℝ) / Fintype.card Q) ^ h / M))) *
              (Fintype.card Q : ℝ) ^ n := by
            rw [Nat.cast_sum]
            exact sum_le_sum fun t _ => hone t
        _ = K * Real.exp (-(m * (h * ((M:ℝ) / Fintype.card Q) ^ h / M))) *
              (Fintype.card Q : ℝ) ^ n := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hp2 (by positivity)
    have hN₂ : (N₂.card : ℝ) ≤ η / 3 * (Fintype.card Q : ℝ) ^ n := by
      have := hL n ⟨e₂, he₂⟩
      convert this
    have h1 : ((G ∪ (N₁ ∪ N₂)).card : ℝ) ≤ G.card + (N₁.card + N₂.card) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    linarith

end OddPowers
