import DescentParity.Twice

/-! # One side, then both sides

Steps (i) and (ii) in the end of the proof are one statement here, `one_side`. For small k the
bound 1 − η² on U_k replaces the remark on finitely many k, so that the constant is explicit. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace DescentParity
open Finset Real
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The number of all bits. -/
abbrev M (Ω : Type*) [Fintype Ω] [DecidableEq Ω] : ℕ := Fintype.card (Finset Ω)

lemma card_masks : ((univ : Finset (Finset Ω → Bool)).card : ℝ) = 2 ^ (M Ω) := by
  rw [card_univ, Fintype.card_fun, Fintype.card_bool]
  norm_cast

lemma theta_univ : theta (univ : Finset (Finset Ω → Bool)) = 0 := by
  rw [theta, card_masks, log_pow]
  have := log_two_pos.ne'
  field_simp
  ring

/-- Every nonempty set is active with probability at least η. -/
theorem active_often {V : Finset Ω} (hV : V.Nonempty) :
    eta * 2 ^ (M Ω) ≤ ((univ.filter fun x : Finset Ω → Bool => z x V = 1).card : ℝ) := by
  obtain ⟨i, hi⟩ := hV
  by_cases h1 : V = {i}
  · subst h1
    simp only [z_single, filter_true, card_masks]
    exact mul_le_of_le_one_left (by positivity) (by norm_num [eta])
  have hA : ({i} : Finset Ω) ⊂ V := (singleton_subset_iff.mpr hi).ssubset_of_ne (Ne.symm h1)
  have f := first_active (bySize Ω) univ V (fun A _ => A = {i}) (fun _ _ _ _ h => h)
    (fun A x h => ⟨h ▸ hA, bySize_blk, h ▸ z_single x i⟩)
  have all : (univ.filter (Hits fun (A : Finset Ω) (_ : Finset Ω → Bool) => A = {i})) = univ :=
    filter_true_of_mem fun x _ => ⟨{i}, rfl⟩
  have m := marks_sum (bySize Ω).inj (univ : Finset (Finset Ω → Bool))
  have t := theta_univ (Ω := Ω)
  rw [theta] at t
  rw [neg_div, ← sub_eq_add_neg, t, mul_zero, mul_zero] at m
  have none : (univ.filter (Near (bySize Ω) univ V fun A _ => A = {i})) = ∅ := by
    refine filter_eq_empty_iff.mpr ?_
    rintro x - ⟨A, _, X, hX, _⟩
    have := (single_le_sum (f := fun x => ((marks (bySize Ω).rank univ x).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ x)).trans m
    have : (marks (bySize Ω).rank univ x).card = 0 := by
      have h0 : ((marks (bySize Ω).rank univ x).card : ℝ) ≤ 0 := this
      exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    rw [card_eq_zero.mp this] at hX
    exact notMem_empty _ hX
  rwa [all, none, card_empty, Nat.cast_zero, add_zero, card_masks] at f

/-- Some element lies in a third of the sets. -/
lemma popular (T : Finset (Finset Ω)) (hT : ∀ V ∈ T, Fintype.card Ω ≤ 3 * V.card)
    (hk : 0 < Fintype.card Ω) : ∃ i, T.card ≤ 3 * (T.filter fun V => i ∈ V).card := by
  by_contra none
  push Not at none
  have swap : ∑ i, (T.filter fun V => i ∈ V).card = ∑ V ∈ T, V.card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  have h1 : ∑ i : Ω, 3 * (T.filter fun V => i ∈ V).card < ∑ _i : Ω, T.card :=
    sum_lt_sum_of_nonempty (card_pos.mp (by rwa [card_univ])) fun i _ => none i
  have h2 : ∑ _V ∈ T, Fintype.card Ω ≤ ∑ V ∈ T, 3 * V.card := sum_le_sum hT
  rw [← mul_sum, swap, sum_const, card_univ, smul_eq_mul] at h1
  rw [← mul_sum, sum_const, smul_eq_mul, mul_comm] at h2
  omega

/-- ε of the paper. -/
def eps : ℝ := eta ^ 2 / (12 * (1 + eta + eta ^ 2))

/-- Steps (i) and (ii). For every family T of sets of size at least k/3, the probability that
at most ε|T| of them are active is at most 2^(−2⁻³⁷ √(|T|/k³)). -/
theorem one_side (T : Finset (Finset Ω)) (hT : ∀ V ∈ T, Fintype.card Ω ≤ 3 * V.card)
    (hk : 4 ≤ Fintype.card Ω) :
    ((univ.filter fun x : Finset Ω → Bool =>
        ((T.filter fun V => z x V = 1).card : ℝ) ≤ eps * T.card).card : ℝ) ≤
      2 ^ (M Ω) * (2 : ℝ) ^ (-(1 / 2 ^ 37) * √((T.card : ℝ) / (Fintype.card Ω : ℝ) ^ 3)) := by
  set E := univ.filter fun x : Finset Ω → Bool =>
    ((T.filter fun V => z x V = 1).card : ℝ) ≤ eps * T.card with hE
  rcases E.eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  have n0 : (0 : ℝ) < E.card := by exact_mod_cast hne.card_pos
  have e0 := eta_pos
  obtain ⟨i, hi⟩ := popular T hT (by omega)
  have tw := twice E hne (T.filter fun V => i ∈ V) i fun V hV => (mem_filter.mp hV).2
  set k : ℝ := (Fintype.card Ω : ℝ) with hkd
  have k4 : (4 : ℝ) ≤ k := by rw [hkd]; exact_mod_cast hk
  have hi : (T.card : ℝ) ≤ 3 * (T.filter fun V => i ∈ V).card := by exact_mod_cast hi
  have few : ∑ V ∈ T.filter (fun V => i ∈ V), ((E.filter fun x => z x V = 1).card : ℝ) ≤
      eps * T.card * E.card := by
    calc ∑ V ∈ T.filter (fun V => i ∈ V), ((E.filter fun x => z x V = 1).card : ℝ)
        ≤ ∑ V ∈ T, ((E.filter fun x => z x V = 1).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ = ∑ x ∈ E, ((T.filter fun V => z x V = 1).card : ℝ) := by
          simp only [← sum_boole]
          exact sum_comm
      _ ≤ ∑ _x ∈ E, eps * T.card := sum_le_sum fun x hx => (mem_filter.mp hx).2
      _ = eps * T.card * E.card := by rw [sum_const, nsmul_eq_mul]; ring
  set t : ℝ := (T.card : ℝ) with ht
  set Θ := theta E with hΘ
  have T0 : 0 ≤ Θ := theta_nonneg E
  have eps1 : (1 + eta + eta ^ 2) * eps = eta ^ 2 / 12 := by
    rw [eps]; field_simp
  have main : eta ^ 2 / 12 * t ≤ K₀ * (k + 1) ^ 3 * Θ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ n0
    have a1 := mul_le_mul_of_nonneg_left few (show 0 ≤ 1 + eta + eta ^ 2 by positivity)
    have a2 : (1 + eta + eta ^ 2) * (eps * t * E.card) = eta ^ 2 / 12 * t * E.card := by
      rw [← eps1]; ring
    have a3 := mul_le_mul_of_nonneg_left hi (show 0 ≤ eta ^ 2 / 6 * E.card by positivity)
    linarith
  have cube : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr k4) (sub_nonneg.mpr k4),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr k4) (sub_nonneg.mpr k4)) (sub_nonneg.mpr k4)]
  have const : 24 * K₀ * (1 / 2 ^ 37) ^ 2 ≤ eta ^ 2 := by norm_num [K₀, eta]
  have K0 : 0 < K₀ := by rw [K₀]; positivity
  have k3 : 0 < k ^ 3 := by positivity
  have root : 1 / 2 ^ 37 * √(t / k ^ 3) ≤ Θ := by
    refine le_of_sq_le_sq ?_ T0
    rw [mul_pow, sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ k3]
    have b1 : eta ^ 2 / 12 * t ≤ K₀ * (2 * k ^ 3) * Θ ^ 2 :=
      main.trans (by gcongr)
    have b2 := mul_le_mul_of_nonneg_right const (show 0 ≤ t by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * K₀ by positivity)
    linarith
  have size : (E.card : ℝ) = 2 ^ (M Ω) * (2 : ℝ) ^ (-Θ) := by
    rw [← rpow_natCast, ← rpow_add (by norm_num), hΘ, theta]
    rw [show ((M Ω : ℕ) : ℝ) + -(Fintype.card (Finset Ω) - log E.card / log 2) =
      log E.card / log 2 by ring, rpow_def_of_pos (by norm_num),
      mul_div_cancel₀ _ log_two_pos.ne', exp_log n0]
  rw [size]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
  linarith

/-! ## Both sides -/

/-- Bits of the complements. -/
def flipped (x : Finset Ω → Bool) : Finset Ω → Bool := fun u => x uᶜ

/-- The event 𝓔 of (e:middle), for the sets V of size r. -/
def Middle (r : ℕ) (x : Finset Ω → Bool) : Prop :=
  ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z (flipped x) Vᶜ = 0

/-- The bits below r from x, all others from y. -/
def mix (r : ℕ) (x y : Finset Ω → Bool) : Finset Ω → Bool := fun u => if u.card < r then x u else y u

lemma mix_middle (r : ℕ) (x y : Finset Ω → Bool) : Middle r (mix r x y) ↔
    ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z (flipped y) Vᶜ = 0 := by
  refine forall_congr' fun V => imp_congr_right fun hV => ?_
  have h1 : z (mix r x y) V = z x V := z_congr V fun u hu => by
    have := card_lt_card hu
    simp only [mix, ite_eq_left (show u.card < r by omega)]
  have h2 : z (flipped (mix r x y)) Vᶜ = z (flipped y) Vᶜ := z_congr Vᶜ fun u hu => by
    have h3 : V ⊂ uᶜ := by
      have := compl_lt_compl_iff_lt.mpr (show u < Vᶜ from hu)
      rwa [compl_compl] at this
    have := card_lt_card h3
    simp only [flipped, mix, ite_eq_right (show ¬ uᶜ.card < r by omega)]
  rw [h1, h2]

/-- The two sides are independent. -/
theorem independent (r : ℕ) :
    ((univ.filter fun x : Finset Ω → Bool => Middle r x).card : ℝ) * 2 ^ (M Ω) =
      ∑ y : Finset Ω → Bool, ((univ.filter fun x : Finset Ω → Bool =>
        ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z y Vᶜ = 0).card : ℝ) := by
  have flip : Function.Involutive (flipped (Ω := Ω)) := fun x => by
    funext u
    simp only [flipped, compl_compl]
  have swap : Function.Involutive
      (fun p : (Finset Ω → Bool) × (Finset Ω → Bool) => (mix r p.1 p.2, mix r p.2 p.1)) := by
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_ <;> funext u <;> by_cases h : u.card < r <;> simp [mix, h]
  let g : (Finset Ω → Bool) × (Finset Ω → Bool) → ℝ := fun p => if Middle r p.1 then 1 else 0
  have e1 : ∑ p, g p = ((univ.filter fun x : Finset Ω → Bool => Middle r x).card : ℝ) * 2 ^ (M Ω) := by
    have inner : ∀ x, ∑ y, g (x, y) = 2 ^ (M Ω) * if Middle r x then 1 else 0 := by
      intro x
      change ∑ _y : Finset Ω → Bool, (if Middle r x then (1 : ℝ) else 0) = _
      rw [sum_const, nsmul_eq_mul, card_masks]
    rw [Fintype.sum_prod_type, sum_congr rfl fun x _ => inner x, ← mul_sum, sum_boole, mul_comm]
  have e2 : ∑ p, g p = ∑ p : (Finset Ω → Bool) × (Finset Ω → Bool),
      if ∀ V : Finset Ω, V.card = r → z p.1 V = 0 ∨ z (flipped p.2) Vᶜ = 0 then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp swap.toPerm g]
    refine sum_congr rfl fun p _ => ?_
    change (if Middle r (mix r p.1 p.2) then (1 : ℝ) else 0) = _
    simp only [mix_middle]
  rw [← e1, e2, Fintype.sum_prod_type_right]
  rw [← Equiv.sum_comp flip.toPerm (fun y : Finset Ω → Bool =>
    ((univ.filter fun x : Finset Ω → Bool =>
        ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z y Vᶜ = 0).card : ℝ))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_boole]
  rfl

/-- The bound for large k. -/
theorem middle_large (r : ℕ) (hk : 4 ≤ Fintype.card Ω) (h1 : Fintype.card Ω ≤ 3 * r)
    (h2 : Fintype.card Ω ≤ 3 * (Fintype.card Ω - r)) :
    ((univ.filter fun x : Finset Ω → Bool => Middle r x).card : ℝ) ≤ 2 ^ (M Ω) * (2 *
      (2 : ℝ) ^ (-(1 / 2 ^ 54) * √(((Fintype.card Ω).choose r : ℝ) / (Fintype.card Ω : ℝ) ^ 3))) := by
  have p0 : (0 : ℝ) < 2 ^ (M Ω) := by positivity
  refine le_of_mul_le_mul_right ?_ p0
  rw [independent]
  set k := Fintype.card Ω with hkd
  set s := √((k.choose r : ℝ) / (k : ℝ) ^ 3) with hs
  have s0 : 0 ≤ s := sqrt_nonneg _
  have e0 := eta_pos
  have eps0 : (1 / 2 ^ 17) ^ 2 ≤ eps := by norm_num [eps, eta]
  let A : Finset (Finset Ω) := powersetCard r univ
  let B : Finset (Finset Ω) := powersetCard (k - r) univ
  have hA : ∀ {V}, V ∈ A ↔ V.card = r := by simp [A, mem_powersetCard]
  have hB : ∀ {V}, V ∈ B ↔ V.card = k - r := by simp [B, mem_powersetCard]
  have cA : A.card = k.choose r := by rw [card_powersetCard, card_univ]
  have cB : B.card = k.choose r := by
    rw [card_powersetCard, card_univ, Nat.choose_symm (by omega)]
  let few : Finset (Finset Ω → Bool) := univ.filter fun y =>
    ((B.filter fun V => z y V = 1).card : ℝ) ≤ eps * B.card
  -- step (i)
  have i1 : (few.card : ℝ) ≤ 2 ^ (M Ω) *
      (2 : ℝ) ^ (-(1 / 2 ^ 37) * √((B.card : ℝ) / (k : ℝ) ^ 3)) :=
    one_side B (fun V hV => by rw [hB.mp hV]; exact h2) hk
  rw [cB, ← hs] at i1
  -- step (ii)
  have i2 : ∀ y ∉ few, ((univ.filter fun x : Finset Ω → Bool =>
      ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z y Vᶜ = 0).card : ℝ) ≤
      2 ^ (M Ω) * (2 : ℝ) ^ (-(1 / 2 ^ 54) * s) := by
    intro y hy
    simp only [few, mem_filter, mem_univ, true_and, not_le] at hy
    let T' := A.filter fun V => z y Vᶜ = 1
    have cT : (B.filter fun V => z y V = 1).card = T'.card := by
      refine card_bij (fun V _ => Vᶜ) ?_ ?_ ?_
      · intro V hV
        obtain ⟨a, b⟩ := mem_filter.mp hV
        refine mem_filter.mpr ⟨hA.mpr ?_, by rwa [compl_compl]⟩
        rw [card_compl, hB.mp a]
        omega
      · intro V _ V' _ e
        exact compl_injective e
      · intro V hV
        obtain ⟨a, b⟩ := mem_filter.mp hV
        refine ⟨Vᶜ, mem_filter.mpr ⟨hB.mpr ?_, b⟩, compl_compl V⟩
        rw [card_compl, hA.mp a]
    have o := one_side T' (fun V hV => by rw [hA.mp (mem_filter.mp hV).1]; exact h1) hk
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (o.trans ?_)
    · refine monotone_filter_right _ fun x _ hx => ?_
      have : (T'.filter fun V => z x V = 1) = ∅ := by
        refine filter_eq_empty_iff.mpr fun V hV h => ?_
        obtain ⟨a, b⟩ := mem_filter.mp hV
        rcases hx V (hA.mp a) with h' | h'
        · exact zero_ne_one (h'.symm.trans h)
        · exact zero_ne_one (h'.symm.trans b)
      change ((T'.filter fun V => z x V = 1).card : ℝ) ≤ eps * T'.card
      rw [this, card_empty, Nat.cast_zero]
      exact mul_nonneg (le_trans (by positivity) eps0) (Nat.cast_nonneg _)
    · refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) ?_) p0.le
      rw [cT, cB] at hy
      have root : 1 / 2 ^ 17 * s ≤ √((T'.card : ℝ) / (k : ℝ) ^ 3) := by
        refine le_sqrt_of_sq_le ?_
        rw [mul_pow, hs, sq_sqrt (by positivity), mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_right eps0 (Nat.cast_nonneg _)).trans hy.le
      have e : (1 : ℝ) / 2 ^ 54 * s = 1 / 2 ^ 37 * (1 / 2 ^ 17 * s) := by ring
      rw [neg_mul, neg_mul, e]
      exact neg_le_neg (mul_le_mul_of_nonneg_left root (by positivity))
  have all : ∀ y : Finset Ω → Bool, ((univ.filter fun x : Finset Ω → Bool =>
      ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z y Vᶜ = 0).card : ℝ) ≤
      (if y ∈ few then 2 ^ (M Ω) else 0) + 2 ^ (M Ω) * (2 : ℝ) ^ (-(1 / 2 ^ 54) * s) := by
    intro y
    by_cases hy : y ∈ few
    · rw [ite_eq_left hy, ← card_masks]
      refine (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_right ?_)
      positivity
    · rw [ite_eq_right hy, zero_add]
      exact i2 y hy
  refine (sum_le_sum fun y _ => all y).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_masks, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul]
  have mono : (2 : ℝ) ^ (-(1 / 2 ^ 37) * s) ≤ (2 : ℝ) ^ (-(1 / 2 ^ 54) * s) := by
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by norm_num) s0)
  have i1 : (few.card : ℝ) ≤ 2 ^ (M Ω) * (2 : ℝ) ^ (-(1 / 2 ^ 54) * s) :=
    i1.trans (mul_le_mul_of_nonneg_left mono p0.le)
  have := mul_le_mul_of_nonneg_right i1 p0.le
  linarith

/-- The bound for all k. A single set V of size r is active from both sides with
probability at least η². -/
theorem middle_small (r : ℕ) (h1 : 0 < r) (h2 : r < Fintype.card Ω) :
    ((univ.filter fun x : Finset Ω → Bool => Middle r x).card : ℝ) ≤
      2 ^ (M Ω) * (1 - eta ^ 2) := by
  have p0 : (0 : ℝ) < 2 ^ (M Ω) := by positivity
  have e0 := eta_pos
  refine le_of_mul_le_mul_right ?_ p0
  rw [independent]
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset Ω)) (n := r)
    (by rw [card_univ]; exact h2.le)
  have a1 := active_often (V := V) (card_pos.mp (by omega))
  have a2 := active_often (V := Vᶜ) (card_pos.mp (by rw [card_compl]; omega))
  set a : ℝ := ((univ.filter fun x : Finset Ω → Bool => z x V = 1).card : ℝ) with ha
  have each : ∀ y : Finset Ω → Bool, ((univ.filter fun x : Finset Ω → Bool =>
      ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z y Vᶜ = 0).card : ℝ) ≤
      2 ^ (M Ω) - if z y Vᶜ = 1 then a else 0 := by
    intro y
    by_cases h : z y Vᶜ = 1
    · rw [ite_eq_left h]
      have c := card_filter_add_card_filter_not (s := (univ : Finset (Finset Ω → Bool)))
        fun x => z x V = 1
      have c : a + (univ.filter fun x : Finset Ω → Bool => ¬ z x V = 1).card = 2 ^ (M Ω) := by
        rw [← card_masks, ← c, ha]
        push_cast
        rfl
      have : ((univ.filter fun x : Finset Ω → Bool =>
          ∀ V : Finset Ω, V.card = r → z x V = 0 ∨ z y Vᶜ = 0).card : ℝ) ≤
          (univ.filter fun x : Finset Ω → Bool => ¬ z x V = 1).card := by
        refine Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun x _ hx h' => ?_))
        rcases hx V hV with h'' | h''
        · exact zero_ne_one (h''.symm.trans h')
        · exact zero_ne_one (h''.symm.trans h)
      linarith
    · rw [ite_eq_right h, sub_zero, ← card_masks]
      exact Nat.cast_le.mpr (card_filter_le _ _)
  refine (sum_le_sum fun y _ => each y).trans ?_
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_masks, ← sum_filter, sum_const, nsmul_eq_mul]
  have := mul_le_mul a2 a1 (by positivity) (Nat.cast_nonneg _)
  linarith

/-- U_k ≤ 2^(−2⁻⁸⁵ √(N/k³)). -/
theorem middle_bound (r : ℕ) (hk : 4 ≤ Fintype.card Ω) (h1 : Fintype.card Ω ≤ 3 * r)
    (h2 : Fintype.card Ω ≤ 3 * (Fintype.card Ω - r)) :
    ((univ.filter fun x : Finset Ω → Bool => Middle r x).card : ℝ) ≤ 2 ^ (M Ω) *
      (2 : ℝ) ^ (-(1 / 2 ^ 85) * √(((Fintype.card Ω).choose r : ℝ) / (Fintype.card Ω : ℝ) ^ 3)) := by
  have p0 : (0 : ℝ) < 2 ^ (M Ω) := by positivity
  have large := middle_large r hk h1 h2
  have small := middle_small (Ω := Ω) r (by omega) (by omega)
  set s := √(((Fintype.card Ω).choose r : ℝ) / (Fintype.card Ω : ℝ) ^ 3) with hs
  have s0 : 0 ≤ s := sqrt_nonneg _
  rcases le_total (2 ^ 55) s with h | h
  · refine large.trans (mul_le_mul_of_nonneg_left ?_ p0.le)
    calc (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 ^ 54) * s) = (2 : ℝ) ^ (1 + -(1 / 2 ^ 54) * s) := by
          rw [rpow_add (by norm_num), rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · refine small.trans (mul_le_mul_of_nonneg_left ?_ p0.le)
    calc 1 - eta ^ 2 ≤ exp (-eta ^ 2) := by have := add_one_le_exp (-eta ^ 2); linarith
      _ ≤ exp (log 2 * (-(1 / 2 ^ 85) * s)) := by
          refine exp_le_exp.mpr ?_
          have l1 : log 2 ≤ 1 := by have := log_two_lt_d9; linarith
          have : log 2 * (1 / 2 ^ 85 * s) ≤ 1 * (1 / 2 ^ 85 * 2 ^ 55) := by gcongr
          norm_num [eta] at this ⊢
          linarith
      _ = _ := (rpow_def_of_pos (by norm_num) _).symm

end DescentParity
end
