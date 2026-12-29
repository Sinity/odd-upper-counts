import OddPowers.Blocks
import OddPowers.Deficit
import OddPowers.Exact

/-!
# The lower bound

Lemma 2.1(b) and the conclusion of Section 7.2 of the paper.
-/

set_option linter.unusedSectionVars false

namespace OddPowers

open Finset
open scoped BigOperators
open Parity.Labels (Label misses solutions targets)

/-- Jensen's inequality for the exponential function. -/
lemma exp_expect_le {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    Real.exp (𝔼 i, g i) ≤ 𝔼 i, Real.exp (g i) := by
  let m := 𝔼 i, g i
  have h : (𝔼 i, (g i - m + 1)) ≤ 𝔼 i, Real.exp (g i) / Real.exp m := by
    refine expect_le_expect fun i _ => ?_
    rw [← Real.exp_sub]
    exact Real.add_one_le_exp _
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, Fintype.expect_const,
    show (𝔼 i, g i) = m from rfl, sub_self, zero_add] at h
  simp only [div_eq_mul_inv, ← Finset.expect_mul] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at h
  exact h

/-- Lemma 2.1(b): valid vectors that violate few labels on average give many valid vectors. -/
lemma log_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (D : (ι → F2) →ₗ[F2] (ι → F2))
    (pick : (ι → Label) → (ι → F2)) (hpick : ∀ w, targets D (pick w)) (β : ℝ) :
    (Fintype.card ι : ℝ) * Real.log (3/2) ≤ Real.log ((solutions D).card : ℝ) +
      β * (𝔼 w, (misses D (pick w) w : ℝ)) + (Fintype.card ι : ℝ) * Real.exp (-β) / 2 := by
  let N := Fintype.card ι
  let g := fun w => (misses D (pick w) w : ℝ) * (-β)
  have hcard : Fintype.card (ι → Label) = 3 ^ N := by simp [N]
  have h1 : (3:ℝ) ^ N * Real.exp (𝔼 w, g w) ≤
      ((solutions D).card : ℝ) * (2 + Real.exp (-β)) ^ N := by
    have h := mul_le_mul_of_nonneg_left (exp_expect_le g)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (ι → Label)))
    rw [Fintype.card_mul_expect, hcard] at h
    push_cast at h
    apply h.trans
    simp only [g, Real.exp_natCast_mul]
    exact Parity.Labels.weighted_bound D (Real.exp (-β)) (Real.exp_pos _).le pick hpick
  have hf : (0:ℝ) < (solutions D).card := by
    have : (0 : ι → F2) ∈ solutions D := mem_filter.mpr ⟨mem_univ _, fun i => Or.inl rfl⟩
    exact_mod_cast card_pos.mpr ⟨_, this⟩
  have hl := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_pow] at hl
  unfold g at hl
  rw [← Finset.expect_mul] at hl
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (2 + Real.exp (-β))/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  rw [Real.log_div (by norm_num) (by norm_num)]
  change (N:ℝ) * _ ≤ _ + _ + (N:ℝ) * _ / 2
  nlinarith only [hl, mul_le_mul_of_nonneg_left hlog (show 0 ≤ (N:ℝ) by positivity)]

lemma rankEstimate : Parity.Layers.RankEstimate :=
  Parity.Incidence.rank_estimate (Parity.MonotoneLaw.kkl (Parity.Grid.kkl Parity.Fair.kkl))

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable {T : Matrix Q Q F2} {ht : Q → ℕ} {a b : Q}

/-- For most labels on average there is a valid vector that violates few of them. -/
theorem few_misses (H : Heights T ht a b) (τ : ℝ) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ pick : (Site Q n → Label) → (Site Q n → F2),
      (∀ w, targets (dmat T n).mulVecLin (pick w)) ∧
      (𝔼 w, (misses (dmat T n).mulVecLin (pick w) w : ℝ)) ≤ τ * (Fintype.card Q : ℝ) ^ n := by
  classical
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact zero_ne_one H.edge
  obtain ⟨s, hs, hne⟩ := exists_least_power T ht H.isUp hT0
  obtain ⟨α, β, δ, st⟩ := exists_steps H (Nat.succ_pos s) (fun e he => hne e (by omega)) hs.1.2
  obtain ⟨K, hK⟩ := exists_nat_gt (3 / τ)
  have hK' : (0:ℝ) < K := lt_trans (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  obtain ⟨n₁, h₁⟩ := exists_upper T ht H.isUp a b H.lt (s+1) (Nat.succ_pos s) α K hK0 (τ/30)
    (by positivity)
  obtain ⟨n₂, h₂⟩ := mean_deficit H rankEstimate (τ/12) (by positivity)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  obtain ⟨G, bad, up, hsub, hgood, hbad⟩ := h₁ n (le_of_max_le_left hn)
  let M := ∑ i : Site Q n, grade ht i
  have hdef := h₂ n (le_of_max_le_right hn) M
  have hguard := guard st H.injective up hsub hgood (M := M)
    (fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  choose pick hp hq using (fun w : Site Q n → Label => Descent.exists_word hguard hK0 w)
  refine ⟨pick, fun w i => hp w i, ?_⟩
  let N := (Fintype.card Q : ℝ) ^ n
  have hN : 0 ≤ N := by positivity
  let m := fun w => (misses (dmat T n).mulVecLin (pick w) w : ℝ)
  let d := fun w : Site Q n → Label =>
    ((∑ r ∈ range (M+1), Descent.deficit (dmat T n) (grade ht) w r : ℕ) : ℝ)
  have hpoint (w : Site Q n → Label) : (K:ℝ) * m w ≤ 4*K*d w + (N + 10*K*bad.card) := by
    have h := hq w
    rw [Fintype.card_fun, Fintype.card_fin, add_assoc] at h
    unfold m d N
    exact_mod_cast h
  have h := expect_le_expect (s := univ) (fun w _ => hpoint w)
  rw [← Finset.mul_expect, expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at h
  change (𝔼 w, d w) ≤ τ/12 * N at hdef
  change (bad.card : ℝ) ≤ τ/30 * N at hbad
  have he : 3 ≤ τ * K := by
    rw [div_lt_iff₀ hτ] at hK
    linarith
  change (𝔼 w, m w) ≤ τ * N
  apply le_of_mul_le_mul_left _ hK'
  nlinarith only [h, mul_le_mul_of_nonneg_left hdef hK'.le, mul_le_mul_of_nonneg_left hbad hK'.le,
    mul_le_mul_of_nonneg_right he hN]

lemma ncard_valid {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι F2) :
    Set.ncard {x : ι → F2 | ∀ i, x i * D.mulVec x i = 0} = (solutions D.mulVecLin).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [solutions, targets]

/-- The lower bound in Theorem 1.1 for a matrix with heights. -/
theorem lower_general (H : Heights T ht a b) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (3/2 - ε) ^ (Fintype.card Q ^ n) ≤
      (Set.ncard {x : Site Q n → F2 | ∀ i, x i * (dmat T n).mulVec x i = 0} : ℝ) := by
  classical
  let L := Real.log (3/2 - ε)
  let ζ := Real.log (3/2) - L
  have hζ : 0 < ζ := sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  obtain ⟨β, hβ, hsmall⟩ := ((Filter.eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hζ))).exists
  obtain ⟨n₀, h₀⟩ := few_misses H (ζ/(2*β)) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨pick, hp, hm⟩ := h₀ n hn
  have h1 := log_lower (dmat T n).mulVecLin pick hp β
  rw [Fintype.card_fun, Fintype.card_fin] at h1
  push_cast at h1
  let N := (Fintype.card Q : ℝ) ^ n
  have hN : 0 ≤ N := by positivity
  have h2 := mul_le_mul_of_nonneg_left hm hβ.le
  have h3 : β * (ζ/(2*β) * (Fintype.card Q : ℝ) ^ n) = ζ/2 * N := by
    simp only [N]
    field_simp
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left hsmall.le hN
  have hf : (0:ℝ) < (solutions (dmat T n).mulVecLin).card := by
    have : (0 : Site Q n → F2) ∈ solutions (dmat T n).mulVecLin :=
      mem_filter.mpr ⟨mem_univ _, fun i => Or.inl rfl⟩
    exact_mod_cast card_pos.mpr ⟨_, this⟩
  rw [ncard_valid]
  have h5 : N * L ≤ Real.log ((solutions (dmat T n).mulVecLin).card : ℝ) := by
    have : L = Real.log (3/2) - ζ := by simp only [ζ]; ring
    rw [this]
    change N * Real.log (3/2) ≤ _ + _ + N * Real.exp (-β) / 2 at h1
    linarith
  rw [← Real.exp_log hf]
  calc (3/2 - ε) ^ (Fintype.card Q ^ n) = Real.exp (N * L) := by
        rw [show N = ((Fintype.card Q ^ n : ℕ) : ℝ) by simp [N], Real.exp_natCast_mul,
          Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.mpr h5

end OddPowers
