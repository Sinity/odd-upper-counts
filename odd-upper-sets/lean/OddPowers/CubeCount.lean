import OddPowers.Cube
import OddPowers.Blockwise

/-!
# The affine count on one cube

Lemma 2.1(a) and Proposition 3.1 of the paper: on the Boolean lattice of dimension `d` the number
of `x` with `x i = 0` or `(D x) i + c i = 0` for all `i` is at most `(3/2)^V e^{o(V)}`, `V = 2^d`,
uniformly in `c`.
-/

namespace OddPowers

open Finset Filter
open Parity Parity.Labels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The affine system for the labels `w`. -/
def affineFibre (D : (ι → F2) →ₗ[F2] (ι → F2)) (c : ι → F2) (w : ι → Label) :
    Finset (ι → F2) :=
  univ.filter fun x => ∀ i, readout (x i) (D x i + c i) (w i) = rhs (w i)

lemma affineFibre_le (D : (ι → F2) →ₗ[F2] (ι → F2)) (c : ι → F2) (w : ι → Label) :
    (affineFibre D c w).card ≤ (fibre D 0 w).card := by
  by_cases h : (affineFibre D c w).Nonempty
  · obtain ⟨z, hz⟩ := h
    have hz' := (mem_filter.mp hz).2
    apply card_le_card_of_injOn (fun x => x - z)
    · intro x hx
      have hx' := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro i
      have sub (a b c d e : F2) (l : Label) :
          readout (a-c) (b-d) l = readout a (b+e) l - readout c (d+e) l := by
        unfold readout
        split_ifs <;> ring
      change readout ((x - z) i) (D (x - z) i) (w i) = 0
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, sub _ _ _ _ (c i), hx' i, hz' i, sub_self]
    · intro x _ y _ hxy
      exact sub_left_inj.mp hxy
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

/-- Lemma 2.1(a) with a constant vector `c`. -/
lemma affine_count_le (D : (ι → F2) →ₗ[F2] (ι → F2)) (c : ι → F2) :
    (univ.filter fun x : ι → F2 => ∀ i, x i = 0 ∨ D x i + c i = 0).card * 2 ^ Fintype.card ι ≤
      ∑ x : ι → F2, 3 ^ (zeroSites D x).card := by
  rw [← homogeneous_count]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun w _ => affineFibre_le D c w)
  have localCount : ∀ x y : F2, (∑ l : Label, if readout x y l = rhs l then 1 else 0) =
      if x = 0 ∨ y = 0 then (2 : ℕ) else 0 := by decide
  have hsum : ∑ w, (affineFibre D c w).card = ∑ x : ι → F2,
      ∏ i, (∑ l : Label, if readout (x i) (D x i + c i) l = rhs l then 1 else 0) := by
    simp only [affineFibre, Finset.card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : ∀ i, readout (x i) (D x i + c i) (w i) = rhs (w i)
    · rw [ite_eq_left h]
      symm
      exact prod_eq_one fun i _ => ite_eq_left (h i)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  rw [hsum, Finset.card_filter, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [localCount]
  by_cases h : ∀ i, x i = 0 ∨ D x i + c i = 0
  · rw [ite_eq_left h, one_mul]
    simp [h]
  · rw [ite_eq_right h, zero_mul]
    push Not at h
    obtain ⟨i, h1, h2⟩ := h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right (not_or.mpr ⟨h1, h2⟩))).symm

/-- The affine count on a cube is bounded by the partition function at `-log 2`. -/
lemma cube_count_le (d : ℕ) (c : Word d) :
    ((univ.filter fun x : Word d => ∀ i, x i = 0 ∨ Parity.D d x i + c i = 0).card : ℝ) ≤
      Support.partition d (-Real.log 2) := by
  have h := affine_count_le (Parity.D d) c
  rw [Support.sum_zero_sites] at h
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^Fintype.card (Parity.Site d) by positivity)
  calc
    _ ≤ ∑ T : Layers.Family d, (2:ℝ)^T.card * 2 ^ Support.r Tᶜ := by exact_mod_cast h
    _ = _ := by
      rw [Support.partition, sum_mul]
      refine Fintype.sum_bijective (fun T : Layers.Family d => Tᶜ)
        (Function.Involutive.bijective (fun T => compl_compl T)) _ _ fun T => ?_
      unfold Support.weight
      rw [mul_comm (-Real.log 2), Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num),
        inv_pow, ← card_add_card_compl T, pow_add]
      field_simp

open Support in
/-- Proposition 3.1 in the form (goal). The proof is that of `Parity.Support.upper_estimate`. -/
lemma partition_estimate (hk : Skip) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (ha2 : 2*a ≤ Real.log 2) :
    ∀ᶠ n : ℕ in atTop, Real.log (partition n (-Real.log 2)) / (2:ℝ)^n ≤ Real.log (3/2) + 300*a := by
  have hsq : a^2 ≤ a := by nlinarith
  have hcub : a^3 ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
  filter_upwards [eventually_gt_atTop 0, typical hk (2/a) (a^3) (by positivity) (by positivity),
    gap_small (a^3) (by positivity)] with n hn ht hg
  let z : Fin n := ⟨0,hn⟩
  have hp : 0 < (2:ℝ)^n := by positivity
  obtain ⟨v,hv,hv',hs,hdiff⟩ := first_point n ha
  have wv : Window v := ⟨by linarith,hv'.le⟩
  obtain ⟨d,hd,he⟩ := ht v wv hs
  rw [← loss_eq] at he
  obtain ⟨u,hu,hu',hsp⟩ := second_point ha v d he
  have wu : Window u := ⟨by linarith,by linarith⟩
  have h1 := pressure_bound wu z d hd
  have h2 := pair_error wv z d hd
  rw [← loss_eq] at h2
  have h3 := loss_shift wv hu'.le d
  have h4 := total_mono n hu.le
  have h5 := (Phi_mono d hu'.le).trans (Phi_bounds d v).2
  have h6 := (log_diff n wu.2).2
  have h8 := mul_le_mul_of_nonneg_right hcub hp.le
  have h9 := mul_le_mul_of_nonneg_right
    (show -Real.log 2 - u ≤ 2*a by linarith) hp.le
  rw [div_le_iff₀ hp]
  linarith only [h1,h2,h3,h4,h5,h6,h8,h9,hg v,hsp,he,hdiff,mul_pos ha hp]

lemma skip : Support.Skip :=
  MonotoneLaw.kkl_skip (MonotoneLaw.kkl (Grid.kkl Fair.kkl))

/-- The upper bound for all large cubes, uniformly in the constant vector. -/
theorem cube_upper (b : ℝ) (hb : Real.log (3/2) < b) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ c : Word d,
      ((univ.filter fun x : Word d => ∀ i, x i = 0 ∨ Parity.D d x i + c i = 0).card : ℝ) ≤
        Real.exp (b * 2 ^ d) := by
  let a := min 1 (min (Real.log 2 / 2) ((b - Real.log (3/2))/300))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := lt_min zero_lt_one (lt_min (by positivity)
    (div_pos (sub_pos.mpr hb) (by norm_num)))
  have haux : a ≤ min (Real.log 2 / 2) ((b - Real.log (3/2))/300) := min_le_right _ _
  obtain ⟨hl,hr⟩ := le_min_iff.mp haux
  obtain ⟨d₀, hd⟩ := eventually_atTop.mp
    (partition_estimate skip a ha (min_le_left _ _) (by linarith))
  refine ⟨d₀, fun d h c => (cube_count_le d c).trans ?_⟩
  have h1 := hd d h
  rw [div_le_iff₀ (by positivity)] at h1
  rw [← Real.log_le_iff_le_exp (Support.partition_pos _ _)]
  refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end OddPowers
