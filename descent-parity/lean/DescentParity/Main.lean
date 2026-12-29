import DescentParity.Statement
import DescentParity.Middle

/-! # Theorem 1.1 (label t:half)

The definitions of `Statement.lean` agree with those of `Stanley.lean`. Then the bound. -/

noncomputable section
namespace DescentParity
open Finset

/-! ## Definitions -/

lemma ones_eq (n : ℕ) : ones n = (StanleyBits.bits n).card := by
  rw [StanleyBits.bits, List.toFinset_card_of_nodup Nat.bitIndices_nodup, ones]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    rw [Nat.digits_def' (by norm_num) h]
    have ih := ih (n / 2) (by omega)
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * m / 2 = m by omega] at ih ⊢
      rw [show 2 * m % 2 = 0 by omega, Nat.bitIndices_two_mul, List.length_map, ← ih]
      simp
    · rw [show (2 * m + 1) / 2 = m by omega] at ih ⊢
      rw [show (2 * m + 1) % 2 = 1 by omega, Nat.bitIndices_two_mul_add_one, List.length_cons,
        List.length_map, ← ih]
      simp

/-- One-line notation. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i).val

lemma word_desc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Stanley.desc (word σ) = descentSet σ := by
  ext i
  have len : (word σ).length = n := List.length_ofFn
  simp only [Stanley.desc, descentSet, mem_filter, mem_Ico, mem_Icc, len]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    rw [dite_eq_left h2] at h
    simp only [word, List.getElem_ofFn] at h
    exact ⟨⟨h1, by omega⟩, ⟨i - 1, by omega⟩, ⟨i, h2⟩, by simp only; omega, rfl, h⟩
  · rintro ⟨⟨h1, h2⟩, a, b, ha, hb, h⟩
    have hi : i < n := hb ▸ b.isLt
    refine ⟨⟨h1, hi⟩, ?_⟩
    rw [dite_eq_left hi]
    simp only [word, List.getElem_ofFn]
    have ea : (⟨i - 1, by omega⟩ : Fin n) = a := Fin.ext (by simp only; omega)
    have eb : (⟨i, hi⟩ : Fin n) = b := Fin.ext hb.symm
    rw [ea, eb]
    exact h

lemma beta_eq (n : ℕ) (S : Finset ℕ) : beta n S = Stanley.LTS.beta n S := by
  rw [Stanley.LTS.beta_eq, beta]
  refine card_bij (fun σ _ => word σ) ?_ ?_ ?_
  · intro σ hσ
    refine Stanley.mem_cls.mpr ⟨?_, ?_, by rw [word_desc]; exact (mem_filter.mp hσ).2⟩
    · exact List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)
    · ext a
      simp only [word, List.mem_toFinset, List.mem_ofFn, mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        exact (σ i).isLt
      · intro ha
        exact ⟨σ.symm ⟨a, ha⟩, by simp⟩
  · intro σ _ τ _ h
    ext i
    exact congrFun (List.ofFn_injective h) i
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := Stanley.mem_cls.mp hw
    have len : w.length = n := by
      rw [← List.toFinset_card_of_nodup h1, h2, card_range]
    have lt : ∀ i : Fin n, w[i.val]'(by rw [len]; exact i.isLt) < n := fun i => by
      have : w[i.val]'(by rw [len]; exact i.isLt) ∈ w.toFinset :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      rw [h2] at this
      exact mem_range.mp this
    let g : Fin n → Fin n := fun i => ⟨w[i.val]'(by rw [len]; exact i.isLt), lt i⟩
    have inj : Function.Injective g := by
      intro i j h
      have h : w[i.val]'(by rw [len]; exact i.isLt) = w[j.val]'(by rw [len]; exact j.isLt) :=
        congrArg Fin.val h
      exact Fin.ext (h1.getElem_inj_iff.mp h)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
    have e : word σ = w := by
      refine List.ext_getElem (by rw [word, List.length_ofFn, len]) fun i h h' => ?_
      simp only [word, List.getElem_ofFn]
      rfl
    refine ⟨σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, e⟩
    rw [← word_desc, e, h3]

theorem f_eq (n : ℕ) : f n = Stanley.LTS.f n := by
  rw [f, Stanley.LTS.f]
  simp only [beta_eq]

/-! ## The bound -/

open scoped Classical in
/-- Theorem 1.1 with c = 2⁻⁸⁵. -/
theorem half_explicit : HalfWith (1 / 2 ^ 85) := by
  intro n k hk h4
  rw [ones_eq] at hk
  subst hk
  set k := (StanleyBits.bits n).card with hkd
  have cut := StanleyBits.lts_exact_cut n (k / 2)
  rw [← f_eq, ← hkd] at cut
  have hqn : Fintype.card (OddCut.Interior k) ≤ n - 1 := StanleyBits.interior_bound n
  have hn : 2 ≤ n := by
    by_contra h
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp [k, StanleyBits.bits] at h4
  have hk0 : Fintype.card (Fin k) = k := Fintype.card_fin k
  have bound := middle_bound (Ω := Fin k) (k / 2) (by omega) (by omega) (by omega)
  have prop := proportion (k := k) (Dead (@OddCut.rank k) (k / 2))
  have same : (univ.filter fun x : Finset (Fin k) → Bool =>
      Dead (@OddCut.rank k) (k / 2) (chosen x)) = univ.filter fun x => Middle (k / 2) x :=
    filter_congr fun x _ => dead_iff (k / 2) (by omega) (by omega) x
  have small := cut_le (k := k) (k / 2)
  rw [same] at prop
  rw [hk0] at bound
  set q := Fintype.card (OddCut.Interior k) with hq
  set p : ℝ := (2 : ℝ) ^ (-(1 / 2 ^ 85) * √((k.choose (k / 2) : ℝ) / (k : ℝ) ^ 3)) with hp
  set d : ℝ := ((univ.filter (Dead (@OddCut.rank k) (k / 2))).card : ℝ) with hd
  have pm : (0 : ℝ) < 2 ^ (M (Fin k)) := by positivity
  have pq : (0 : ℝ) < 2 ^ q := by positivity
  have dle : d ≤ 2 ^ q * p := by
    refine le_of_mul_le_mul_right ?_ pm
    rw [prop]
    refine (mul_le_mul_of_nonneg_right bound pq.le).trans (le_of_eq ?_)
    ring
  have cut' : (2 : ℝ) ^ (n - 1) - 2 * f n =
      2 ^ (n - 1 - q) * (StanleyBits.cutValue k (k / 2) : ℝ) := by exact_mod_cast cut
  have e1 : (2 : ℝ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have e2 : (2 : ℝ) ^ (n - 1) = 2 ^ (n - 1 - q) * 2 ^ q := by
    rw [← pow_add, show n - 1 - q + q = n - 1 by omega]
  have p1 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have p2 : (0 : ℝ) < 2 ^ (n - 2) := by positivity
  have p3 : (0 : ℝ) < 2 ^ (n - 1 - q) := by positivity
  have e3 : (f n : ℝ) / 2 ^ (n - 2) - 1 =
      -(2 ^ (n - 1 - q) * (StanleyBits.cutValue k (k / 2) : ℝ)) / 2 ^ (n - 1) := by
    rw [← cut', e1]
    field_simp
    ring
  rw [e3, abs_div, abs_neg, abs_mul, abs_of_pos p3, abs_of_pos p1, div_le_iff₀ p1, e2]
  have := mul_le_mul_of_nonneg_left (small.trans dle) p3.le
  linarith

/-- **Theorem 1.1** (label t:half), the inequality. -/
theorem half : ∃ c : ℝ, 0 < c ∧ HalfWith c := ⟨1 / 2 ^ 85, by positivity, half_explicit⟩

/-- N/k³ is at least k/192. -/
lemma middle_binomial {k : ℕ} (hk : 6 ≤ k) : (k : ℝ) / 192 ≤ (k.choose (k / 2) : ℝ) / (k : ℝ) ^ 3 := by
  have h1 : (k.choose 4 : ℝ) ≤ k.choose (k / 2) := by exact_mod_cast Nat.choose_le_middle 4 k
  have h2 : k.choose 4 * 24 = k * (k - 1) * (k - 2) * (k - 3) := by
    have := Nat.descFactorial_eq_factorial_mul_choose k 4
    simp only [Nat.descFactorial, Nat.factorial] at this
    simp only [Nat.sub_zero, mul_one, Nat.succ_eq_add_one] at this
    norm_num at this
    linarith
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (k.choose 4 : ℝ) * 24 = k * (k - 1) * (k - 2) * (k - 3) := by
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 3 ≤ k by omega)] at this
    exact this
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h4 : (k : ℝ) ^ 3 ≤ 8 * ((k - 1) * (k - 2) * (k - 3)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hk'),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hk')) (sub_nonneg.mpr hk')]
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ k by positivity)
  linarith

/-- **Theorem 1.1**, the second sentence: f(n)/2^(n−1) → 1/2 as k → ∞, uniformly in n. -/
theorem half_limit : HalfLimit := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨6 + 192 * (2 ^ 85 * m) ^ 2, fun n hn => ?_⟩
  set k := ones n with hk
  have b := half_explicit n k hk.symm (by omega)
  have n2 : 2 ≤ n := by
    by_contra h
    have h : n = 0 ∨ n = 1 := by omega
    have : 6 ≤ ones n := by omega
    rcases h with rfl | rfl <;> simp [ones] at this
  have big : (2 ^ 85 * m : ℝ) ≤ √((k.choose (k / 2) : ℝ) / (k : ℝ) ^ 3) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (middle_binomial (show 6 ≤ k by omega)))
    have : (192 * (2 ^ 85 * m) ^ 2 : ℝ) ≤ k := by
      have : 192 * (2 ^ 85 * m) ^ 2 ≤ k := by omega
      exact_mod_cast this
    linarith
  have le : (2 : ℝ) ^ (-(1 / 2 ^ 85) * √((k.choose (k / 2) : ℝ) / (k : ℝ) ^ 3)) ≤ (1 / 2 : ℝ) ^ m := by
    calc _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have := mul_le_mul_of_nonneg_left big (show (0 : ℝ) ≤ 1 / 2 ^ 85 by positivity)
          have e : (1 : ℝ) / 2 ^ 85 * (2 ^ 85 * m) = m := by field_simp
          linarith)
      _ = _ := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have e1 : (2 : ℝ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have e : (f n : ℝ) / 2 ^ (n - 1) - 1 / 2 = 1 / 2 * ((f n : ℝ) / 2 ^ (n - 2) - 1) := by
    rw [e1]
    field_simp
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [b.trans le, abs_nonneg ((f n : ℝ) / 2 ^ (n - 2) - 1)]

end DescentParity
end
