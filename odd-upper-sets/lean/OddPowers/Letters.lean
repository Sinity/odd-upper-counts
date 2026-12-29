import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Letters and heights

Section 2.2 of the paper. The letters get heights with pairwise different
differences, and one entry of `T` joins two letters `a`, `b` whose heights are
consecutive numbers.
-/

namespace OddPowers

/-- Two differences of powers of two agree only if they are formed from the same powers. -/
lemma two_pow_diff {x y x' y' : ℕ} (h : y < x) (h' : y' < x')
    (e : 2 ^ x + 2 ^ y' = 2 ^ x' + 2 ^ y) : y = y' ∧ x = x' := by
  have key : ∀ {x y x' y' : ℕ}, y < x → y' < x' → 2 ^ x + 2 ^ y' = 2 ^ x' + 2 ^ y → x' ≤ x := by
    intro x y x' y' _ h' e
    by_contra! hlt
    have h1 : 2 ^ (x+1) ≤ 2 ^ x' := Nat.pow_le_pow_right (by norm_num) hlt
    have h2 : 2 ^ (y'+1) ≤ 2 ^ x' := Nat.pow_le_pow_right (by norm_num) h'
    have h3 : 0 < 2 ^ y := by positivity
    rw [pow_succ] at h1 h2
    omega
  have hx : x = x' := le_antisymm (key h' h e.symm) (key h h' e)
  subst hx
  refine ⟨Nat.pow_right_injective le_rfl ?_, rfl⟩
  change 2 ^ y = 2 ^ y'
  omega

/-- The data of Section 2.2: heights `ht` along which `T` increases, with pairwise different
differences, and two letters of consecutive heights joined by `T`. -/
structure Heights {Q : Type*} (T : Matrix Q Q (ZMod 2)) (ht : Q → ℕ) (a b : Q) : Prop where
  up : ∀ p q, T p q ≠ 0 → ht p < ht q
  edge : T a b = 1
  next : ht b = ht a + 1
  diff : ∀ {p q p' q'}, ht p < ht q → ht p' < ht q' → ht q + ht p' = ht q' + ht p → p = p' ∧ q = q'

namespace Heights

variable {Q : Type*} {T : Matrix Q Q (ZMod 2)} {ht : Q → ℕ} {a b : Q}

lemma ne (h : Heights T ht a b) : a ≠ b := by
  rintro rfl
  have := h.next
  omega

lemma lt (h : Heights T ht a b) : ht a < ht b := by
  have := h.next
  omega

/-- The heights are different. -/
lemma injective (h : Heights T ht a b) : Function.Injective ht := by
  intro p q e
  by_contra hne
  have hab := h.lt
  -- compare the differences of both letters to `a` or to `b`
  rcases lt_trichotomy (ht p) (ht a) with hp | hp | hp
  · exact hne (h.diff hp (e ▸ hp) (by omega)).1
  · have hb : ht p < ht b := by omega
    exact hne (h.diff hb (e ▸ hb) (by omega)).1
  · exact hne (h.diff hp (e ▸ hp) (by omega)).2

end Heights

/-- Heights exist for every matrix whose nonzero entries increase some rank function. -/
theorem exists_heights {Q : Type*} [Finite Q] (T : Matrix Q Q (ZMod 2)) (ρ : Q → ℕ)
    (hρ : ∀ p q, T p q ≠ 0 → ρ p < ρ q) (hT : T ≠ 0) :
    ∃ (ht : Q → ℕ) (a b : Q), Heights T ht a b := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨p₀, q₀, h₀⟩ : ∃ p q, T p q ≠ 0 := by
    by_contra! h
    exact hT (by ext p q; exact h p q)
  -- a letter with an incoming edge and least rank
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun q => ∃ p, T p q ≠ 0) ρ ⟨q₀, by simpa using ⟨p₀, h₀⟩⟩
  obtain ⟨a, hab⟩ := (Finset.mem_filter.mp hb).2
  have hin : ∀ q p, T p q ≠ 0 → ρ b ≤ ρ q := fun q p h =>
    hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, h⟩)
  have hne : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ (hρ _ _ hab)
  have ha : ∀ p, T p a = 0 := by
    intro p
    by_contra h
    exact absurd (hin a p h) (not_le.mpr (hρ _ _ hab))
  -- sources first, then a, b and the other letters by rank
  let κ : Q → ℕ := fun p => if p = a then 1 else if p = b then 2 else
    if ∃ p', T p' p ≠ 0 then 3 + ρ p else 0
  have hκ : ∀ p q, T p q ≠ 0 → κ p < κ q := by
    intro p q h
    have hqa : q ≠ a := by rintro rfl; exact h (ha p)
    have hs : ∃ p', T p' q ≠ 0 := ⟨p, h⟩
    have hρ' := hρ _ _ h
    by_cases hqb : q = b
    · subst hqb
      have hp : ¬ ∃ p', T p' p ≠ 0 := fun ⟨p', h'⟩ => absurd (hin p p' h') (not_le.mpr hρ')
      have hpq : p ≠ q := by rintro rfl; exact lt_irrefl _ hρ'
      by_cases hpa : p = a <;> simp [κ, hqa, hpa, hpq, hp]
    · have : κ q = 3 + ρ q := by simp only [κ, hqa, hqb, hs, ite_true, ite_false]
      rw [this]
      unfold κ
      split_ifs <;> omega
  let e := Fintype.equivFin Q
  let N := Fintype.card Q
  let σ : Q → ℕ := fun p => κ p * N + e p
  have hσ : ∀ p q, κ p < κ q → σ p < σ q := by
    intro p q h
    have h1 : (e p : ℕ) < N := (e p).isLt
    have h2 : (κ p + 1) * N ≤ κ q * N := Nat.mul_le_mul_right _ h
    have h3 : (κ p + 1) * N = κ p * N + N := by ring
    change κ p * N + _ < κ q * N + _
    omega
  have hinj : ∀ p q, σ p = σ q → p = q := by
    intro p q h
    rcases lt_trichotomy (κ p) (κ q) with h' | h' | h'
    · exact absurd h (hσ _ _ h').ne
    · have : (e p : ℕ) = e q := by
        change κ p * N + _ = κ q * N + _ at h
        rw [h'] at h
        omega
      exact e.injective (Fin.ext this)
    · exact absurd h (hσ _ _ h').ne'
  have κa : κ a = 1 := by simp [κ]
  have κb : κ b = 2 := by simp [κ, Ne.symm hne]
  have hgap : ∀ p, σ p ≤ σ a ∨ σ b ≤ σ p := by
    intro p
    by_cases h1 : p = a
    · exact Or.inl (h1 ▸ le_rfl)
    by_cases h2 : p = b
    · exact Or.inr (h2 ▸ le_rfl)
    have : κ p = 0 ∨ 3 ≤ κ p := by
      simp only [κ, h1, h2, ite_false]
      split_ifs <;> omega
    rcases this with h | h
    · exact Or.inl (hσ _ _ (by omega)).le
    · exact Or.inr (hσ _ _ (by omega)).le
  have hs : σ a < σ b := hσ _ _ (by omega)
  -- powers of two, with the gap between a and b closed up to 1
  let A := 2 ^ (σ a + 1)
  let B := 2 ^ (σ b + 1)
  have hAB : 2 * A ≤ B := by
    have : 2 ^ (σ a + 1 + 1) ≤ 2 ^ (σ b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    change 2 * 2 ^ (σ a + 1) ≤ 2 ^ (σ b + 1)
    omega
  have hA : 2 ≤ A := by
    have : 2 ^ (0 + 1) ≤ 2 ^ (σ a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  let ht : Q → ℕ := fun p => if σ p ≤ σ a then 2 ^ (σ p + 1) else 2 ^ (σ p + 1) + A + 1 - B
  have low : ∀ p, σ p ≤ σ a → ht p = 2 ^ (σ p + 1) ∧ ht p ≤ A := fun p h =>
    ⟨ite_eq_left h, by rw [show ht p = _ from ite_eq_left h]; exact Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  have high : ∀ p, ¬ σ p ≤ σ a → ht p + B = 2 ^ (σ p + 1) + A + 1 ∧ A + 1 ≤ ht p := by
    intro p h
    have h1 : σ b ≤ σ p := (hgap p).resolve_left h
    have h2 : B ≤ 2 ^ (σ p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : ht p = 2 ^ (σ p + 1) + A + 1 - B := ite_eq_right h
    omega
  have even : ∀ x, 2 ^ (x + 1) = 2 * 2 ^ x := fun x => by ring
  have hAe : A = 2 * 2 ^ σ a := even _
  have hBe : B = 2 * 2 ^ σ b := even _
  have pmono : ∀ p q, 2 ^ (σ p + 1) < 2 ^ (σ q + 1) → σ p + 1 < σ q + 1 := fun p q h =>
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp h
  have mono : ∀ p q, σ p < σ q → ht p < ht q := by
    intro p q h
    have hpq : 2 ^ (σ p + 1) < 2 ^ (σ q + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    by_cases h1 : σ p ≤ σ a <;> by_cases h2 : σ q ≤ σ a
    · rw [(low p h1).1, (low q h2).1]; exact hpq
    · have := (low p h1).2; have := (high q h2).2; omega
    · omega
    · have := (high p h1).1; have := (high q h2).1; omega
  refine ⟨ht, a, b, ⟨fun _ _ h => mono _ _ (hσ _ _ (hκ _ _ h)), ?_, ?_, ?_⟩⟩
  · exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hab
  · have h1 := (low a le_rfl).1
    have h2 := (high b (by omega)).1
    change ht b + 2 ^ (σ b + 1) = 2 ^ (σ b + 1) + 2 ^ (σ a + 1) + 1 at h2
    omega
  · intro p q p' q' h h' heq
    have back : ∀ p q, ht p < ht q → σ p < σ q := by
      intro p q h
      by_contra! hle
      rcases hle.eq_or_lt with h2 | h2
      · rw [hinj _ _ h2] at h; exact lt_irrefl _ h
      · exact absurd (mono _ _ h2) (by omega)
    have hs1 := back _ _ h
    have hs2 := back _ _ h'
    have fin : 2 ^ (σ q + 1) + 2 ^ (σ p' + 1) = 2 ^ (σ q' + 1) + 2 ^ (σ p + 1) →
        p = p' ∧ q = q' := by
      intro e
      obtain ⟨e1, e2⟩ := two_pow_diff (by omega : σ p + 1 < σ q + 1) (by omega : σ p' + 1 < σ q' + 1) e
      exact ⟨hinj _ _ (by omega), hinj _ _ (by omega)⟩
    have ep := even (σ p); have eq := even (σ q); have ep' := even (σ p'); have eq' := even (σ q')
    by_cases h1 : σ p ≤ σ a <;> by_cases h2 : σ q ≤ σ a <;>
      by_cases h3 : σ p' ≤ σ a <;> by_cases h4 : σ q' ≤ σ a <;>
      first
      | exact absurd (le_trans hs1.le h2) h1
      | exact absurd (le_trans hs2.le h4) h3
      | (apply fin
         first | have i1 := (low p h1).1 | have i1 := (high p h1).1
         first | have i2 := (low q h2).1 | have i2 := (high q h2).1
         first | have i3 := (low p' h3).1 | have i3 := (high p' h3).1
         first | have i4 := (low q' h4).1 | have i4 := (high q' h4).1
         omega)

end OddPowers
