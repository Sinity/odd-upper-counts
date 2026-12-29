import DescentParity.Process

/-! # The expected number of marks

Equation (e:marks) of the paper with δ = 3/16 ≤ 1 − h₂(1/4), in natural logarithms. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace DescentParity
open Finset Real
open scoped Classical

/-- 12 log 3 ≥ 19 log 2, since 3¹² ≥ 2¹⁹. -/
lemma log_three : 19 * log 2 ≤ 12 * log 3 := by
  have h : log ((2 : ℝ) ^ 19) ≤ log ((3 : ℝ) ^ 12) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  exact_mod_cast h

lemma entropy_quarter : binEntropy (1 / 4) + 3 / 16 * log 2 ≤ log 2 := by
  have e : binEntropy (1 / 4) = 2 * log 2 - 3 / 4 * log 3 := by
    rw [binEntropy, show (1 / 4 : ℝ)⁻¹ = 2 ^ 2 by norm_num, show (1 - 1 / 4 : ℝ)⁻¹ = 2 ^ 2 / 3 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    push_cast
    ring
  have := log_three
  rw [e]
  linarith

lemma entropy_small {p : ℝ} (h0 : 0 ≤ p) (h : p ≤ 1 / 4 ∨ 3 / 4 ≤ p) (h1 : p ≤ 1) :
    binEntropy p + 3 / 16 * log 2 ≤ log 2 := by
  have key : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 4 → binEntropy r ≤ binEntropy (1 / 4) := fun r r0 r1 =>
    binEntropy_strictMonoOn.monotoneOn ⟨r0, by norm_num at *; linarith⟩
      ⟨by norm_num, by norm_num⟩ r1
  have := entropy_quarter
  rcases h with h | h
  · linarith [key p h0 h]
  · have := key (1 - p) (by linarith) (by linarith)
    rw [binEntropy_one_sub] at this
    linarith

lemma entropy_counts (a b : ℕ) (h : 0 < a + b) :
    ((a : ℝ) + b) * binEntropy (a / (a + b)) =
      (a + b) * log (a + b) - a * log a - b * log b := by
  have hn : (0 : ℝ) < a + b := by exact_mod_cast h
  have e : 1 - (a : ℝ) / (a + b) = b / (a + b) := by field_simp; ring
  rw [binEntropy, e, log_inv, log_inv]
  have t : ∀ c : ℕ, ((a : ℝ) + b) * ((c : ℝ) / (a + b) * -log (c / (a + b))) =
      c * log (a + b) - c * log c := by
    intro c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      rw [log_div hc'.ne' hn.ne']
      field_simp
      ring
  rw [mul_add, t, t]
  ring

/-- One step of the chain rule. -/
lemma entropy_step (a b : ℕ) (m : Prop) (hm : m → 4 * a < a + b ∨ 4 * b < a + b) :
    ((a : ℝ) + b) * log (a + b) + 3 / 16 * log 2 * (if m then (a : ℝ) + b else 0) ≤
      (a + b) * log 2 + a * log a + b * log b := by
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp
  have hn : (0 : ℝ) < a + b := by exact_mod_cast h
  have e := entropy_counts a b h
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  split
  next hh =>
    have := entropy_small (p := (a : ℝ) / (a + b)) (by positivity) (by
      rcases hm hh with h' | h'
      · left
        have : (4 : ℝ) * a < a + b := by exact_mod_cast h'
        rw [div_le_iff₀ hn]; linarith
      · right
        have : (4 : ℝ) * b < a + b := by exact_mod_cast h'
        rw [le_div_iff₀ hn]; linarith) (by rw [div_le_iff₀ hn]; linarith)
    have := mul_le_mul_of_nonneg_left this hn.le
    linarith
  next =>
    have := mul_le_mul_of_nonneg_left (binEntropy_le_log_two (p := (a : ℝ) / (a + b))) hn.le
    linarith

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The set of all marks. -/
def marks (ρ : S → ℕ) (E : Finset (S → Bool)) (x : S → Bool) : Finset S :=
  univ.filter fun v => mark ρ E v x

lemma mem_marks {ρ : S → ℕ} {E : Finset (S → Bool)} {x : S → Bool} {v : S} :
    v ∈ marks ρ E x ↔ mark ρ E v x := by simp [marks]

lemma marks_from {ρ : S → ℕ} (hρ : Function.Injective ρ) (E : Finset (S → Bool)) (θ : ℕ)
    (x : S → Bool) :
    3 / 16 * log 2 * ∑ y ∈ cls ρ E θ x, (((marks ρ E y).filter fun v => θ ≤ ρ v).card : ℝ) ≤
      (cls ρ E θ x).card * ((univ.filter fun v => θ ≤ ρ v).card * log 2 -
        log (cls ρ E θ x).card) := by
  revert x
  refine backward ρ (P := fun θ => ∀ x : S → Bool,
    3 / 16 * log 2 * ∑ y ∈ cls ρ E θ x, (((marks ρ E y).filter fun v => θ ≤ ρ v).card : ℝ) ≤
      (cls ρ E θ x).card * ((univ.filter fun v => θ ≤ ρ v).card * log 2 -
        log (cls ρ E θ x).card)) ?_ ?_ θ
  · intro θ h x
    have none : ∀ A : Finset S, (A.filter fun v => θ ≤ ρ v) = ∅ := fun A =>
      filter_eq_empty_iff.mpr fun v _ => not_le.mpr (h v)
    have one : (cls ρ E θ x).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      have := (mem_cls.mp ha).2.trans (mem_cls.mp hb).2.symm
      funext u
      exact trunc_eq.mp this u (h u)
    simp only [none, card_empty, Nat.cast_zero, sum_const_zero, mul_zero, zero_mul, zero_sub]
    interval_cases (cls ρ E θ x).card <;> simp
  · intro θ ih x
    by_cases hv : ∃ v, ρ v = θ
    swap
    · push Not at hv
      have e : ∀ A : Finset S, (A.filter fun v => θ ≤ ρ v) = A.filter fun v => θ + 1 ≤ ρ v := by
        intro A
        ext v
        have := hv v
        simp only [mem_filter]
        refine and_congr_right fun _ => ?_
        omega
      simp only [e, ← cls_skip E hv]
      exact ih x
    obtain ⟨v, rfl⟩ := hv
    set C := cls ρ E (ρ v) x with hC
    set m : Prop := mark ρ E v x with hm
    have split : ∀ y ∈ C, (((marks ρ E y).filter fun u => ρ v ≤ ρ u).card : ℝ) =
        (if m then 1 else 0) + ((marks ρ E y).filter fun u => ρ v + 1 ≤ ρ u).card := by
      intro y hy
      have hyv : mark ρ E v y ↔ m := mark_congr (mem_cls.mp hy).2
      have e : ((marks ρ E y).filter fun u => ρ v ≤ ρ u) =
          ((marks ρ E y).filter fun u => u = v) ∪ (marks ρ E y).filter fun u => ρ v + 1 ≤ ρ u := by
        ext u
        simp only [mem_union, mem_filter, ← and_or_left]
        refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
        · rcases h.lt_or_eq with h | h
          · exact Or.inr h
          · exact Or.inl (hρ h).symm
        · rintro (rfl | h)
          · exact le_rfl
          · omega
      rw [e, card_union_of_disjoint, Nat.cast_add]
      · congr 1
        by_cases h : m
        · have : ((marks ρ E y).filter fun u => u = v) = {v} := by
            ext u
            simp only [mem_filter, mem_marks, mem_singleton]
            exact ⟨fun h => h.2, fun e => ⟨by rw [e]; exact hyv.mpr h, e⟩⟩
          simp [this, h]
        · have : ((marks ρ E y).filter fun u => u = v) = ∅ :=
            filter_eq_empty_iff.mpr fun u hu e =>
              h (hyv.mp (by rw [← e]; exact mem_marks.mp hu))
          simp [this, h]
      · refine disjoint_left.mpr fun u hu hu' => ?_
        have h1 := (mem_filter.mp hu).2
        have h2 := (mem_filter.mp hu').2
        rw [h1] at h2
        omega
    have halves : ∀ g : (S → Bool) → ℝ, ∑ y ∈ C, g y =
        ∑ y ∈ C.filter (fun y => y v = true), g y + ∑ y ∈ C.filter (fun y => y v = false), g y := by
      intro g
      rw [← sum_filter_add_sum_filter_not C (fun y => y v = true)]
      simp only [Bool.not_eq_true]
    have total : C.card =
        (C.filter fun y => y v = true).card + (C.filter fun y => y v = false).card := by
      have := card_two C v (fun _ => True)
      simpa only [filter_true] using this
    have rest : (univ.filter fun u => ρ v ≤ ρ u).card =
        (univ.filter fun u => ρ v + 1 ≤ ρ u).card + 1 := by
      have : (univ.filter fun u => ρ v ≤ ρ u) = insert v (univ.filter fun u => ρ v + 1 ≤ ρ u) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro h
          rcases h.lt_or_eq with h | h
          · exact Or.inr h
          · exact Or.inl (hρ h).symm
        · rintro (rfl | h)
          · exact le_rfl
          · omega
      rw [this, card_insert_of_notMem (by simp)]
    rw [sum_congr rfl split, sum_add_distrib, sum_const, nsmul_eq_mul, halves]
    have ht := ih (Function.update x v true)
    have hf := ih (Function.update x v false)
    rw [← cls_succ hρ E v x, ← hC] at ht hf
    have st := entropy_step (C.filter fun y => y v = true).card
      (C.filter fun y => y v = false).card m (by
        rintro ⟨b, hb⟩
        rw [← hC, total] at hb
        cases b
        · exact Or.inr hb
        · exact Or.inl hb)
    rw [rest, total]
    push_cast
    set a : ℝ := ((C.filter fun y => y v = true).card : ℝ)
    set b : ℝ := ((C.filter fun y => y v = false).card : ℝ)
    split at st
    next h => simp only [h, ite_true]; linarith
    next h => simp only [h, ite_false]; linarith

/-- (e:marks). The sum over E of the number of marks is at most |E| · Θ/δ, with
Θ = |S| − log₂ |E| and δ = 3/16. -/
theorem marks_bound {ρ : S → ℕ} (hρ : Function.Injective ρ) (E : Finset (S → Bool)) :
    3 / 16 * log 2 * ∑ y ∈ E, ((marks ρ E y).card : ℝ) ≤
      E.card * (Fintype.card S * log 2 - log E.card) := by
  have h := marks_from hρ E 0 (fun _ => false)
  have e : cls ρ E 0 (fun _ => false) = E := by
    ext y
    simp [mem_cls, trunc_eq]
  simpa [e] using h

/-! ## Stopping -/

/-- A rule stops at the site `A x`, and the bits before this site decide that. If every class
at the stopping site has a proportion at least η of G, then G has at least the proportion η
of the whole event that the rule stops. -/
theorem stopping (ρ : S → ℕ) (E : Finset (S → Bool)) (stop : S → (S → Bool) → Prop)
    (G : S → (S → Bool) → Prop) (η : ℝ)
    (unique : ∀ x ∈ E, ∀ A A', stop A x → stop A' x → A = A')
    (known : ∀ A x y, trunc ρ (ρ A) y = trunc ρ (ρ A) x → stop A x → stop A y)
    (enough : ∀ A, ∀ x ∈ E, stop A x →
      η * (cls ρ E (ρ A) x).card ≤ ((cls ρ E (ρ A) x).filter (G A)).card) :
    η * (E.filter fun x => ∃ A, stop A x).card ≤
      (E.filter fun x => ∃ A, stop A x ∧ G A x).card := by
  have cut : ∀ H : S → (S → Bool) → Prop, (E.filter fun x => ∃ A, stop A x ∧ H A x) =
      univ.biUnion fun A => (E.filter (stop A)).filter (H A) := by
    intro H
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨h, A, a, b⟩ => ⟨A, ⟨h, a⟩, b⟩, fun ⟨A, ⟨h, a⟩, b⟩ => ⟨h, A, a, b⟩⟩
  have size : ∀ H : S → (S → Bool) → Prop, (E.filter fun x => ∃ A, stop A x ∧ H A x).card =
      ∑ A, ((E.filter (stop A)).filter (H A)).card := by
    intro H
    rw [cut, card_biUnion]
    intro A _ A' _ hne
    refine disjoint_left.mpr fun x hx hx' => hne ?_
    obtain ⟨hE, hs⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact unique x hE A A' hs (mem_filter.mp (mem_filter.mp hx').1).2
  have h1 := size fun _ _ => True
  simp only [and_true, filter_true] at h1
  rw [h1, size G]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  have h := sum_le_of_cls ρ (E.filter (stop A)) (ρ A) (fun _ => η) (fun x => if G A x then 1 else 0)
    (by
      intro x hx
      obtain ⟨hE, hs⟩ := mem_filter.mp hx
      have e : cls ρ (E.filter (stop A)) (ρ A) x = cls ρ E (ρ A) x := by
        ext y
        simp only [mem_cls, mem_filter]
        exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, known A x y c hs⟩, c⟩⟩
      rw [e, sum_const, nsmul_eq_mul, sum_boole, mul_comm]
      exact enough A x hE hs)
  rw [sum_const, nsmul_eq_mul, sum_boole] at h
  rwa [mul_comm]

end DescentParity
end
