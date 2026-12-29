import OddPowers.Power

/-!
# Lemma 7.1 of the paper: columns of `H`

`D^(R-1) = D^1 D^2 D^4 ⋯` with `R = 2^S`, and every factor `D^(2^e)` has one cheapest change of a
letter, `α e` to `β e`. A site that arises from `u` by one change into the upper set `G` and one
cheapest change for every factor has exactly one sequence of steps from `u`.
-/

set_option linter.unusedSectionVars false

namespace OddPowers

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- The cheapest changes of letters for the factors `D^(2^e)`, `e < S`. -/
structure Steps (T : Matrix Q Q F2) (ht : Q → ℕ) (a b : Q) (S : ℕ) (α β : ℕ → Q) (δ : ℕ → ℕ) :
    Prop where
  edge : ∀ e < S, (T ^ (2 ^ e)) (α e) (β e) ≠ 0
  raise : ∀ e < S, Raises (T ^ (2 ^ e)) ht (δ e)
  eq : ∀ e < S, ht (β e) = ht (α e) + δ e
  uniq : ∀ e < S, ∀ p q, (T ^ (2 ^ e)) p q ≠ 0 → ht q = ht p + δ e → p = α e ∧ q = β e
  pos : ∀ e < S, 0 < δ e
  mono : ∀ e e', e < e' → e' < S → δ e < δ e'
  posS : 0 < S
  az : α 0 = a
  bz : β 0 = b
  dz : δ 0 = 1
  nil : T ^ (2 ^ S) = 0

theorem exists_steps {T : Matrix Q Q F2} {ht : Q → ℕ} {a b : Q} (H : Heights T ht a b) {S : ℕ}
    (hS : 0 < S) (hne : ∀ e < S, T ^ (2 ^ e) ≠ 0) (hnil : T ^ (2 ^ S) = 0) :
    ∃ α β δ, Steps T ht a b S α β δ := by
  classical
  have hup : ∀ e, Up (T ^ (2 ^ e)) ht := fun e => Up.pow H.up (by positivity)
  have hmin : ∀ e, ∃ pq : Q × Q, e < S → (T ^ (2 ^ e)) pq.1 pq.2 ≠ 0 ∧
      ∀ p q, (T ^ (2 ^ e)) p q ≠ 0 → ht pq.2 + ht p ≤ ht q + ht pq.1 := by
    intro e
    by_cases he : e < S
    · obtain ⟨p, q, h⟩ : ∃ p q, (T ^ (2 ^ e)) p q ≠ 0 := by
        by_contra! h
        exact hne e he (by ext p q; exact h p q)
      obtain ⟨pq, h1, h2⟩ := exists_min_image
        (univ.filter fun pq : Q × Q => (T ^ (2 ^ e)) pq.1 pq.2 ≠ 0) (fun pq => ht pq.2 - ht pq.1)
        ⟨(p, q), by simpa using h⟩
      have h1' := (mem_filter.mp h1).2
      refine ⟨pq, fun _ => ⟨h1', fun p q h => ?_⟩⟩
      have h3 := h2 (p, q) (mem_filter.mpr ⟨mem_univ _, h⟩)
      have h4 := hup e _ _ h
      have h5 := hup e _ _ h1'
      simp only at h3
      omega
    · exact ⟨(a, b), fun h => absurd h he⟩
  choose pq hpq using hmin
  have hlt : ∀ e < S, ht (pq e).1 < ht (pq e).2 := fun e he => hup e _ _ (hpq e he).1
  have hraise : ∀ e < S, Raises (T ^ (2 ^ e)) ht (ht (pq e).2 - ht (pq e).1) := by
    intro e he p q h
    have := (hpq e he).2 p q h
    have := hlt e he
    omega
  have hz : pq 0 = (a, b) := by
    have h1 := (hpq 0 hS).2 a b (by rw [pow_zero, pow_one, H.edge]; exact one_ne_zero)
    have h2 := hlt 0 hS
    have h3 := H.next
    have h4 := H.diff h2 H.lt (by omega)
    exact Prod.ext h4.1 h4.2
  refine ⟨fun e => (pq e).1, fun e => (pq e).2, fun e => ht (pq e).2 - ht (pq e).1,
    ⟨fun e he => (hpq e he).1, hraise, fun e he => ?_, fun e he p q h h' => ?_, fun e he => ?_,
      fun e e' h h' => ?_, hS, ?_, ?_, ?_, hnil⟩⟩
  · have := hlt e he
    omega
  · have := hlt e he
    exact H.diff (hup e _ _ h) this (by omega)
  · have := hlt e he
    omega
  · -- doubling
    have hstep : ∀ e, e + 1 < S → ht (pq e).2 - ht (pq e).1 < ht (pq (e+1)).2 - ht (pq (e+1)).1 := by
      intro e he
      have h1 := (hpq (e+1) he).1
      rw [pow_succ, pow_mul, sq, Matrix.mul_apply] at h1
      obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero h1
      have h2 := hraise e (by omega) _ _ (left_ne_zero_of_mul hx)
      have h3 := hraise e (by omega) _ _ (right_ne_zero_of_mul hx)
      have h4 := hlt e (by omega)
      omega
    induction e', h using Nat.le_induction with
    | base => exact hstep e h'
    | succ e' _ ih => exact (ih (by omega)).trans (hstep e' h')
  · rw [hz]
  · rw [hz]
  · rw [hz]
    have := H.next
    change ht b - ht a = 1
    omega

namespace Steps

variable {T : Matrix Q Q F2} {ht : Q → ℕ} {a b : Q} {S : ℕ} {α β : ℕ → Q} {δ : ℕ → ℕ}

/-- The product `D^(2^e) ⋯ D^(2^(S-1))`. -/
def tail (T : Matrix Q Q F2) (n S e : ℕ) : Matrix (Site Q n) (Site Q n) F2 :=
  dmat T n ^ (2 ^ S - 2 ^ e)

/-- The least raise of the grade by a nonzero entry of `tail`. -/
def rest (δ : ℕ → ℕ) (S e : ℕ) : ℕ := ∑ l ∈ Ico e S, δ l

lemma tail_self : tail T n S S = 1 := by
  rw [tail, Nat.sub_self, pow_zero]

lemma tail_succ {e : ℕ} (he : e < S) :
    tail T n S e = dmat (T ^ (2 ^ e)) n * tail T n S (e+1) := by
  have h : 2 ^ (e+1) ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) he
  rw [tail, tail, ← dmat_pow, ← pow_add]
  congr 1
  rw [pow_succ] at h ⊢
  omega

lemma rest_self : rest δ S S = 0 := by simp [rest]

lemma rest_succ {e : ℕ} (he : e < S) : rest δ S e = δ e + rest δ S (e+1) := by
  rw [rest, sum_eq_sum_Ico_succ_bot he, rest]

variable (st : Steps T ht a b S α β δ)
include st

lemma tail_grade {e : ℕ} (he : e ≤ S) {i j : Site Q n} (h : tail T n S e i j ≠ 0) :
    grade ht i + rest δ S e ≤ grade ht j ∧ ∀ k, ht (i k) ≤ ht (j k) := by
  induction he using Nat.decreasingInduction generalizing i with
  | self =>
    rw [tail_self, Matrix.one_apply] at h
    split_ifs at h with h'
    · subst h'
      simp [rest_self]
    · exact absurd rfl h
  | of_succ e he ih =>
    rw [tail_succ he, Matrix.mul_apply] at h
    obtain ⟨m, _, hm⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := dmat_grade (st.pos e he) (st.raise e he) (left_ne_zero_of_mul hm)
    have h2 := ih (right_ne_zero_of_mul hm)
    have h3 := dmat_le ((st.raise e he).up (st.pos e he)) (left_ne_zero_of_mul hm)
    rw [rest_succ he]
    exact ⟨by omega, fun k => (h3 k).trans (h2.2 k)⟩

/-- With the least raise of the grade there are at most `S - e` changed places. -/
lemma tail_changes {e : ℕ} (he : e ≤ S) {i j : Site Q n} (h : tail T n S e i j ≠ 0)
    (hg : grade ht j = grade ht i + rest δ S e) :
    (univ.filter fun k => i k ≠ j k).card ≤ S - e := by
  induction he using Nat.decreasingInduction generalizing i with
  | self =>
    rw [tail_self, Matrix.one_apply] at h
    split_ifs at h with h'
    · subst h'
      simp
    · exact absurd rfl h
  | of_succ e he ih =>
    rw [tail_succ he, Matrix.mul_apply] at h
    obtain ⟨m, _, hm⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := dmat_grade (st.pos e he) (st.raise e he) (left_ne_zero_of_mul hm)
    have h2 := (st.tail_grade (e := e+1) he (right_ne_zero_of_mul hm)).1
    rw [rest_succ he] at hg
    obtain ⟨k, _, _, hk⟩ := dmat_grade_eq (st.pos e he) (st.raise e he) (left_ne_zero_of_mul hm)
      (by omega)
    have h3 := ih (right_ne_zero_of_mul hm) (by omega)
    have hsub : (univ.filter fun l => i l ≠ j l) ⊆ insert k (univ.filter fun l => m l ≠ j l) := by
      intro l hl
      by_cases hlk : l = k
      · exact mem_insert.mpr (Or.inl hlk)
      · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩))
        rw [hk, Function.update_of_ne hlk]
        exact (mem_filter.mp hl).2
    have h4 := (card_le_card hsub).trans (card_insert_le _ _)
    omega

lemma delta_inj {e e' : ℕ} (he : e < S) (he' : e' < S) (h : δ e = δ e') : e = e' := by
  rcases lt_trichotomy e e' with h' | h' | h'
  · exact absurd h (st.mono _ _ h' he').ne
  · exact h'
  · exact absurd h (st.mono _ _ h' he).ne'

/-- If a first change of the letter `α e` to `β e` is followed by steps that change fewer places
than `i` and `v` differ in, it changes one of these places to its final value. -/
lemma change_final {i v : Site Q n} {k : Fin n} {q : Q}
    (h : (univ.filter fun l => Function.update i k q l ≠ v l).card <
      (univ.filter fun l => i l ≠ v l).card) : i k ≠ v k ∧ v k = q := by
  by_contra hn
  apply absurd h
  rw [not_lt]
  apply card_le_card
  intro l hl
  have hl' := (mem_filter.mp hl).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_cases hlk : l = k
  · subst hlk
    rw [Function.update_self]
    exact fun e => hn ⟨hl', e.symm⟩
  · rwa [Function.update_of_ne hlk]

/-- The entry of `tail` for one cheapest change per factor is `1`. -/
lemma tail_eq_one {e : ℕ} (he : e ≤ S) (κ : ℕ → Fin n)
    (hκ : ∀ l ∈ Ico e S, ∀ l' ∈ Ico e S, κ l = κ l' → l = l') {i v : Site Q n}
    (hi : ∀ l ∈ Ico e S, i (κ l) = α l) (hv : ∀ l ∈ Ico e S, v (κ l) = β l)
    (hrest : ∀ k, (∀ l ∈ Ico e S, κ l ≠ k) → i k = v k) :
    tail T n S e i v = 1 ∧ grade ht v = grade ht i + rest δ S e := by
  induction he using Nat.decreasingInduction generalizing i with
  | self =>
    have : i = v := funext fun k => hrest k (by simp)
    subst this
    simp [tail_self, rest_self]
  | of_succ e he ih =>
    have hmem : e ∈ Ico e S := mem_Ico.mpr ⟨le_rfl, he⟩
    have hsub : ∀ l ∈ Ico (e+1) S, l ∈ Ico e S := fun l hl => by
      have := mem_Ico.mp hl
      exact mem_Ico.mpr ⟨by omega, this.2⟩
    let m := Function.update i (κ e) (β e)
    have hne : ∀ l ∈ Ico (e+1) S, κ l ≠ κ e := fun l hl h => by
      have := hκ l (hsub l hl) e hmem h
      have := mem_Ico.mp hl
      omega
    obtain ⟨h1, h2⟩ := ih (i := m) (fun l hl l' hl' => hκ l (hsub l hl) l' (hsub l' hl'))
      (fun l hl => by rw [← hi l (hsub l hl)]; exact Function.update_of_ne (hne l hl) _ _)
      (fun l hl => hv l (hsub l hl)) (by
        intro k hk
        by_cases hke : k = κ e
        · subst hke
          rw [hv e hmem]
          exact Function.update_self _ _ _
        · rw [← hrest k ?_]
          · exact Function.update_of_ne hke _ _
          · intro l hl hlk
            by_cases hle : l = e
            · exact hke (by rw [← hlk, hle])
            · exact hk l (mem_Ico.mpr ⟨by have := mem_Ico.mp hl; omega, (mem_Ico.mp hl).2⟩) hlk)
    have hgm : grade ht m = grade ht i + δ e := by
      have := grade_update ht i (κ e) (β e)
      rw [hi e hmem, st.eq e he] at this
      change grade ht (Function.update i (κ e) (β e)) = _
      omega
    have hg : grade ht v = grade ht i + rest δ S e := by
      rw [h2, hgm, rest_succ he, add_assoc]
    refine ⟨?_, hg⟩
    have hcard : (univ.filter fun k => i k ≠ v k).card = S - e := by
      rw [← Nat.card_Ico]
      symm
      refine card_bij (fun l _ => κ l) ?_ (fun l hl l' hl' h => hκ l hl l' hl' h) ?_
      · intro l hl
        refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
        rw [hi l hl, hv l hl] at h
        have := st.eq l (mem_Ico.mp hl).2
        have := st.pos l (mem_Ico.mp hl).2
        rw [h] at *
        omega
      · intro k hk
        by_contra! hn
        exact (mem_filter.mp hk).2 (hrest k fun l hl => hn l hl)
    rw [tail_succ he, Matrix.mul_apply, sum_eq_single m]
    · rw [h1, mul_one]
      refine dmat_update ((st.raise e he).up (st.pos e he)) i (κ e) ?_
      rw [hi e hmem]
      exact st.edge e he
    · intro m' _ hm'
      by_contra hne'
      apply hm'
      have hD := left_ne_zero_of_mul hne'
      have ht' := right_ne_zero_of_mul hne'
      have g1 := dmat_grade (st.pos e he) (st.raise e he) hD
      have g2 := (st.tail_grade (e := e+1) he ht').1
      rw [rest_succ he] at hg
      obtain ⟨k, k1, k2, k3⟩ := dmat_grade_eq (st.pos e he) (st.raise e he) hD (by omega)
      obtain ⟨k4, k5⟩ := st.uniq e he _ _ k1 k2
      have h3 := st.tail_changes (e := e+1) he ht' (by omega)
      obtain ⟨f1, f2⟩ := st.change_final (i := i) (v := v) (k := k) (q := m' k)
        (by rw [← k3, hcard]; omega)
      obtain ⟨l, hl, hlk⟩ : ∃ l ∈ Ico e S, κ l = k := by
        by_contra! hn
        exact f1 (hrest k hn)
      have e1 : α l = α e := by rw [← hi l hl, hlk, k4]
      have e2 : β l = β e := by rw [← hv l hl, hlk, f2, k5]
      have e3 : l = e := st.delta_inj (mem_Ico.mp hl).2 he (by
        have q1 := st.eq l (mem_Ico.mp hl).2
        have q2 := st.eq e he
        rw [e1, e2] at q1
        omega)
      rw [k3, k5, ← hlk, e3]
    · exact fun h => absurd (mem_univ _) h

end Steps

end OddPowers
