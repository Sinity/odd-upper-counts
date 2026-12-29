import OddPowers.Steps
import OddPowers.Descent

/-!
# Lemma 7.1 of the paper: the guard moves

`column T S G v` is the column `v` of `D^(R-1)`, restricted to the upper set `G`. Its image under
`D` is zero on `G` and is the column `v` of `H` outside `G`.
-/

set_option linter.unusedSectionVars false

namespace OddPowers

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- A `K`-good site: there are `K` disjoint groups of places `p t 0, …, p t S`. At `p t 0` the site
has the letter `a`, and changing it to `b` leads into `G`. At `p t (e+1)` it has the letter `α e`,
and changing the letter `a = α 0` at `p t 1` to `b` does not lead into `G`. -/
def Good (a b : Q) (S : ℕ) (α : ℕ → Q) (G : Finset (Site Q n)) (K : ℕ) (u : Site Q n) : Prop :=
  ∃ p : Fin K → ℕ → Fin n,
    (∀ t t' l l', l ≤ S → l' ≤ S → p t l = p t' l' → t = t' ∧ l = l') ∧
    (∀ t, u (p t 0) = a ∧ Function.update u (p t 0) b ∈ G) ∧
    (∀ t, ∀ e < S, u (p t (e+1)) = α e) ∧
    (∀ t, Function.update u (p t 1) b ∉ G)

variable {T : Matrix Q Q F2} {ht : Q → ℕ} {a b : Q} {S : ℕ} {α β : ℕ → Q} {δ : ℕ → ℕ}

/-- The change of `x` on `G` for one variable `z v`. -/
def move (T : Matrix Q Q F2) (S : ℕ) (G : Finset (Site Q n)) (v : Site Q n) : Site Q n → F2 :=
  fun j => if j ∈ G then Steps.tail T n S 0 j v else 0

lemma mulVec_move (G : Finset (Site Q n)) (v i : Site Q n) :
    (dmat T n).mulVec (move T S G v) i =
      ∑ j ∈ G, dmat T n i j * Steps.tail T n S 0 j v := by
  rw [Matrix.mulVec, dotProduct]
  simp only [move, mul_ite, mul_zero]
  rw [← sum_filter]
  congr 1
  ext j
  simp

lemma move_zero (st : Steps T ht a b S α β δ) {G : Finset (Site Q n)}
    (up : ∀ i ∈ G, ∀ j, dmat T n i j ≠ 0 → j ∈ G) (v : Site Q n) {i : Site Q n} (hi : i ∈ G) :
    (dmat T n).mulVec (move T S G v) i = 0 := by
  rw [mulVec_move, sum_subset (subset_univ G) (f := fun j => dmat T n i j * Steps.tail T n S 0 j v)
    (fun j _ hj => by
      by_contra h
      exact hj (up i hi j (left_ne_zero_of_mul h)))]
  have h : (dmat T n * Steps.tail T n S 0) i v = 0 := by
    have h1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    rw [Steps.tail, pow_zero, ← pow_succ', Nat.sub_add_cancel h1, dmat_pow, st.nil, dmat_zero]
    rfl
  rwa [Matrix.mul_apply] at h

/-- Lemma 7.1. -/
theorem guard_move (st : Steps T ht a b S α β δ) {G : Finset (Site Q n)}
    (up : ∀ i ∈ G, ∀ j, dmat T n i j ≠ 0 → j ∈ G) {K : ℕ} {u : Site Q n}
    (hgood : Good a b S α G K u) (R : Finset (Site Q n)) (hR : ∀ w ∈ R, grade ht w = grade ht u)
    (hinj : Function.Injective ht) (hcard : (R.erase u).card < K) :
    ∃ x : Site Q n → F2, (∀ j, x j ≠ 0 → j ∈ G ∧ grade ht j ≤ grade ht u + 1) ∧
      (∀ i ∈ G, (dmat T n).mulVec x i = 0) ∧ (dmat T n).mulVec x u = 1 ∧
      ∀ w ∈ R, w ≠ u → (dmat T n).mulVec x w = 0 := by
  classical
  obtain ⟨p, hp, hpa, hpe, hpb⟩ := hgood
  have hT : Raises T ht 1 := by
    have := st.raise 0 st.posS
    rwa [pow_zero, pow_one, st.dz] at this
  have hTup : Up T ht := hT.up one_pos
  have hedge : T a b ≠ 0 := by
    have := st.edge 0 st.posS
    rwa [pow_zero, pow_one, st.az, st.bz] at this
  -- the sites `v`
  have hv : ∀ t, ∃ v : Site Q n, v (p t 0) = b ∧ (∀ e < S, v (p t (e+1)) = β e) ∧
      ∀ k, (∀ l ≤ S, p t l ≠ k) → v k = u k := by
    intro t
    let v : Site Q n := fun k => if k = p t 0 then b else
      if h : ∃ e < S, p t (e+1) = k then β (Classical.choose h) else u k
    refine ⟨v, ite_eq_left rfl, fun e he => ?_, fun k hk => ?_⟩
    · have h1 : p t (e+1) ≠ p t 0 := fun h => by
        have := (hp t t (e+1) 0 (by omega) (by omega) h).2
        omega
      have h2 : ∃ e' < S, p t (e'+1) = p t (e+1) := ⟨e, he, rfl⟩
      change (if p t (e+1) = p t 0 then b else _) = _
      rw [ite_eq_right h1, dite_eq_left h2]
      have h3 := Classical.choose_spec h2
      have h4 := (hp t t _ _ (by have := h3.1; omega) (by omega) h3.2).2
      congr 1
      omega
    · have h1 : k ≠ p t 0 := fun h => hk 0 (Nat.zero_le _) h.symm
      have h2 : ¬ ∃ e < S, p t (e+1) = k := fun ⟨e, he, h⟩ => hk (e+1) (by omega) h
      change (if k = p t 0 then b else _) = _
      rw [ite_eq_right h1, dite_eq_right h2]
  choose v hvb hve hvu using hv
  let u₁ : Fin K → Site Q n := fun t => Function.update u (p t 0) b
  have hug : ∀ t, grade ht (u₁ t) = grade ht u + 1 := by
    intro t
    have h1 := grade_update ht u (p t 0) b
    have h2 := st.eq 0 st.posS
    rw [st.az, st.bz, st.dz] at h2
    rw [(hpa t).1, h2] at h1
    change grade ht (Function.update u (p t 0) b) = _
    omega
  -- the value `1` in the row `u`
  have htail : ∀ t, Steps.tail T n S 0 (u₁ t) (v t) = 1 ∧
      grade ht (v t) = grade ht (u₁ t) + Steps.rest δ S 0 := by
    intro t
    have hne : ∀ l < S, p t (l+1) ≠ p t 0 := fun l hl h => by
      have := (hp t t (l+1) 0 (by omega) (by omega) h).2
      omega
    refine st.tail_eq_one (Nat.zero_le _) (fun l => p t (l+1)) ?_ ?_ ?_ ?_
    · intro l hl l' hl' h
      have := (hp t t _ _ (by have := mem_Ico.mp hl; omega) (by have := mem_Ico.mp hl'; omega) h).2
      omega
    · intro l hl
      rw [← hpe t l (mem_Ico.mp hl).2]
      exact Function.update_of_ne (hne l (mem_Ico.mp hl).2) _ _
    · exact fun l hl => hve t l (mem_Ico.mp hl).2
    · intro k hk
      by_cases h0 : k = p t 0
      · subst h0
        rw [hvb t]
        exact Function.update_self _ _ _
      · rw [hvu t k ?_]
        · exact Function.update_of_ne h0 _ _
        · intro l hl hlk
          rcases Nat.eq_zero_or_pos l with rfl | hpos
          · exact h0 hlk.symm
          · refine hk (l-1) (mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩) ?_
            rw [Nat.sub_add_cancel hpos, hlk]
  have hdiff : ∀ t k, u k ≠ v t k → ∃ l ≤ S, p t l = k := by
    intro t k hk
    by_contra! hn
    exact hk (hvu t k hn).symm
  have hone : ∀ t, (dmat T n).mulVec (move T S G (v t)) u = 1 := by
    intro t
    rw [mulVec_move, sum_eq_single_of_mem (u₁ t) (hpa t).2]
    · rw [(htail t).1, mul_one]
      exact dmat_update hTup u (p t 0) (by rw [(hpa t).1]; exact hedge)
    · intro j hj hne
      by_contra hne'
      apply hne
      have hD := left_ne_zero_of_mul hne'
      have ht' := right_ne_zero_of_mul hne'
      have g1 := dmat_grade one_pos hT hD
      have g2 := (st.tail_grade (Nat.zero_le _) ht').1
      have g3 := (htail t).2
      have g4 := hug t
      obtain ⟨k, k1, k2, k3⟩ := dmat_grade_eq one_pos hT hD (by omega)
      have k6 := st.uniq 0 st.posS (u k) (j k) (by rwa [pow_zero, pow_one]) (by rw [st.dz]; exact k2)
      rw [st.az, st.bz] at k6
      have h3 := st.tail_changes (Nat.zero_le _) ht' (by omega)
      have hcard : S + 1 ≤ (univ.filter fun k => u k ≠ v t k).card := by
        rw [← card_range (S+1)]
        refine card_le_card_of_injOn (p t) ?_ ?_
        · intro l hl
          have hl' : l < S + 1 := mem_range.mp hl
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases Nat.eq_zero_or_pos l with rfl | hpos
          · rw [(hpa t).1, hvb t]
            rintro rfl
            exact lt_irrefl _ (hTup _ _ hedge)
          · obtain ⟨e, rfl⟩ : ∃ e, l = e + 1 := ⟨l-1, by omega⟩
            rw [hpe t e (by omega), hve t e (by omega)]
            intro h
            have q1 := st.eq e (by omega)
            have q2 := st.pos e (by omega)
            rw [h] at q1
            omega
        · intro l hl l' hl' h
          have h1 : l < S + 1 := mem_range.mp hl
          have h2 : l' < S + 1 := mem_range.mp hl'
          exact (hp t t l l' (by omega) (by omega) h).2
      obtain ⟨f1, f2⟩ := st.change_final (i := u) (v := v t) (k := k) (q := j k)
        (by rw [← k3]; omega)
      obtain ⟨l, hl, hlk⟩ := hdiff t k f1
      have hjb : j = Function.update u k b := by rw [k3, k6.2]
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · rw [hjb, ← hlk]
      · exfalso
        obtain ⟨e, rfl⟩ : ∃ e, l = e + 1 := ⟨l-1, by omega⟩
        have e1 : α e = a := by rw [← hpe t e (by omega), hlk, k6.1]
        have e2 : β e = b := by rw [← hve t e (by omega), hlk, f2, k6.2]
        have e3 : e = 0 := st.delta_inj (by omega) st.posS (by
          have q1 := st.eq e (by omega)
          have q2 := st.eq 0 st.posS
          rw [e1, e2] at q1
          rw [st.az, st.bz] at q2
          omega)
        subst e3
        apply hpb t
        rw [← zero_add 1, hlk, ← hjb]
        exact hj
  -- one of the columns is zero in the other rows
  obtain ⟨t, hzero⟩ : ∃ t, ∀ w ∈ R, w ≠ u → (dmat T n).mulVec (move T S G (v t)) w = 0 := by
    by_contra! hn
    choose w hwR hwu hwne using hn
    have hplace : ∀ t, ∀ k, ht (u k) < ht (w t k) → ∃ l ≤ S, p t l = k := by
      intro t k hk
      have h := hwne t
      rw [mulVec_move] at h
      obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero h
      have h1 := dmat_le hTup (left_ne_zero_of_mul hj) k
      have h2 := (st.tail_grade (Nat.zero_le _) (right_ne_zero_of_mul hj)).2 k
      apply hdiff t k
      intro h3
      rw [h3] at hk
      omega
    have hw : Function.Injective w := by
      intro t t' h
      obtain ⟨k, hk⟩ : ∃ k, ht (u k) < ht (w t k) := by
        by_contra! hle
        apply hwu t
        have h1 : ∑ k, ht (w t k) = ∑ k, ht (u k) := hR _ (hwR t)
        have h2 := (sum_eq_sum_iff_of_le fun k (_ : k ∈ univ) => hle k).mp h1
        exact funext fun k => hinj (h2 k (mem_univ k))
      obtain ⟨l, hl, hlk⟩ := hplace t k hk
      obtain ⟨l', hl', hlk'⟩ := hplace t' k (h ▸ hk)
      exact (hp t t' l l' hl hl' (hlk.trans hlk'.symm)).1
    have hle := card_le_card_of_injOn (s := (univ : Finset (Fin K))) (t := R.erase u) w
      (fun t _ => mem_erase.mpr ⟨hwu t, hwR t⟩) (fun t _ t' _ h => hw h)
    rw [card_univ, Fintype.card_fin] at hle
    omega
  refine ⟨move T S G (v t), fun j hj => ?_, fun i hi => move_zero st up _ hi, hone t, hzero⟩
  unfold move at hj
  split_ifs at hj with hjG
  · have g2 := (st.tail_grade (Nat.zero_le _) hj).1
    have g3 := (htail t).2
    have g4 := hug t
    exact ⟨hjG, by omega⟩
  · exact absurd rfl hj

/-- The hypotheses of the descent hold for an upper set and the sites that are not good. -/
theorem guard (st : Steps T ht a b S α β δ) (hinj : Function.Injective ht) {G : Finset (Site Q n)}
    (up : ∀ i ∈ G, ∀ j, dmat T n i j ≠ 0 → j ∈ G) {bad : Finset (Site Q n)} (hsub : G ⊆ bad)
    {K : ℕ} (hbad : ∀ u, u ∉ bad → Good a b S α G K u) {M : ℕ} (hM : ∀ i : Site Q n, grade ht i ≤ M) :
    Descent.Guard (dmat T n) (grade ht) G bad M K := by
  have hT : Raises T ht 1 := by
    have := st.raise 0 st.posS
    rwa [pow_zero, pow_one, st.dz] at this
  refine ⟨fun i j h => dmat_grade one_pos hT h, up, hsub, hM, fun r R hR hne hcard => ?_⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨x, h1, h2, h3, h4⟩ := guard_move st up (hbad u (hR u hu).2) R
    (fun w hw => (hR w hw).1.trans (hR u hu).1.symm) hinj
    (lt_of_le_of_lt (card_le_card (erase_subset _ _)) hcard)
  refine ⟨x, fun j hj => ?_, h2, ?_⟩
  · rw [← (hR u hu).1]
    exact h1 j hj
  · rw [sum_eq_single_of_mem u hu h4, h3]
    exact one_ne_zero

end OddPowers
