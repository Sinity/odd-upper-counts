import DescentParity.Marks
import DescentParity.Activity

/-! # Activity spreads

Lemma 4.2 (label l:spread). The two reading orders are instances of `Reading`: the sites
outside a block come first, then the sites of the block by size. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace DescentParity
open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A reading order. `Blk` is the last block, and `start s` is the time at which the sets of
size at least s in this block begin. -/
structure Reading (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  rank : Finset Ω → ℕ
  inj : Function.Injective rank
  Blk : Finset Ω → Prop
  start : ℕ → ℕ
  sub : ∀ u v, u ⊂ v → rank u < rank v
  up : ∀ u v, u ⊆ v → Blk u → Blk v
  spec : ∀ u s, rank u < start s ↔ (Blk u → u.card < s)

variable (R : Reading Ω)

namespace Reading
variable {R}

lemma z_known {θ : ℕ} {x y : Finset Ω → Bool} {v : Finset Ω}
    (h : trunc R.rank θ y = trunc R.rank θ x) (hv : ∀ u, u ⊂ v → R.rank u < θ) :
    z y v = z x v :=
  z_congr v fun u hu => trunc_eq.mp h u (hv u hu)

lemma z_level {θ n : ℕ} (hθ : R.start n ≤ θ) {x y : Finset Ω → Bool} {v : Finset Ω}
    (h : trunc R.rank θ y = trunc R.rank θ x) (hv : v.card ≤ n) : z y v = z x v :=
  z_known h fun u hu => lt_of_lt_of_le
    ((R.spec u n).mpr fun _ => (card_lt_card hu).trans_le hv) hθ

/-- The last active site below Y decides z(Y). -/
lemma last_site {θ n : ℕ} (hθ : R.start n ≤ θ) {x y y' : Finset Ω → Bool} {Y v : Finset Ω}
    (hY : Y.card = n + 1) (hv : v ⊂ Y) (hn : v.card = n) (act : z x v = 1) (hθv : θ ≤ R.rank v)
    (later : ∀ u, R.rank v < R.rank u → u ⊂ Y → u.card = n → z x u = 0)
    (hy : trunc R.rank θ y = trunc R.rank θ x) (hy' : trunc R.rank θ y' = trunc R.rank θ x)
    (zy : z y Y = 0) (zy' : z y' Y = 0)
    (agree : trunc R.rank (R.rank v) y = trunc R.rank (R.rank v) y') : y v = y' v := by
  have others : ∀ u ∈ Y.ssubsets.erase v, w y u = w y' u := by
    intro u hu
    obtain ⟨hne, hu⟩ := mem_erase.mp hu
    have hu := mem_ssubsets.mp hu
    rcases lt_or_gt_of_ne (fun e => hne (R.inj e) : R.rank u ≠ R.rank v) with h | h
    · refine w_congr u fun t ht => trunc_eq.mp agree t ?_
      rcases ht.eq_or_ssubset with rfl | ht
      · exact h
      · exact (R.sub t u ht).trans h
    · have size : u.card = n := by
        have h1 : u.card < n + 1 := hY ▸ card_lt_card hu
        have h2 : ¬ R.rank u < R.start n := by omega
        rw [R.spec] at h2
        push Not at h2
        omega
      have zu := later u h hu size
      have e : z y u = 0 := (z_level hθ hy size.le).trans zu
      have e' : z y' u = 0 := (z_level hθ hy' size.le).trans zu
      simp [w, e, e']
  rw [z_eq, ← add_sum_erase _ _ (mem_ssubsets.mpr hv)] at zy zy'
  rw [sum_congr rfl others] at zy
  have e : w y v = w y' v := add_right_cancel (zy.trans zy'.symm)
  have a : z y v = 1 := (z_level hθ hy hn.le).trans act
  have a' : z y' v = 1 := (z_level hθ hy' hn.le).trans act
  have hv0 := z_ne act
  cases h : y v <;> cases h' : y' v <;> simp [w, hv0, a, a', h, h'] at e ⊢

end Reading

/-- No marks in F(A, V) from A on and before the time θ. -/
def quiet (E : Finset (Finset Ω → Bool)) (A V : Finset Ω) (θ : ℕ) (x : Finset Ω → Bool) : Prop :=
  ∀ v, v ≠ ∅ → v ⊂ V → (A \ v).card ≤ 1 → R.rank A ≤ R.rank v → R.rank v < θ →
    ¬ mark R.rank E v x

variable {R}

lemma quiet_congr {E : Finset (Finset Ω → Bool)} {A V : Finset Ω} {θ : ℕ} {x y : Finset Ω → Bool}
    (h : trunc R.rank θ y = trunc R.rank θ x) : quiet R E A V θ y ↔ quiet R E A V θ x := by
  unfold quiet
  refine forall_congr' fun v => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun hv => ?_
  rw [mark_congr (trunc_mono hv.le h)]

lemma quiet_mono {E : Finset (Finset Ω → Bool)} {A V : Finset Ω} {θ θ' : ℕ}
    (h : ∀ v, R.rank v < θ → R.rank v < θ')
    {x : Finset Ω → Bool} (q : quiet R E A V θ' x) : quiet R E A V θ x :=
  fun v a b c d e => q v a b c d (h v e)

/-- The product ∏_{2 ≤ e ≤ d} (1 − (7/8)^e). -/
def gam (d : ℕ) : ℝ := ∏ e ∈ Icc 2 d, (1 - (7 / 8 : ℝ) ^ e)

lemma gam_one : gam 1 = 1 := by simp [gam]

lemma gam_succ {d : ℕ} (h : 1 ≤ d) : gam (d + 1) = gam d * (1 - (7 / 8 : ℝ) ^ (d + 1)) := by
  rw [gam, prod_Icc_succ_top (by omega)]
  rfl

/-- Concavity of 1 − (7/8)^t, in the form used below. -/
lemma chord {t D : ℕ} (h : t ≤ D) (hD : 0 < D) :
    (7 / 8 : ℝ) ^ t ≤ (7 / 8 : ℝ) ^ D + (1 - (7 / 8 : ℝ) ^ D) * (((D : ℝ) - t) / D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : (t : ℝ) ≤ D := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((D : ℝ) - t) / D := div_nonneg (by linarith) hD'.le
  have h1 : (0 : ℝ) ≤ (t : ℝ) / D := by positivity
  have h2 : ((D : ℝ) - t) / D + (t : ℝ) / D = 1 := by field_simp; ring
  have c := (convexOn_rpow_left (b := (7 / 8 : ℝ)) (by norm_num)).2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (D : ℝ)) h0 h1 h2
  have e : ((D : ℝ) - t) / D * 0 + t / D * D = t := by field_simp; ring
  simp only [smul_eq_mul, e, Real.rpow_natCast, Real.rpow_zero] at c
  have e2 : (t : ℝ) / D = 1 - ((D : ℝ) - t) / D := by field_simp; ring
  rw [e2] at c
  linarith

/-- The value C_X of the paper fails: no set X ∖ {j} with j ∈ X ∖ A is active. -/
def fails (A X : Finset Ω) (y : Finset Ω → Bool) : Prop := ∀ j ∈ X \ A, z y (X.erase j) = 0

/-- Equation (e:CX), with the marks. -/
theorem level_bound (E : Finset (Finset Ω → Bool)) {A V : Finset Ω} (blk : R.Blk A)
    (x₀ : Finset Ω → Bool) (act : z x₀ A = 1) (d : ℕ) :
    ∀ X : Finset Ω, A ⊆ X → X ⊆ V → (X \ A).card = d + 1 →
      (((cls R.rank E (R.rank A) x₀).filter fun y =>
        fails A X y ∧ quiet R E A V (max (R.rank A) (R.start (X.card - 1))) y).card : ℝ) ≤
      (1 - gam (d + 1)) * (cls R.rank E (R.rank A) x₀).card := by
  set C := cls R.rank E (R.rank A) x₀ with hC
  induction d with
  | zero =>
    intro X hAX _ hd
    obtain ⟨j, hj⟩ := card_eq_one.mp hd
    have e : X.erase j = A := by
      rw [erase_eq, ← hj, sdiff_sdiff_right_self]
      exact inf_eq_right.mpr hAX
    have none : (C.filter fun y => fails A X y ∧
        quiet R E A V (max (R.rank A) (R.start (X.card - 1))) y) = ∅ := by
      refine filter_eq_empty_iff.mpr fun y hy h => ?_
      have h1 := h.1 j (by rw [hj]; exact mem_singleton_self j)
      rw [e, Reading.z_known (mem_cls.mp hy).2 (fun u hu => R.sub u A hu), act] at h1
      exact one_ne_zero h1
    rw [none]
    simp [gam_one]
  | succ d ih =>
    intro X hAX hXV hd
    set J := X \ A with hJ
    have hXc : J.card + A.card = X.card := card_sdiff_add_card_eq_card hAX
    obtain ⟨n, hn⟩ : ∃ n, X.card = n + 2 := ⟨X.card - 2, by omega⟩
    set θ := max (R.rank A) (R.start n) with hθ
    set θ' := max (R.rank A) (R.start (X.card - 1)) with hθ'
    have hθn : R.start n ≤ θ := le_max_right _ _
    have hθA : R.rank A ≤ θ := le_max_left _ _
    have hn1 : X.card - 1 = n + 1 := by omega
    have θθ' : ∀ v, R.rank v < θ → R.rank v < θ' := by
      intro v hv
      rcases lt_max_iff.mp hv with h | h
      · exact lt_max_of_lt_left h
      · refine lt_max_of_lt_right ((R.spec v _).mpr fun hb => ?_)
        have := (R.spec v n).mp h hb
        omega
    -- the sums z(X ∖ {j}) that a site u touches
    have memJ : ∀ {j}, j ∈ J ↔ j ∈ X ∧ j ∉ A := mem_sdiff
    let edge : (Finset Ω → Bool) → Ω → Prop := fun y j =>
      ∃ l ∈ J, l ≠ j ∧ z y ((X.erase j).erase l) = 1
    let t : (Finset Ω → Bool) → ℕ := fun y => (J.filter (edge y)).card
    have two_out : ∀ {j l}, j ∈ J → l ∈ J → l ≠ j → ((X.erase j).erase l).card = n := by
      intro j l hj hl hne
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne, (memJ.mp hl).1⟩),
        card_erase_of_mem (memJ.mp hj).1]
      omega
    have edge_congr : ∀ {x y : Finset Ω → Bool}, trunc R.rank θ y = trunc R.rank θ x →
        ∀ j ∈ J, (edge y j ↔ edge x j) := by
      intro x y h j hj
      refine exists_congr fun l => and_congr_right fun hl => and_congr_right fun hne => ?_
      rw [Reading.z_level hθn h (two_out hj hl hne).le]
    -- first bound: read the sites of size n
    have first : ∑ y ∈ C, (if fails A X y ∧ quiet R E A V θ' y then (1 : ℝ) else 0) ≤
        ∑ y ∈ C, if quiet R E A V θ y then (7 / 8 : ℝ) ^ t y else 0 := by
      refine sum_le_of_cls R.rank C θ _ _ fun x hx => ?_
      obtain ⟨hxE, hxA⟩ := mem_cls.mp hx
      have hCC : cls R.rank C θ x = cls R.rank E θ x := by
        ext y
        simp only [mem_cls, hC]
        exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, (trunc_mono hθA c).trans hxA⟩, c⟩⟩
      rw [hCC]
      by_cases hq : quiet R E A V θ x
      swap
      · refine sum_le_sum fun y hy => ?_
        have hy' := (mem_cls.mp hy).2
        have : ¬ quiet R E A V θ y := fun h => hq ((quiet_congr hy').mp h)
        rw [ite_eq_right fun h => this (quiet_mono θθ' h.2), ite_eq_right this]
      have rhs : ∑ y ∈ cls R.rank E θ x, (if quiet R E A V θ y then (7 / 8 : ℝ) ^ t y else 0) =
          (7 / 8 : ℝ) ^ t x * (cls R.rank E θ x).card := by
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun y hy => ?_
        have hy' := (mem_cls.mp hy).2
        rw [ite_eq_left ((quiet_congr hy').mpr hq)]
        congr 1
        exact congrArg card (filter_congr (edge_congr hy'))
      rw [rhs, sum_boole]
      let N : Finset Ω → Finset Ω := fun v =>
        if θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ X then J.filter (· ∉ v) else ∅
      have hN : ∀ {v j}, j ∈ N v ↔
          (θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ X) ∧ j ∈ J ∧ j ∉ v := by
        intro v j
        by_cases h : θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ X
        · simp only [N, ite_eq_left h, mem_filter]
          exact ⟨fun a => ⟨h, a⟩, fun a => a.2⟩
        · simp only [N, ite_eq_right h, notMem_empty, false_iff]
          exact fun a => h a.1
      have run := zero_run R.inj E
        (fun y => y ∈ cls R.rank E θ x ∧ fails A X y ∧ quiet R E A V θ' y) N ?_ ?_ ?_ θ x
      · refine le_trans (le_of_eq ?_) (run.trans ?_)
        · congr 2
          ext y
          simp only [mem_filter]
          tauto
        · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card fun j hj => ?_)
          obtain ⟨hj, l, hl, hne, act'⟩ := mem_filter.mp hj
          have sub1 : (X.erase j).erase l ⊂ X :=
            (erase_subset _ _).trans_ssubset (erase_ssubset (memJ.mp hj).1)
          have hAv : A ⊆ (X.erase j).erase l := fun a ha =>
            mem_erase.mpr ⟨fun e => (memJ.mp hl).2 (e ▸ ha),
              mem_erase.mpr ⟨fun e => (memJ.mp hj).2 (e ▸ ha), hAX ha⟩⟩
          have late : θ ≤ R.rank ((X.erase j).erase l) := by
            refine max_le ?_ ?_
            · rcases hAv.eq_or_ssubset with e | h
              · rw [← e]
              · exact (R.sub _ _ h).le
            · rw [← not_lt, R.spec]
              exact fun h => absurd (h (R.up _ _ hAv blk)) (by rw [two_out hj hl hne]; omega)
          exact mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, late⟩,
            hN.mpr ⟨⟨late, two_out hj hl hne, act', sub1⟩, hj, by simp⟩⟩
      · intro v
        by_cases h : θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ X
        · have : N v ⊆ X \ v := fun j hj =>
            mem_sdiff.mpr ⟨(memJ.mp (hN.mp hj).2.1).1, (hN.mp hj).2.2⟩
          have c1 := card_le_card this
          have c2 : (X \ v).card + v.card = X.card := card_sdiff_add_card_eq_card h.2.2.2.subset
          have := h.2.1
          omega
        · simp only [N, ite_eq_right h, card_empty, Nat.zero_le]
      · rintro v ⟨j, hj⟩ y _ ⟨_, _, hq'⟩
        obtain ⟨⟨h1, h2, h3, h4⟩, hjJ, hjv⟩ := hN.mp hj
        refine hq' v (z_ne h3) (h4.trans_subset hXV) ?_ (hθA.trans h1) ?_
        · have : A \ v ⊆ (X \ v).erase j := fun a ha => by
            obtain ⟨ha, hav⟩ := mem_sdiff.mp ha
            exact mem_erase.mpr ⟨fun e => (memJ.mp hjJ).2 (e ▸ ha), mem_sdiff.mpr ⟨hAX ha, hav⟩⟩
          have c1 := card_le_card this
          rw [card_erase_of_mem (mem_sdiff.mpr ⟨(memJ.mp hjJ).1, hjv⟩)] at c1
          have c2 : (X \ v).card + v.card = X.card := card_sdiff_add_card_eq_card h4.subset
          omega
        · exact lt_max_of_lt_right ((R.spec v _).mpr fun _ => by omega)
      · rintro v j hj later y _ y' _ ⟨hy, fy, _⟩ ⟨hy', fy', _⟩ agree
        obtain ⟨⟨h1, h2, h3, h4⟩, hjJ, hjv⟩ := hN.mp hj
        have hjX := (memJ.mp hjJ).1
        have cY : (X.erase j).card = n + 1 := by rw [card_erase_of_mem hjX]; omega
        have sY : v ⊂ X.erase j := by
          refine (subset_erase.mpr ⟨h4.subset, hjv⟩).ssubset_of_ne fun e => ?_
          rw [← e] at cY
          omega
        refine Reading.last_site hθn cY sY h2 h3 h1 ?_ (mem_cls.mp hy).2 (mem_cls.mp hy').2
          (fy j hjJ) (fy' j hjJ) agree
        intro u hu hus hun
        refine (bit_cases _).resolve_right fun hz => later u hu (hN.mpr ⟨⟨h1.trans hu.le, hun, hz,
          hus.trans (erase_ssubset hjX)⟩, hjJ, fun h => ?_⟩)
        exact (mem_erase.mp (hus.subset h)).1 rfl
    -- second bound: average the number of elements with an edge
    have hJ0 : 0 < J.card := by omega
    set D : ℕ := J.card with hD
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hJ0
    have tle : ∀ y, t y ≤ D := fun y => card_filter_le _ _
    have q1 : (0 : ℝ) ≤ 1 - (7 / 8 : ℝ) ^ D := by
      have := pow_le_one₀ (n := D) (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num)
      linarith
    have second : ∑ y ∈ C, (if quiet R E A V θ y then (D : ℝ) - t y else 0) ≤
        D * ((1 - gam (d + 1)) * C.card) := by
      have e : ∀ y, (if quiet R E A V θ y then (D : ℝ) - t y else 0) =
          ∑ j ∈ J, if ¬ edge y j ∧ quiet R E A V θ y then (1 : ℝ) else 0 := by
        intro y
        by_cases h : quiet R E A V θ y
        · simp only [h, and_true, ite_true, sum_boole]
          have := card_filter_add_card_filter_not (s := J) (edge y)
          rw [← hD] at this
          rw [← this, Nat.cast_add]
          ring
        · simp [h]
      simp only [e]
      rw [sum_comm, hD, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj => ?_
      rw [sum_boole]
      have hjX := (memJ.mp hj).1
      have eJ : X.erase j \ A = J.erase j := by rw [hJ, erase_sdiff_comm]
      have cY : (X.erase j).card - 1 = n := by rw [card_erase_of_mem hjX]; omega
      have := ih (X.erase j) (subset_erase.mpr ⟨hAX, (memJ.mp hj).2⟩)
        ((erase_subset _ _).trans hXV) (by rw [eJ, card_erase_of_mem hj]; omega)
      rw [cY, ← hθ] at this
      refine le_trans ?_ this
      refine Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun y _ h => ⟨?_, h.2⟩))
      intro l hl
      rw [eJ] at hl
      obtain ⟨hne, hl⟩ := mem_erase.mp hl
      exact (bit_cases _).resolve_right fun hz => h.1 ⟨l, hl, hne, hz⟩
    have third : ∑ y ∈ C, (if quiet R E A V θ y then (7 / 8 : ℝ) ^ t y else 0) ≤
        (7 / 8 : ℝ) ^ D * C.card + (1 - (7 / 8 : ℝ) ^ D) / D *
          ∑ y ∈ C, (if quiet R E A V θ y then (D : ℝ) - t y else 0) := by
      rw [mul_sum, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      split
      · refine (chord (tle y) hJ0).trans (le_of_eq ?_)
        ring
      · simp only [mul_zero, add_zero]
        positivity
    rw [← sum_boole]
    refine first.trans (third.trans ?_)
    have m := mul_le_mul_of_nonneg_left second (div_nonneg q1 hD0.le)
    have e3 : (1 - (7 / 8 : ℝ) ^ D) / D * (D * ((1 - gam (d + 1)) * C.card)) =
        (1 - (7 / 8 : ℝ) ^ D) * ((1 - gam (d + 1)) * C.card) := by
      field_simp
    rw [e3] at m
    rw [gam_succ (by omega : 1 ≤ d + 1), show d + 1 + 1 = D from hd.symm]
    linarith

/-- Lemma 4.2 with the failures counted. V stays inactive and there is no mark in F(A, V). -/
theorem spread_fail (E : Finset (Finset Ω → Bool)) {A V : Finset Ω} (hAV : A ⊂ V) (blk : R.Blk A)
    (x₀ : Finset Ω → Bool) (act : z x₀ A = 1) :
    (((cls R.rank E (R.rank A) x₀).filter fun y =>
        z y V = 0 ∧ quiet R E A V (R.rank V) y).card : ℝ) ≤
      (1 - 1 / 8 * gam (V \ A).card) * (cls R.rank E (R.rank A) x₀).card := by
  set C := cls R.rank E (R.rank A) x₀ with hC
  have hVc : (V \ A).card + A.card = V.card := card_sdiff_add_card_eq_card hAV.subset
  have hlt : A.card < V.card := card_lt_card hAV
  obtain ⟨n, hn⟩ : ∃ n, V.card = n + 1 := ⟨V.card - 1, by omega⟩
  set θ := max (R.rank A) (R.start n) with hθ
  have hθn : R.start n ≤ θ := le_max_right _ _
  have hθA : R.rank A ≤ θ := le_max_left _ _
  have quietV : ∀ {y}, quiet R E A V (R.rank V) y → quiet R E A V θ y :=
    fun h v a b c d _ => h v a b c d (R.sub _ _ b)
  let t : (Finset Ω → Bool) → ℕ := fun y => if fails A V y then 0 else 1
  have fails_congr : ∀ {x y : Finset Ω → Bool}, trunc R.rank θ y = trunc R.rank θ x →
      (fails A V y ↔ fails A V x) := by
    intro x y h
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Reading.z_level hθn h (by rw [card_erase_of_mem (mem_sdiff.mp hj).1]; omega)]
  have first : ∑ y ∈ C, (if z y V = 0 ∧ quiet R E A V (R.rank V) y then (1 : ℝ) else 0) ≤
      ∑ y ∈ C, if quiet R E A V θ y then (7 / 8 : ℝ) ^ t y else 0 := by
    refine sum_le_of_cls R.rank C θ _ _ fun x hx => ?_
    obtain ⟨hxE, hxA⟩ := mem_cls.mp hx
    have hCC : cls R.rank C θ x = cls R.rank E θ x := by
      ext y
      simp only [mem_cls, hC]
      exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, (trunc_mono hθA c).trans hxA⟩, c⟩⟩
    rw [hCC]
    by_cases hq : quiet R E A V θ x
    swap
    · refine sum_le_sum fun y hy => ?_
      have hy' := (mem_cls.mp hy).2
      have : ¬ quiet R E A V θ y := fun h => hq ((quiet_congr hy').mp h)
      rw [ite_eq_right fun h => this (quietV h.2), ite_eq_right this]
    have rhs : ∑ y ∈ cls R.rank E θ x, (if quiet R E A V θ y then (7 / 8 : ℝ) ^ t y else 0) =
        (7 / 8 : ℝ) ^ t x * (cls R.rank E θ x).card := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y hy => ?_
      have hy' := (mem_cls.mp hy).2
      rw [ite_eq_left ((quiet_congr hy').mpr hq)]
      simp only [t, fails_congr hy']
    rw [rhs, sum_boole]
    let N : Finset Ω → Finset Unit := fun v =>
      if θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ V then {()} else ∅
    have hN : ∀ {v j}, j ∈ N v ↔ θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ V := by
      intro v j
      by_cases h : θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ V
      · simp only [N, ite_eq_left h, mem_singleton]
        exact ⟨fun _ => h, fun _ => trivial⟩
      · simp only [N, ite_eq_right h, notMem_empty, false_iff]
        exact h
    have run := zero_run R.inj E
      (fun y => y ∈ cls R.rank E θ x ∧ z y V = 0 ∧ quiet R E A V (R.rank V) y) N ?_ ?_ ?_ θ x
    · refine le_trans (le_of_eq ?_) (run.trans ?_)
      · congr 2
        ext y
        simp only [mem_filter]
        tauto
      · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        by_cases hf : fails A V x
        · simp only [t, ite_eq_left hf, Nat.zero_le]
        · simp only [t, ite_eq_right hf]
          unfold fails at hf
          push Not at hf
          obtain ⟨j, hj, act'⟩ := hf
          have act' := (bit_cases _).resolve_left act'
          obtain ⟨hjV, hjA⟩ := mem_sdiff.mp hj
          have cY : (V.erase j).card = n := by rw [card_erase_of_mem hjV]; omega
          have hAv : A ⊆ V.erase j := subset_erase.mpr ⟨hAV.subset, hjA⟩
          have late : θ ≤ R.rank (V.erase j) := by
            refine max_le ?_ ?_
            · rcases hAv.eq_or_ssubset with e | h
              · rw [← e]
              · exact (R.sub _ _ h).le
            · rw [← not_lt, R.spec]
              exact fun h => absurd (h (R.up _ _ hAv blk)) (by omega)
          exact card_pos.mpr ⟨(), mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, late⟩,
            hN.mpr ⟨late, cY, act', erase_ssubset hjV⟩⟩⟩
    · intro v
      by_cases h : θ ≤ R.rank v ∧ v.card = n ∧ z x v = 1 ∧ v ⊂ V
      · simp only [N, ite_eq_left h, card_singleton]; omega
      · simp only [N, ite_eq_right h, card_empty, Nat.zero_le]
    · rintro v ⟨j, hj⟩ y _ ⟨_, _, hq'⟩
      obtain ⟨h1, h2, h3, h4⟩ := hN.mp hj
      refine hq' v (z_ne h3) h4 ?_ (hθA.trans h1) (R.sub _ _ h4)
      have c1 := card_le_card (sdiff_subset_sdiff hAV.subset (subset_refl v))
      have c2 : (V \ v).card + v.card = V.card := card_sdiff_add_card_eq_card h4.subset
      omega
    · rintro v j hj later y _ y' _ ⟨hy, zy, _⟩ ⟨hy', zy', _⟩ agree
      obtain ⟨h1, h2, h3, h4⟩ := hN.mp hj
      refine Reading.last_site hθn hn h4 h2 h3 h1 ?_ (mem_cls.mp hy).2 (mem_cls.mp hy').2
        zy zy' agree
      intro u hu hus hun
      exact (bit_cases _).resolve_right fun hz => later u hu (hN.mpr ⟨h1.trans hu.le, hun, hz, hus⟩)
  have before := level_bound E blk x₀ act ((V \ A).card - 1) V hAV.subset subset_rfl (by omega)
  rw [show (V \ A).card - 1 + 1 = (V \ A).card by omega, show V.card - 1 = n by omega, ← hθ,
    ← hC, ← sum_boole] at before
  have second : ∑ y ∈ C, (if quiet R E A V θ y then (7 / 8 : ℝ) ^ t y else 0) ≤
      ∑ y ∈ C, (7 / 8 + 1 / 8 * if fails A V y ∧ quiet R E A V θ y then (1 : ℝ) else 0) := by
    refine sum_le_sum fun y _ => ?_
    by_cases h1 : quiet R E A V θ y <;> by_cases h2 : fails A V y <;> simp [h1, h2, t] <;> norm_num
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at second
  rw [← sum_boole]
  linarith

/-! ## The constant η = 2⁻¹⁵ -/

lemma gam_anti (d : ℕ) : gam (d + 1) ≤ gam d := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp [gam]
  · have : 0 ≤ gam d := prod_nonneg fun e _ => by
      have := pow_le_one₀ (n := e) (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num)
      linarith
    rw [gam_succ h]
    exact mul_le_of_le_one_right this (by have : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ (d + 1) := by positivity
                                          linarith)

lemma gam_thirty : (1 / 4096 : ℝ) ≤ gam 30 * (1 - 8 * (7 / 8 : ℝ) ^ 31) := by
  have h : (1 / 4096 : ℚ) ≤ (∏ e ∈ Icc 2 30, (1 - (7 / 8 : ℚ) ^ e)) * (1 - 8 * (7 / 8 : ℚ) ^ 31) := by
    decide +kernel
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this
  exact this

lemma gam_lower (d : ℕ) : (1 / 4096 : ℝ) ≤ gam d := by
  have g0 : 0 < gam 30 := by
    refine prod_pos fun e he => ?_
    have := pow_lt_one₀ (n := e) (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num)
      (by have := (mem_Icc.mp he).1; omega)
    linarith
  have tail : ∀ j, gam 30 * (1 - 8 * (7 / 8 : ℝ) ^ 31 + 8 * (7 / 8 : ℝ) ^ (31 + j)) ≤ gam (30 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, ← add_assoc, gam_succ (d := 30 + j) (by omega), show 30 + j + 1 = 31 + j by omega]
      set Q := (7 / 8 : ℝ) ^ (31 + j) with hQ
      have Q0 : 0 ≤ Q := by positivity
      have Q1 : Q ≤ (7 / 8 : ℝ) ^ 31 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have Q2 : Q ≤ 1 := Q1.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have e : (7 / 8 : ℝ) ^ (31 + j + 1) = 7 / 8 * Q := by rw [hQ, pow_succ]; ring
      rw [e]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ g0.le
      nlinarith [mul_nonneg Q0 (sub_nonneg.mpr Q1)]
  have t30 := gam_thirty
  rcases le_total d 30 with h | h
  · have anti : gam 30 ≤ gam d := antitone_nat_of_succ_le gam_anti h
    have : gam 30 * (1 - 8 * (7 / 8 : ℝ) ^ 31) ≤ gam 30 :=
      mul_le_of_le_one_right g0.le (by have : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ 31 := by positivity
                                       linarith)
    linarith
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have p : (0 : ℝ) ≤ gam 30 * (8 * (7 / 8 : ℝ) ^ (31 + j)) := by positivity
    have := tail j
    rw [mul_add] at this
    linarith

/-- η. -/
def eta : ℝ := 1 / 2 ^ 15

/-- Lemma 4.2. -/
theorem spread (E : Finset (Finset Ω → Bool)) {A V : Finset Ω} (hAV : A ⊂ V) (blk : R.Blk A)
    (x₀ : Finset Ω → Bool) (act : z x₀ A = 1) :
    eta * (cls R.rank E (R.rank A) x₀).card ≤
      (((cls R.rank E (R.rank A) x₀).filter fun y => z y V = 1 ∨
        ∃ X ∈ marks R.rank E y, X ⊂ V ∧ (A \ X).card ≤ 1).card : ℝ) := by
  have h := spread_fail E hAV blk x₀ act
  set C := cls R.rank E (R.rank A) x₀
  have total := card_filter_add_card_filter_not (s := C) fun y => z y V = 1 ∨
        ∃ X ∈ marks R.rank E y, X ⊂ V ∧ (A \ X).card ≤ 1
  have total : ((C.filter fun y => z y V = 1 ∨
        ∃ X ∈ marks R.rank E y, X ⊂ V ∧ (A \ X).card ≤ 1).card : ℝ) +
      (C.filter fun y => ¬ (z y V = 1 ∨
        ∃ X ∈ marks R.rank E y, X ⊂ V ∧ (A \ X).card ≤ 1)).card = C.card := by
    exact_mod_cast total
  have le : ((C.filter fun y => ¬ (z y V = 1 ∨
        ∃ X ∈ marks R.rank E y, X ⊂ V ∧ (A \ X).card ≤ 1)).card : ℝ) ≤
      (C.filter fun y => z y V = 0 ∧ quiet R E A V (R.rank V) y).card := by
    refine Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun y _ hy => ?_))
    push Not at hy
    exact ⟨(bit_cases _).resolve_right hy.1, fun v _ hv hA _ _ m =>
      absurd (hy.2 v (mem_marks.mpr m) hv) (by omega)⟩
  have g := mul_le_mul_of_nonneg_right (gam_lower (V \ A).card) (Nat.cast_nonneg (α := ℝ) C.card)
  have e : eta = 1 / 8 * (1 / 4096) := by norm_num [eta]
  rw [e]
  linarith

end DescentParity
end
