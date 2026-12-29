import Stanley
import DescentParity.OneSide

/-! # From f(n) to U_k

`StanleyBits.lts_exact_cut` averages over the bits of the sets of size r. The terms that
remain belong to masks in the event 𝓔 of (e:middle). -/

set_option linter.unusedSectionVars false

noncomputable section
namespace DescentParity
open Finset
open scoped Classical

/-- The recursion of `Stanley.lean` on a poset of nonempty sets is the recursion (e:wz). -/
theorem pre_eq_z {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Type} [PartialOrder P] [Fintype P]
    (φ : P → Finset Ω) (inj : Function.Injective φ) (lt : ∀ u v, u < v ↔ φ u ⊂ φ v)
    (ne : ∀ p, φ p ≠ ∅) (onto : ∀ v u, u ⊂ φ v → u ≠ ∅ → ∃ p, φ p = u)
    (t : Finset P) (x : Finset Ω → Bool) (v : P)
    (hx : ∀ p, p < v → (x (φ p) = true ↔ p ∈ t)) :
    OddCut.pre (OddCut.w t) v = z x (φ v) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    have e : (φ v).ssubsets.erase ∅ = (univ.filter fun u => u < v).image φ := by
      ext u
      simp only [mem_erase, mem_ssubsets, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h0, hu⟩
        obtain ⟨p, rfl⟩ := onto v u hu h0
        exact ⟨p, (lt p v).mpr hu, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨ne p, (lt p v).mp hp⟩
    have h0 : ∅ ∈ (φ v).ssubsets := mem_ssubsets.mpr (empty_ssubset.mpr (ne_empty_iff_nonempty.mp (ne v)))
    rw [z_eq, ← add_sum_erase _ _ h0, e, sum_image fun a _ b _ h => inj h, OddCut.pre, ← sum_filter]
    congr 1
    refine sum_congr (by ext; simp) fun p hp => ?_
    have hp := (mem_filter.mp hp).2
    rw [OddCut.step, ih p hp fun q hq => hx q (hq.trans hp), w, ite_eq_right (ne p)]
    by_cases h : p ∈ t
    · rw [ite_eq_left h, ite_eq_left ((hx p hp).mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hx p hp).mp h')]

/-! ## The terms that remain after averaging over one rank -/

section
open OddCut
variable {P : Type} [PartialOrder P] [Fintype P] (ρ : P → ℕ) (r : ℕ)

/-- No free bit of rank r has an effect. -/
def Dead (t : Finset P) : Prop := ∀ v : Mid ρ r, coeff ρ r t v = 0

lemma dead_split (u : Outside ρ r × (Mid ρ r → OddCut.Bit)) :
    Dead ρ r ((splitMask ρ r).symm u) ↔ Dead ρ r u.1.val := by
  have hl : lo ρ r ((splitMask ρ r).symm u) = lo ρ r u.1.val := by
    ext v
    simp only [lo, mem_filter]
    refine and_congr_left fun hv => ?_
    change v ∈ pick ρ r u.1.val u.2 ↔ _
    simp [pick, hv.ne]
  have hh : hi ρ r ((splitMask ρ r).symm u) = hi ρ r u.1.val := by
    ext v
    simp only [hi, mem_filter]
    refine and_congr_left fun hv => ?_
    change v ∈ pick ρ r u.1.val u.2 ↔ _
    simp [pick, hv.ne']
  simp only [Dead, coeff, hl, hh]

lemma dead_count : ((univ.filter (Dead ρ r)).card : ℤ) =
    (2 : ℤ) ^ Fintype.card (Mid ρ r) * ∑ a : Outside ρ r, if Dead ρ r a.val then 1 else 0 := by
  have s : ((univ.filter (Dead ρ r)).card : ℤ) = ∑ t : Finset P, if Dead ρ r t then 1 else 0 := by
    rw [sum_boole]
  rw [s, ← Equiv.sum_comp (splitMask ρ r).symm, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [dead_split]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  rfl

/-- |B_k| ≤ U_k, before the division. -/
theorem rank_le : |StanleyBits.rankSum ρ r| ≤ ((univ.filter (Dead ρ r)).card : ℤ) := by
  have p : (0 : ℤ) ≤ 2 ^ Fintype.card (Mid ρ r) := pow_nonneg (by norm_num) _
  rw [dead_count, StanleyBits.rankSum, abs_mul, abs_of_nonneg p]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)) p
  by_cases h : Dead ρ r a.val
  · rw [ite_eq_left h, ite_eq_left (show ∀ v : Mid ρ r, coeff ρ r a.val v = 0 from h), sign]
    split <;> simp
  · rw [ite_eq_right h, ite_eq_right (show ¬ ∀ v : Mid ρ r, coeff ρ r a.val v = 0 from h), abs_zero]

end

section
variable {k : ℕ}

/-- The selected proper nonempty sets. -/
def chosen (x : Finset (Fin k) → Bool) : Finset (OddCut.Interior k) := univ.filter fun p => x p.val = true

lemma below_eq (r : ℕ) (x : Finset (Fin k) → Bool) (v : OddCut.Interior k) (hv : v.val.card = r) :
    OddCut.pre (OddCut.w (OddCut.lo OddCut.rank r (chosen x))) v = z x v.val := by
  refine pre_eq_z (fun p : OddCut.Interior k => p.val) Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun p => p.property.1) (fun v u hu h0 => ⟨⟨u, h0, fun e => ?_⟩, rfl⟩) _ x v fun p hp => ?_
  · subst e
    exact hu.2 (subset_univ _)
  · have : p.val.card < r := hv ▸ card_lt_card hp
    simp [OddCut.lo, chosen, OddCut.rank, this]

lemma above_eq (r : ℕ) (x : Finset (Fin k) → Bool) (v : OddCut.Interior k) (hv : v.val.card = r) :
    OddCut.post (OddCut.rev (OddCut.hi OddCut.rank r (chosen x))) v = z (flipped x) v.valᶜ := by
  refine pre_eq_z (P := (OddCut.Interior k)ᵒᵈ) (fun p => (OrderDual.ofDual p).valᶜ) ?_ ?_ ?_ ?_
    (OddCut.hi OddCut.rank r (chosen x)) (flipped x) (OrderDual.toDual v) ?_
  · intro a b h
    exact OrderDual.ofDual.injective (Subtype.ext (compl_injective h))
  · intro a b
    change (OrderDual.ofDual b).val < (OrderDual.ofDual a).val ↔
      (OrderDual.ofDual a).valᶜ < (OrderDual.ofDual b).valᶜ
    exact compl_lt_compl_iff_lt.symm
  · intro p h
    exact (OrderDual.ofDual p).property.2 (compl_eq_empty_iff _ |>.mp h)
  · intro v u hu h0
    refine ⟨OrderDual.toDual ⟨uᶜ, fun e => ?_, fun e => h0 ?_⟩, compl_compl u⟩
    · rw [compl_eq_empty_iff] at e
      subst e
      exact hu.2 (subset_univ _)
    · rwa [compl_eq_univ_iff] at e
  · intro p hp
    have hp : v.val ⊂ (OrderDual.ofDual p).val := hp
    have : r < (OrderDual.ofDual p).val.card := hv ▸ card_lt_card hp
    change flipped x (OrderDual.ofDual p).valᶜ = true ↔
      OrderDual.ofDual p ∈ OddCut.hi OddCut.rank r (chosen x)
    simp [OddCut.hi, chosen, OddCut.rank, this, flipped]

lemma dead_iff (r : ℕ) (h0 : 0 < r) (hr : r < k) (x : Finset (Fin k) → Bool) :
    Dead (@OddCut.rank k) r (chosen x) ↔ Middle r x := by
  have one : ∀ v : OddCut.Mid (@OddCut.rank k) r, OddCut.coeff OddCut.rank r (chosen x) v =
      z x v.val.val * z (flipped x) v.val.valᶜ := fun v => by
    rw [OddCut.coeff, below_eq r x v.val v.property, above_eq r x v.val v.property]
  constructor
  · intro h V hV
    have hne : V ≠ ∅ ∧ V ≠ univ := by
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e, card_empty] at hV; omega
      · rw [e, card_univ, Fintype.card_fin] at hV; omega
    have := h ⟨⟨V, hne⟩, hV⟩
    rw [one] at this
    exact mul_eq_zero.mp this
  · intro h v
    rw [one]
    exact mul_eq_zero.mpr (h v.val.val v.property)

/-- Bits of ∅ and of the whole set have no effect, so the proportions agree. -/
lemma proportion (Q : Finset (OddCut.Interior k) → Prop) :
    ((univ.filter Q).card : ℝ) * 2 ^ (M (Fin k)) =
      ((univ.filter fun x : Finset (Fin k) → Bool => Q (chosen x)).card : ℝ) *
        2 ^ Fintype.card (OddCut.Interior k) := by
  let p : Finset (Fin k) → Prop := fun v => v ≠ ∅ ∧ v ≠ univ
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  let g : Finset (OddCut.Interior k) ≃ ({v // p v} → Bool) :=
    { toFun := fun t v => decide (v ∈ t)
      invFun := fun a => univ.filter fun v => a v = true
      left_inv := fun t => by ext v; simp
      right_inv := fun a => by funext v; simp }
  have count : ∀ Q : Finset (OddCut.Interior k) → Prop,
      (univ.filter fun x : Finset (Fin k) → Bool => Q (chosen x)).card =
        (univ.filter Q).card * Fintype.card ({v // ¬ p v} → Bool) := by
    intro Q
    rw [← card_univ, ← card_product]
    refine card_bij (fun x _ => (chosen x, (e x).2)) ?_ ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, mem_univ _⟩
    · intro x _ y _ h
      have h0 : (e x).2 = (e y).2 := (Prod.ext_iff.mp h).2
      refine e.injective (Prod.ext ?_ h0)
      funext v
      have h1 : chosen x = chosen y := congrArg Prod.fst h
      have h2 : v ∈ chosen x ↔ v ∈ chosen y := by rw [h1]
      simp only [chosen, mem_filter, mem_univ, true_and] at h2
      exact Bool.eq_iff_iff.mpr h2
    · rintro ⟨t, b⟩ ht
      have ht := (mem_filter.mp (mem_product.mp ht).1).2
      have hc : chosen (e.symm (g t, b)) = t := by
        ext v
        have h1 : e.symm (g t, b) v.val = g t v :=
          congrFun (congrArg Prod.fst (e.apply_symm_apply (g t, b))) v
        simp only [chosen, mem_filter, mem_univ, true_and, h1]
        simp [g]
      refine ⟨e.symm (g t, b), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [hc]; exact ht
      · rw [hc, e.apply_symm_apply]
  have c1 := count Q
  have c2 := count fun _ => True
  simp only [filter_true, card_univ, Fintype.card_finset] at c2
  have c3 : (2 : ℕ) ^ (M (Fin k)) = 2 ^ Fintype.card (OddCut.Interior k) *
      Fintype.card ({v // ¬ p v} → Bool) := by
    rw [← c2, Fintype.card_fun, Fintype.card_bool]
  rw [c1]
  have c3 : (2 : ℝ) ^ (M (Fin k)) = 2 ^ Fintype.card (OddCut.Interior k) *
      Fintype.card ({v // ¬ p v} → Bool) := by exact_mod_cast c3
  rw [c3]
  push_cast
  ring

lemma cut_le (r : ℕ) : |(StanleyBits.cutValue k r : ℝ)| ≤
    ((univ.filter (Dead (@OddCut.rank k) r)).card : ℝ) := by
  exact_mod_cast rank_le (@OddCut.rank k) r

end

end DescentParity
end
