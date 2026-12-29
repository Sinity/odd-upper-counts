import Mathlib

/-! # Active sets

z and w of equation (e:wz), on all subsets of Ω, and Lemma 4.1 (label l:split). -/

set_option linter.unusedSectionVars false

noncomputable section
namespace DescentParity
open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- z(v) = ∑_{u ⊊ v} w(u), with w(∅) = 1 and w(u) = s_u z(u) otherwise. -/
def z (x : Finset Ω → Bool) (v : Finset Ω) : ZMod 2 :=
  ∑ u ∈ v.ssubsets.attach, if u.val = ∅ then 1 else if x u.val then z x u.val else 0
termination_by v.card
decreasing_by exact card_lt_card (mem_ssubsets.mp u.property)

def w (x : Finset Ω → Bool) (u : Finset Ω) : ZMod 2 :=
  if u = ∅ then 1 else if x u then z x u else 0

lemma z_eq (x : Finset Ω → Bool) (v : Finset Ω) : z x v = ∑ u ∈ v.ssubsets, w x u := by
  rw [z, ← sum_attach v.ssubsets]
  rfl

lemma z_empty (x : Finset Ω → Bool) : z x ∅ = 0 := by
  rw [z_eq]
  exact sum_eq_zero fun u hu => absurd (mem_ssubsets.mp hu) (not_ssubset_empty u)

lemma z_single (x : Finset Ω → Bool) (i : Ω) : z x {i} = 1 := by
  rw [z_eq, show ({i} : Finset Ω).ssubsets = {∅} by
    ext u; simp [ssubset_singleton_iff]]
  simp [w]

lemma bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

lemma z_ne {x : Finset Ω → Bool} {v : Finset Ω} (h : z x v = 1) : v ≠ ∅ := by
  rintro rfl
  rw [z_empty] at h
  exact zero_ne_one h

/-- z(v) depends only on the bits of the proper subsets of v. -/
lemma z_congr {x y : Finset Ω → Bool} (v : Finset Ω) (h : ∀ u, u ⊂ v → y u = x u) :
    z y v = z x v := by
  induction v using Finset.strongInduction with
  | H v ih =>
    rw [z_eq, z_eq]
    refine sum_congr rfl fun u hu => ?_
    have hu := mem_ssubsets.mp hu
    rw [w, w, h u hu, ih u hu fun t ht => h t (ht.trans hu)]

lemma w_congr {x y : Finset Ω → Bool} (v : Finset Ω) (h : ∀ u, u ⊆ v → y u = x u) :
    w y v = w x v := by
  rw [w, w, h v subset_rfl, z_congr v fun u hu => h u hu.subset]

/-- Lemma 4.1. If V is not active, some A and its complement in V are both active. -/
theorem split_point (x : Finset Ω → Bool) {V : Finset Ω} (hV : V ≠ ∅) (h : z x V = 0) :
    ∃ A, A ⊂ V ∧ z x A = 1 ∧ z x (V \ A) = 1 := by
  by_contra none
  push Not at none
  let a : Finset Ω → ZMod 2 := fun u => if u = V then 0 else w x u
  -- all pairs of disjoint subsets
  let D := (V.powerset ×ˢ V.powerset).filter fun p => Disjoint p.1 p.2
  have empty : a ∅ = 1 := by simp [a, w, hV.symm]
  have symmetric : ∑ p ∈ D, a p.1 * a p.2 = 1 := by
    have h0 : ((∅, ∅) : Finset Ω × Finset Ω) ∈ D := by simp [D]
    rw [← add_sum_erase D _ h0, empty, mul_one]
    refine add_eq_left.mpr (sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_)
    · intro p _
      change a p.1 * a p.2 + a p.2 * a p.1 = 0
      rw [mul_comm (a p.2), CharTwo.add_self_eq_zero]
    · rintro ⟨A, B⟩ hp _ e
      obtain ⟨hne, hD⟩ := mem_erase.mp hp
      have hAB : B = A := congrArg Prod.fst e
      subst hAB
      have : B = ∅ := disjoint_self.mp (mem_filter.mp hD).2
      exact hne (by rw [this])
    · rintro ⟨A, B⟩ hp
      obtain ⟨hne, hD⟩ := mem_erase.mp hp
      obtain ⟨hm, hd⟩ := mem_filter.mp hD
      obtain ⟨h1, h2⟩ := mem_product.mp hm
      refine mem_erase.mpr ⟨fun e => hne ?_, mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hd.symm⟩⟩
      have e1 : B = ∅ := congrArg Prod.fst e
      have e2 : A = ∅ := congrArg Prod.snd e
      rw [e1, e2]
    · rintro ⟨A, B⟩ _
      rfl
  have grouped : ∑ p ∈ D, a p.1 * a p.2 =
      ∑ A ∈ V.powerset, a A * ∑ B ∈ (V \ A).powerset, a B := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext B
    simp only [mem_filter, mem_powerset, subset_sdiff]
    exact and_congr_right fun _ => disjoint_comm
  have inner : ∀ A, A ⊆ V → A ≠ ∅ → ∑ B ∈ (V \ A).powerset, a B =
      w x (V \ A) + z x (V \ A) := by
    intro A hA hne
    have ne : ∀ B, B ⊆ V \ A → B ≠ V := by
      rintro B hB rfl
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hne
      exact (mem_sdiff.mp (hB (hA hi))).2 hi
    rw [z_eq, ← add_sum_erase _ _ (mem_powerset_self (V \ A))]
    congr 1
    · simp [a, ne _ subset_rfl]
    · refine sum_congr rfl fun B hB => ?_
      simp [a, ne B (mem_ssubsets.mp hB).subset]
  have zero : ∑ A ∈ V.powerset, a A * ∑ B ∈ (V \ A).powerset, a B = 0 := by
    refine sum_eq_zero fun A hA => ?_
    have hA := mem_powerset.mp hA
    by_cases hAV : A = V
    · simp [a, hAV]
    by_cases hA0 : A = ∅
    · subst hA0
      rw [sdiff_empty, ← add_sum_erase _ _ (mem_powerset_self V)]
      have e : ∑ B ∈ V.powerset.erase V, a B = z x V := by
        rw [z_eq]
        refine sum_congr rfl fun B hB => ?_
        simp [a, (mem_ssubsets.mp hB).ne]
      rw [e, h]
      simp [a]
    rw [inner A hA hA0]
    have hlt : A ⊂ V := hA.ssubset_of_ne hAV
    rcases bit_cases (z x A) with h1 | h1
    · simp [a, hAV, w, hA0, h1]
    · have h2 := (bit_cases (z x (V \ A))).resolve_right (none A hlt h1)
      have h3 : V \ A ≠ ∅ := fun e => hAV (hA.antisymm (sdiff_eq_empty_iff_subset.mp e))
      simp [w, h2, h3]
  rw [grouped, zero] at symmetric
  exact zero_ne_one symmetric

end DescentParity
end
