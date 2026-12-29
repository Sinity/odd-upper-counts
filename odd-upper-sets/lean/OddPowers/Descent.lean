import OddPowers.Cube
import OddPowers.Power

/-!
# Going down through the grades

Section 7.2 of the paper. This generalizes the section `Parity.Layers` of `Cube.lean` from the
strict order on the subsets of a set to any matrix whose nonzero entries raise a grade, and from
the guard moves available for `D^2 = 0` to any family of moves inside an upper set `G`.
-/

set_option linter.unusedSectionVars false

namespace OddPowers.Descent

open Finset Module
open Parity.Labels (Label readout rhs)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An upper set `G`, a set `bad ⊇ G` and moves inside `G` that tell apart fewer than `k` sites of
one grade outside `bad`. -/
structure Guard (D : Matrix ι ι F2) (g : ι → ℕ) (G bad : Finset ι) (M k : ℕ) : Prop where
  raise : ∀ i j, D i j ≠ 0 → g i < g j
  up : ∀ i ∈ G, ∀ j, D i j ≠ 0 → j ∈ G
  sub : G ⊆ bad
  le : ∀ i, g i ≤ M
  move : ∀ (r : ℕ) (R : Finset ι), (∀ i ∈ R, g i = r ∧ i ∉ bad) → R.Nonempty → R.card < k →
    ∃ u : ι → F2, (∀ j, u j ≠ 0 → j ∈ G ∧ g j ≤ r + 1) ∧ (∀ i ∈ G, D.mulVec u i = 0) ∧
      ∑ i ∈ R, D.mulVec u i ≠ 0

variable (D : Matrix ι ι F2) (g : ι → ℕ)

def B (w : ι → Label) (r : ℕ) : Finset ι := univ.filter fun i => g i = r ∧ w i = 1

@[simp] lemma mem_B {w : ι → Label} {r : ℕ} {i : ι} : i ∈ B g w r ↔ g i = r ∧ w i = 1 := by
  simp [B]

def column (R : Finset ι) (j : ι) (i : R) : F2 := D i j

noncomputable def boundaryRank (R V : Finset ι) : ℕ :=
  finrank F2 (Submodule.span F2 (column D R '' (V : Set ι)))

/-- The number `b_j` of the paper. -/
noncomputable def deficit (w : ι → Label) (r : ℕ) : ℕ :=
  (B g w r).card - boundaryRank D (B g w r) (B g w (r+1))

variable (G bad : Finset ι) (w : ι → Label)

def failed (x : ι → F2) (r : ℕ) : Finset ι :=
  (B g w r).filter fun i => i ∉ G ∧ D.mulVec x i ≠ 0

def slice (S : Finset ι) (r : ℕ) := S.filter fun i => g i = r

def freeAt (x : ι → F2) (r : ℕ) (j : ι) : Prop :=
  j ∈ B g w (r+1) ∧ j ∉ G ∧ D.mulVec x j = 0

def freeChange (x : ι → F2) (r : ℕ) (u : ι → F2) : Prop :=
  (∀ i, i ∈ G ∨ r < g i → D.mulVec u i = 0) ∧
  ∀ i, i ∉ G → ¬ freeAt D g G w x r i → u i = 0

def changes (x : ι → F2) (r : ℕ) : Submodule F2 (B g w r → F2) where
  carrier := {v | ∃ u, freeChange D g G w x r u ∧
    ∀ i : B g w r, i.val ∉ bad → v i = D.mulVec u i}
  zero_mem' := by
    refine ⟨0, ⟨fun _ _ => ?_, fun _ _ _ => rfl⟩, fun _ _ => ?_⟩ <;> simp
  add_mem' := by
    rintro v v' ⟨u, hu, hv⟩ ⟨u', hu', hv'⟩
    refine ⟨u + u', ⟨fun i hi => ?_, fun i hi hf => ?_⟩, fun i hi => ?_⟩
    · simp [Matrix.mulVec_add, hu.1 i hi, hu'.1 i hi]
    · simp [hu.2 i hi hf, hu'.2 i hi hf]
    · simp [Matrix.mulVec_add, hv i hi, hv' i hi]
  smul_mem' := by
    rintro a v ⟨u, hu, hv⟩
    refine ⟨a • u, ⟨fun i hi => ?_, fun i hi hf => ?_⟩, fun i hi => ?_⟩
    · simp [Matrix.mulVec_smul, hu.1 i hi]
    · simp [hu.2 i hi hf]
    · simp [Matrix.mulVec_smul, hv i hi]

variable {D g G bad w} {M k : ℕ}

lemma mulVec_single_one' (i j : ι) : D.mulVec (Pi.single j 1) i = D i j := by
  simp

lemma free_column (hG : Guard D g G bad M k) {x : ι → F2} {r : ℕ} {j : ι}
    (hj : freeAt D g G w x r j) : column D (B g w r) j ∈ changes D g G bad w x r := by
  refine ⟨Pi.single j 1, ⟨fun i hi => ?_, fun i _ hf => ?_⟩, fun i _ => (mulVec_single_one' i.val j).symm⟩
  · rw [mulVec_single_one']
    by_contra hs
    rcases hi with h | h
    · exact hj.2.1 (hG.up i h j hs)
    · have hc := hG.raise i j hs
      have he := ((mem_B g).mp hj.1).1
      omega
  · exact Pi.single_eq_of_ne (fun h : i = j => hf (by rw [h]; exact hj)) _

lemma codim (hG : Guard D g G bad M k) (x : ι → F2) (r : ℕ) :
    Fintype.card (B g w r) - finrank F2 (changes D g G bad w x r) ≤
      deficit D g w r + (slice g G (r+1)).card + (failed D g G w x (r+1)).card := by
  classical
  let U := slice g G (r+1) ∪ failed D g G w x (r+1)
  let N := changes D g G bad w x r
  let V := (U.image (column D (B g w r)))
  let L := Submodule.span F2 (V : Set (B g w r → F2))
  have hL : finrank F2 L ≤ (slice g G (r+1)).card + (failed D g G w x (r+1)).card := by
    exact (finrank_span_finset_le_card V).trans
      (card_image_le.trans (card_union_le _ _))
  have hle : Submodule.span F2 (column D (B g w r) '' (B g w (r+1) : Set ι)) ≤ N ⊔ L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j ∈ B g w (r+1) := hj
    by_cases hf : freeAt D g G w x r j
    · exact (show N ≤ N ⊔ L from le_sup_left) (free_column hG hf)
    apply (show L ≤ N ⊔ L from le_sup_right)
    apply Submodule.subset_span
    apply mem_image.mpr
    refine ⟨j, mem_union.mpr ?_, rfl⟩
    by_cases hg : j ∈ G
    · exact Or.inl (mem_filter.mpr ⟨hg, ((mem_B g).mp hj').1⟩)
    · exact Or.inr (mem_filter.mpr ⟨hj', hg, fun h => hf ⟨hj', hg, h⟩⟩)
  have h : boundaryRank D (B g w r) (B g w (r+1)) ≤
      finrank F2 N + finrank F2 L :=
    (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank N L)
  rw [Fintype.card_coe]
  unfold deficit
  change (B g w r).card - finrank F2 N ≤ _
  omega

lemma changes_distance (hG : Guard D g G bad M k) (x : ι → F2)
    (r : ℕ) (s : Finset (B g w r)) (hne : s.Nonempty)
    (hz : ∀ v ∈ changes D g G bad w x r, ∑ i ∈ s, v i = 0) : k ≤ s.card := by
  have hgood (i : B g w r) (hi : i ∈ s) : i.val ∉ bad := by
    intro hbad
    let v : B g w r → F2 := fun u => if u = i then 1 else 0
    have hv : v ∈ changes D g G bad w x r := by
      refine ⟨0, ⟨fun _ _ => ?_, fun _ _ _ => rfl⟩, ?_⟩
      · simp
      · intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [v, hn]
    simpa [v, hi] using hz v hv
  by_contra hlt
  let e : B g w r ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := hG.move r (s.map e) (by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact ⟨((mem_B g).mp j.property).1, hgood j hj⟩) hne.map (by rw [card_map]; omega)
  apply hu3
  rw [sum_map]
  refine hz (fun i => D.mulVec u i.val) ⟨u, ⟨fun i hi => ?_, fun i hi _ => ?_⟩, fun _ _ => rfl⟩
  · rcases hi with h | h
    · exact hu2 i h
    · refine sum_eq_zero fun j _ => ?_
      by_contra hne'
      have h1 := hG.raise i j (left_ne_zero_of_mul hne')
      have h2 := (hu1 j (right_ne_zero_of_mul hne')).2
      omega
  · by_contra hne'
    exact hi (hu1 i hne').1

lemma choose_change (hG : Guard D g G bad M k) (x : ι → F2) (r : ℕ) (hk : 0 < k) :
    ∃ u, freeChange D g G w x r u ∧
      5*k*(failed D g G w (x+u) r).card ≤
        4*k*(deficit D g w r + (slice g G (r+1)).card + (failed D g G w x (r+1)).card) +
        (B g w r).card + 5*k*(slice g bad r).card := by
  let a : B g w r → F2 := fun i => D.mulVec x i
  obtain ⟨v, hv, hbound⟩ := Parity.covering (changes D g G bad w x r) a k hk
    (changes_distance hG x r)
  obtain ⟨u, hu, hv⟩ := hv
  refine ⟨u, hu, ?_⟩
  let E := univ.filter fun i : B g w r => (a+v) i ≠ 0
  have hsub : failed D g G w (x+u) r ⊆ E.image Subtype.val ∪ slice g bad r := by
    intro i hi
    obtain ⟨hw, _, hne⟩ := mem_filter.mp hi
    apply mem_union.mpr
    by_cases he : i ∈ bad
    · exact Or.inr (mem_filter.mpr ⟨he, ((mem_B g).mp hw).1⟩)
    left
    refine mem_image.mpr ⟨⟨i, hw⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [Pi.add_apply, hv ⟨i, hw⟩ he]
    rw [Matrix.mulVec_add, Pi.add_apply] at hne
    exact hne
  have he : (failed D g G w (x+u) r).card ≤ E.card + (slice g bad r).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  refine (Nat.mul_le_mul_left (5*k) he).trans ?_
  rw [Nat.mul_add]
  refine Nat.add_le_add_right (hbound.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (codim hG x r)) ?_)) _
  exact le_of_eq (Fintype.card_coe _)

variable (D g G w) in
def progress (r : ℕ) (x : ι → F2) : Prop :=
  (∀ i ∈ G, D.mulVec x i = 0) ∧
  ∀ i, i ∉ G → r ≤ g i →
    (x i = 0 ∨ D.mulVec x i = 0) ∧
      (w i ≠ 1 → readout (x i) (D.mulVec x i) (w i) = rhs (w i))

lemma progress_change {r : ℕ} {x u : ι → F2}
    (hp : progress D g G w (r+1) x) (hu : freeChange D g G w x r u) :
    progress D g G w (r+1) (x+u) := by
  constructor
  · intro i hi
    simp [Matrix.mulVec_add, hp.1 i hi, hu.1 i (Or.inl hi)]
  intro i hi hr
  rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hu.1 i (Or.inr hr), add_zero]
  by_cases hf : freeAt D g G w x r i
  · exact ⟨Or.inr hf.2.2, fun h => (h ((mem_B g).mp hf.1).2).elim⟩
  · rw [hu.2 i hi hf, add_zero]
    exact hp.2 i hi hr

variable (D g G w) in
def setLayer (r : ℕ) (x : ι → F2) (i : ι) : F2 :=
  if i ∈ G ∨ g i ≠ r then x i else if w i = 2 then 1 - D.mulVec x i else 0

lemma mulVec_setLayer (hG : Guard D g G bad M k) (r : ℕ) (x : ι → F2)
    (i : ι) (hi : i ∈ G ∨ r ≤ g i) :
    D.mulVec (setLayer D g G w r x) i = D.mulVec x i := by
  refine sum_congr rfl fun j _ => ?_
  by_cases hs : D i j = 0
  · simp only [hs, zero_mul]
  congr 1
  apply ite_eq_left
  exact hi.imp (fun h => hG.up i h j hs) (fun h => (h.trans_lt (hG.raise i j hs)).ne')

lemma progress_setLayer (hG : Guard D g G bad M k) {r : ℕ} {x : ι → F2}
    (hp : progress D g G w (r+1) x) : progress D g G w r (setLayer D g G w r x) := by
  constructor
  · intro i hi
    exact (mulVec_setLayer hG r x i (Or.inl hi)).trans (hp.1 i hi)
  intro i hi hr
  rw [mulVec_setLayer hG r x i (Or.inr hr)]
  rcases hr.eq_or_lt with he | h
  · rw [setLayer, ite_eq_right (not_or.mpr ⟨hi, not_not.mpr he.symm⟩)]
    have loc : ∀ (l : Label) (b : F2),
        ((if l = 2 then 1-b else 0) = 0 ∨ b = 0) ∧
        (l ≠ 1 → readout (if l = 2 then 1-b else 0) b l = rhs l) := by decide
    exact loc _ _
  · rw [setLayer, ite_eq_left (Or.inr h.ne')]
    exact hp.2 i hi h

lemma failed_agree {s : ℕ} {x x' : ι → F2}
    (h : ∀ i, g i = s → D.mulVec x i = D.mulVec x' i) :
    failed D g G w x s = failed D g G w x' s := by
  apply filter_congr
  intro i hi
  rw [h i ((mem_B g).mp hi).1]

variable (D g G bad w) in
noncomputable def cost (k r : ℕ) : ℕ :=
  4*k*(deficit D g w r + (slice g G (r+1)).card) +
  (B g w r).card + 5*k*(slice g bad r).card

lemma advance (hG : Guard D g G bad M k) {r : ℕ} {x : ι → F2}
    (hp : progress D g G w (r+1) x) (hk : 0 < k) :
    ∃ z, progress D g G w r z ∧
    (∀ s, r < s → failed D g G w z s = failed D g G w x s) ∧
    5*k*(failed D g G w z r).card ≤
      cost D g G bad w k r + 4*k*(failed D g G w x (r+1)).card := by
  obtain ⟨u,hu,hbound⟩ := choose_change (w := w) hG x r hk
  refine ⟨setLayer D g G w r (x+u), progress_setLayer hG (progress_change hp hu), ?_, ?_⟩
  · intro s hs
    apply failed_agree
    intro i hi
    have hr : r < g i := by omega
    rw [mulVec_setLayer hG r (x+u) i (Or.inr hr.le), Matrix.mulVec_add, Pi.add_apply,
      hu.1 i (Or.inr hr), add_zero]
  · have he : failed D g G w (setLayer D g G w r (x+u)) r = failed D g G w (x+u) r :=
      failed_agree fun i hi => mulVec_setLayer hG r (x+u) i (Or.inr hi.ge)
    rw [he]
    unfold cost
    rw [Nat.mul_add _ (deficit D g w r + _) _] at hbound
    omega

variable (D G w) in
def errorSet (x : ι → F2) : Finset ι :=
  univ.filter fun i => i ∉ G ∧ w i = 1 ∧ D.mulVec x i ≠ 0

lemma slice_error (x : ι → F2) (r : ℕ) :
    failed D g G w x r = slice g (errorSet D G w x) r := by
  ext i
  simp only [failed, mem_filter, mem_B, slice, errorSet, mem_univ]
  tauto

lemma slice_card_le (S : Finset ι) (T : Finset ℕ) :
    ∑ r ∈ T, (slice g S r).card ≤ S.card := by
  unfold slice
  rw [sum_card_fiberwise_eq_card_filter S T g]
  exact card_filter_le _ _

lemma sum_failed (hG : Guard D g G bad M k) (x : ι → F2) :
    ∑ r ∈ range (M+1), (failed D g G w x r).card = (errorSet D G w x).card := by
  simp only [slice_error, slice]
  rw [sum_card_fiberwise_eq_card_filter _ _ g]
  apply congrArg Finset.card
  exact filter_true_of_mem fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hG.le i))

lemma cost_sum :
    ∑ r ∈ range (M+1), cost D g G bad w k r ≤
    4*k*((∑ r ∈ range (M+1), deficit D g w r) + G.card) + Fintype.card ι +
      5*k*bad.card := by
  have hB : ∑ r ∈ range (M+1), (B g w r).card ≤ Fintype.card ι := by
    have h := slice_card_le (g := g) (univ : Finset ι) (range (M+1))
    rw [card_univ] at h
    apply le_trans _ h
    apply sum_le_sum
    intro r _
    apply card_le_card
    exact fun _ hi => mem_filter.mpr ⟨mem_univ _, ((mem_B g).mp hi).1⟩
  have hG : ∑ r ∈ range (M+1), (slice g G (r+1)).card ≤ G.card := by
    have h := slice_card_le (g := g) G (range (M+2))
    rw [sum_range_succ' (fun r => (slice g G r).card) (M+1)] at h
    omega
  unfold cost
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hG _)) hB)
    (Nat.mul_le_mul_left _ (slice_card_le _ _))

lemma descend (hG : Guard D g G bad M k) (hk : 0 < k) (r : ℕ) (hr : r ≤ M+1) :
    ∃ x, progress D g G w r x ∧
      k * (∑ s ∈ Ico r (M+1), (failed D g G w x s).card) + 4*k*(failed D g G w x r).card ≤
        ∑ s ∈ Ico r (M+1), cost D g G bad w k s := by
  induction hr using Nat.decreasingInduction with
  | self =>
    refine ⟨0, ⟨fun i _ => by simp, fun i _ hi => ?_⟩, ?_⟩
    · have h := hG.le i
      omega
    · simp [failed]
  | of_succ r hr ih =>
    obtain ⟨x,hp,hbound⟩ := ih
    obtain ⟨z,hz,hagree,hstep⟩ := advance hG hp hk
    refine ⟨z,hz,?_⟩
    rw [sum_eq_sum_Ico_succ_bot hr, sum_eq_sum_Ico_succ_bot hr (cost D g G bad w k)]
    have he : ∑ s ∈ Ico (r+1) (M+1), (failed D g G w z s).card =
        ∑ s ∈ Ico (r+1) (M+1), (failed D g G w x s).card := by
      apply sum_congr rfl
      intro s hs
      rw [hagree s (mem_Ico.mp hs).1]
    rw [he, Nat.mul_add]
    nlinarith only [hstep, hbound]

lemma missed {x : ι → F2} (hp : progress D g G w 0 x) :
    Parity.Labels.misses D.mulVecLin x w ≤ G.card + (errorSet D G w x).card := by
  refine (card_le_card ?_).trans (card_union_le G (errorSet D G w x))
  intro i hi
  by_cases h : i ∈ G
  · exact mem_union.mpr (Or.inl h)
  have he := (mem_filter.mp hi).2
  rw [Matrix.mulVecLin_apply] at he
  have hb : w i = 1 := by
    by_contra hne
    exact he ((hp.2 i h (Nat.zero_le _)).2 hne)
  refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h, hb, ?_⟩))
  intro hy
  exact he (by simp [hb, readout, rhs, hy])

/-- The word constructed for the labels `w`, with formula (errors) for the violated labels. -/
theorem exists_word (hG : Guard D g G bad M k) (hk : 0 < k) (w : ι → Label) :
    ∃ x : ι → F2, (∀ i, x i = 0 ∨ D.mulVec x i = 0) ∧
      k * Parity.Labels.misses D.mulVecLin x w ≤
        4*k*(∑ r ∈ range (M+1), deficit D g w r) + Fintype.card ι + 10*k*bad.card := by
  obtain ⟨x,hp,hbound⟩ := descend (w := w) hG hk 0 (Nat.zero_le _)
  refine ⟨x, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ G
    · exact Or.inr (hp.1 i h)
    exact (hp.2 i h (Nat.zero_le _)).1
  · have ha := cost_sum (D := D) (g := g) (G := G) (bad := bad) (w := w) (M := M) (k := k)
    have hb := sum_failed (w := w) hG x
    rw [Finset.range_eq_Ico] at ha hb ⊢
    rw [hb] at hbound
    have hG' : G.card ≤ bad.card := card_le_card hG.sub
    have hm := Nat.mul_le_mul_left k (missed hp)
    have hg := Nat.mul_le_mul_left k hG'
    have hn := Nat.zero_le (4*k*(failed D g G w x 0).card)
    nlinarith only [hm, hg, hbound, ha, hn]

end OddPowers.Descent
