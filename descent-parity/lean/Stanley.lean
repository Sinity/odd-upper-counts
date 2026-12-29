import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open Finset

/-! Stanley's odd descent classes (MathOverflow 419698).
Permutations are written in one-line notation, with positions numbered from one.
The intermediate alphabet A can be any finite set of natural numbers. -/
namespace Stanley

def desc (w : List ℕ) : Finset ℕ :=
  (Ico 1 w.length).filter fun i => if h : i < w.length then w[i] < w[i-1] else False

lemma at_pos {w : List ℕ} {i : ℕ} (hi : 0 < i) (h : i < w.length) :
    i ∈ desc w ↔ w[i] < w[i-1] := by
  simp [desc, h, show 1 ≤ i from hi]

lemma sorted_iff {w : List ℕ} (hw : w.Nodup) :
    w.SortedLT ↔ desc w = ∅ := by
  rw [List.sortedLT_iff_getElem_lt_getElem_of_lt]
  constructor
  · intro hs
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hi).1
    exact (@hs (i-1) i (by omega) hr (by omega)).not_gt ((at_pos hl hr).mp hi)
  · intro he i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hne : w[j] ≠ w[j+1] := fun e => by
        have := hw.getElem_inj_iff.mp e
        omega
      have h : w[j] < w[j+1] := by
        apply lt_of_le_of_ne _ hne
        apply le_of_not_gt
        intro e
        have hm := (at_pos (Nat.succ_pos j) hj).mpr e
        simp [he] at hm
      by_cases e : i = j
      · subst i; exact h
      exact lt_trans (ih (by omega)) h

def cls (A S : Finset ℕ) : Finset (List ℕ) :=
  A.sort.permutations.toFinset.filter fun w => desc w = S

lemma mem_cls {A S : Finset ℕ} {w : List ℕ} :
    w ∈ cls A S ↔ w.Nodup ∧ w.toFinset = A ∧ desc w = S := by
  simp only [cls, mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp.nodup_iff.mpr (A.sort_nodup (· ≤ ·)), (List.toFinset_eq_of_perm _ _ hp).trans (A.sort_toFinset (· ≤ ·)), hd⟩
  · rintro ⟨hw, ha, hd⟩
    refine ⟨(List.perm_ext_iff_of_nodup hw (A.sort_nodup (· ≤ ·))).mpr ?_, hd⟩
    intro a
    rw [mem_sort, ← ha, List.mem_toFinset]

lemma desc_bounds {w : List ℕ} {i : ℕ} (h : i ∈ desc w) : 1 ≤ i ∧ i < w.length :=
  mem_Ico.mp (mem_filter.mp h).1

lemma append_cut {u v : List ℕ} {S : Finset ℕ} (hs : ∀ j ∈ S, j < u.length) :
    (desc (u ++ v) = S ∨ desc (u ++ v) = insert u.length S) ↔
      desc u = S ∧ desc v = ∅ := by
  have left (i : ℕ) (hi : i < u.length) : i ∈ desc (u ++ v) ↔ i ∈ desc u := by
    by_cases h : 0 < i
    · rw [at_pos (w := u ++ v) h (by rw [List.length_append]; omega), at_pos h hi, List.getElem_append_left hi,
        List.getElem_append_left (by omega)]
    simp [desc, show i = 0 by omega]
  have right (j : ℕ) (hj : 0 < j) (h : j < v.length) :
      u.length + j ∈ desc (u ++ v) ↔ j ∈ desc v := by
    rw [at_pos (w := u ++ v) (i := u.length + j) (by omega) (by simp [h]), at_pos hj h,
      List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp [Nat.add_sub_assoc hj]
  constructor
  · intro e
    constructor
    · ext i
      by_cases hi : i < u.length
      · rw [← left i hi]
        rcases e with e|e <;> simp [e, hi.ne]
      exact iff_of_false (fun h => hi (desc_bounds h).2) (fun h => hi (hs i h))
    · apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hl,hr⟩ := desc_bounds hj
      have hm := (right j hl hr).mpr hj
      rcases e with e|e
      · rw [e] at hm
        have := hs _ hm
        omega
      rw [e, mem_insert] at hm
      rcases hm with he|he
      · omega
      have := hs _ he
      omega
  · rintro ⟨hu,hv⟩
    have away (i : ℕ) (hi : i ≠ u.length) : i ∈ desc (u ++ v) ↔ i ∈ S := by
      by_cases h : i < u.length
      · rw [left i h, hu]
      refine iff_of_false ?_ (fun m => h (hs i m))
      intro m
      have := (desc_bounds m).2
      rw [List.length_append] at this
      have hm := (right (i-u.length) (by omega) (by omega)).mp
        (by rwa [Nat.add_sub_of_le (by omega)])
      simp [hv] at hm
    by_cases hm : u.length ∈ desc (u ++ v)
    · right
      ext i
      by_cases h : i = u.length
      · simp [h,hm]
      simp [h, away i h]
    left
    ext i
    by_cases h : i = u.length
    · subst i
      exact iff_of_false hm (fun m => lt_irrefl _ (hs _ m))
    exact away i h

lemma base (A : Finset ℕ) : (cls A ∅).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨A.sort, ?_⟩
  ext w
  rw [mem_cls, mem_singleton]
  constructor
  · rintro ⟨hn,ha,hd⟩
    rw [← ha, ((sorted_iff hn).mpr hd).sort_toFinset]
  · rintro rfl
    exact ⟨A.sort_nodup _, A.sort_toFinset _, (sorted_iff (A.sort_nodup _)).mp A.sortedLT_sort⟩

/-- Split at the final allowed boundary. The prefix has exactly the earlier
descents, and the unused letters have just one increasing arrangement. -/
lemma split (A S : Finset ℕ) (i : ℕ) (hi : i < A.card) (hs : ∀ j ∈ S, j < i) :
    (cls A S).card + (cls A (insert i S)).card =
      ∑ B ∈ powersetCard i A, (cls B S).card := by
  have hd : Disjoint (cls A S) (cls A (insert i S)) := by
    refine disjoint_left.mpr fun w h k => ?_
    have e := (mem_cls.mp h).2.2.symm.trans (mem_cls.mp k).2.2
    exact lt_irrefl _ (hs i (e.symm ▸ mem_insert_self i S))
  rw [← card_union_of_disjoint hd, ← card_sigma (σ := fun _ => List ℕ)]
  symm
  apply card_bij (fun p _ => p.2 ++ (A \ p.1).sort)
  · rintro ⟨B,u⟩ h
    obtain ⟨hb,hu⟩ := mem_sigma.mp h
    obtain ⟨hb,he⟩ := mem_powersetCard.mp hb
    obtain ⟨hn,ha,hc⟩ := mem_cls.mp hu
    have hl : u.length = i := by rw [← List.toFinset_card_of_nodup hn, ha, he]
    have hn' : (u ++ (A \ B).sort).Nodup := by
      refine List.nodup_append'.mpr ⟨hn, sort_nodup _ _, ?_⟩
      intro x hx hy
      exact (mem_sdiff.mp ((mem_sort _).mp hy)).2 (by
        change u.toFinset = B at ha
        rw [← ha]
        exact List.mem_toFinset.mpr hx)
    have ha' : (u ++ (A \ B).sort).toFinset = A := by
      rw [List.toFinset_append, ha, sort_toFinset, union_sdiff_of_subset hb]
    have e := (append_cut (u := u) (v := (A \ B).sort) (S := S) (by rwa [hl])).mpr
      ⟨hc, (sorted_iff (sort_nodup _ _)).mp (sortedLT_sort _)⟩
    rw [hl] at e
    exact mem_union.mpr (e.imp (fun d => mem_cls.mpr ⟨hn',ha',d⟩)
      (fun d => mem_cls.mpr ⟨hn',ha',d⟩))
  · have inv (p : Σ _ : Finset ℕ, List ℕ)
        (hp : p ∈ (powersetCard i A).sigma (fun B => cls B S)) :
        (fun w : List ℕ => Sigma.mk (β := fun _ : Finset ℕ => List ℕ)
          (w.take i).toFinset (w.take i)) (p.2 ++ (A \ p.1).sort) = p := by
      obtain ⟨B,u⟩ := p
      obtain ⟨hb,hu⟩ := mem_sigma.mp hp
      obtain ⟨hn,ha,_⟩ := mem_cls.mp hu
      have hl : u.length = i := by
        rw [← List.toFinset_card_of_nodup hn, ha, (mem_powersetCard.mp hb).2]
      simp [← hl, ha]
    intro p hp q hq e
    exact (inv p hp).symm.trans (by rw [e]; exact inv q hq)
  · intro w hw
    have h : w.Nodup ∧ w.toFinset = A ∧ (desc w = S ∨ desc w = insert i S) := by
      simp only [mem_union, mem_cls] at hw
      exact hw.elim (fun h => ⟨h.1,h.2.1,Or.inl h.2.2⟩) (fun h => ⟨h.1,h.2.1,Or.inr h.2.2⟩)
    obtain ⟨hn,ha,hc⟩ := h
    have hl : i < w.length := by rwa [← List.toFinset_card_of_nodup hn, ha]
    let u := w.take i
    let v := w.drop i
    have huv : u ++ v = w := List.take_append_drop _ _
    have hu : u.length = i := by simp [u, min_eq_left hl.le]
    rw [← huv] at hn ha hc
    obtain ⟨nu,nv,d⟩ := List.nodup_append'.mp hn
    rw [List.toFinset_append] at ha
    have e := (append_cut (u := u) (v := v) (S := S) (by rwa [hu])).mp (by rwa [hu])
    refine ⟨⟨u.toFinset,u⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
      mem_cls.mpr ⟨nu,rfl,e.1⟩⟩, ?_⟩
    · rw [← ha]; exact subset_union_left
    · rw [List.toFinset_card_of_nodup nu, hu]
    · have eq : A \ u.toFinset = v.toFinset := by
        rw [← ha]
        ext x
        simp only [mem_sdiff,mem_union,List.mem_toFinset]
        exact ⟨fun h => h.1.resolve_left h.2, fun m => ⟨Or.inr m, fun k => d k m⟩⟩
      change u ++ (A \ u.toFinset).sort = w
      rw [eq, ((sorted_iff nv).mpr e.2).sort_toFinset, huv]

abbrev Bit := ZMod 2

def cuts (n : ℕ) (S : Finset ℕ) := (Ico 1 n).filter (· ∈ S)

def letters (n : ℕ) := Ico 1 (n+1)

@[simp] lemma letters_card (n : ℕ) : (letters n).card = n := by
  simp [letters]

def β (n : ℕ) (S : Finset ℕ) := (cls (letters n) (cuts n S)).card

/-- Last-cut recurrence. Only smaller indices are consulted. -/
def dp (S : Finset ℕ) (n : ℕ) : Bit :=
  1 + ∑ i ∈ cuts n S, if _h : i < n then (n.choose i : Bit) * dp S i else 0
termination_by n

lemma dp_step (S : Finset ℕ) (n : ℕ) :
    dp S n = 1 + ∑ i ∈ cuts n S, (n.choose i : Bit) * dp S i := by
  rw [dp]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [dite_eq_left (mem_Ico.mp (mem_filter.mp hi).1).2]

lemma cancel_bit (a b c : Bit) (h : a + b = c) : b = a + c := by
  rw [← h, ← add_assoc, show a + a = 0 by clear h; revert a; decide, zero_add]

/-- Earlier cuts of the same ambient mask are used at every recursive call. -/
lemma count (S T : Finset ℕ) (A : Finset ℕ) (h : T ⊆ cuts A.card S)
    (down : ∀ i ∈ T, ∀ j ∈ cuts i S, j ∈ T) :
    ((cls A T).card : Bit) = 1 + ∑ i ∈ T, (A.card.choose i : Bit) * dp S i := by
  induction T using Finset.induction_on_max generalizing A with
  | empty => simp [base]
  | insert i T ht ih =>
    have hi := h (mem_insert_self i T)
    have hi' := (mem_Ico.mp (mem_filter.mp hi).1).2
    have eq : T = cuts i S := by
      ext j
      constructor
      · intro hj
        obtain ⟨hb,hm⟩ := mem_filter.mp (h (mem_insert_of_mem hj))
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hb).1, ht j hj⟩,hm⟩
      intro hj
      exact (mem_insert.mp (down i (mem_insert_self i T) j hj)).resolve_left
        (mem_Ico.mp (mem_filter.mp hj).1).2.ne
    have closed : ∀ k ∈ T, ∀ j ∈ cuts k S, j ∈ T := by
      intro k hk j hj
      exact (mem_insert.mp (down k (mem_insert_of_mem hk) j hj)).resolve_left
        (lt_trans (mem_Ico.mp (mem_filter.mp hj).1).2 (ht k hk)).ne
    have p : ∀ B ∈ powersetCard i A, ((cls B T).card : Bit) = dp S i := by
      intro B hb
      have e := (mem_powersetCard.mp hb).2
      rw [ih B (by simp [e, eq]) closed, e, eq, ← dp_step]
    have z := congrArg (fun m : ℕ => (m : Bit)) (split A T i hi' ht)
    simp only [Nat.cast_add, Nat.cast_sum] at z
    rw [sum_congr rfl p, sum_const, card_powersetCard, nsmul_eq_mul] at z
    rw [cancel_bit _ _ _ z, ih A (fun _ m => h (mem_insert_of_mem m)) closed,
      sum_insert (show i ∉ T from fun m => lt_irrefl _ (ht i m)), add_assoc, add_comm (∑ j ∈ T, (A.card.choose j : Bit) * dp S j)]

theorem beta_dp (S : Finset ℕ) (n : ℕ) : (β n S : Bit) = dp S n := by
  unfold β
  rw [count S (cuts n S) (letters n) (by simp) ?_, letters_card, ← dp_step]
  intro i hi j hj
  obtain ⟨hb,hm⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hb).1,
    lt_trans (mem_Ico.mp hb).2 (mem_Ico.mp (mem_filter.mp hi).1).2⟩,hm⟩

theorem beta_step (S : Finset ℕ) (n : ℕ) :
    (β n S : ZMod 2) = 1 + ∑ i ∈ (Ico 1 n).filter (· ∈ S),
      (n.choose i : ZMod 2) * (β i S : ZMod 2) := by
  simp only [beta_dp]
  exact dp_step S n

def f (n : ℕ) : ℕ :=
  ((Ico 1 n).powerset.filter fun S => (cls (letters n) S).card % 2 = 1).card

def answer (n : ℕ) : ℕ :=
  ((Ico 1 n).powerset.filter fun S => dp S n = 1).card

theorem recurrence (n : ℕ) : f n = answer n := by
  unfold f answer
  congr 1
  apply filter_congr
  intro S h
  have he : cuts n S = S := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => mem_powerset.mp h hi)
  rw [← beta_dp, β, he]
  rw [← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast, ZMod.val_one]

theorem f_beta (n : ℕ) : f n =
    ((Ico 1 n).powerset.filter fun S => (β n S : ZMod 2) = 1).card := by
  simp only [recurrence, answer, beta_dp]

end Stanley

/-! Compare the definitions in lefttosolve2/open-math-agents,
statements/mo-419698.lean (Genbox, Claude Code claude-sonnet-5-5, Apache 2.0).
Adapted from OMA.S_mo_419698 with Finset opened. The alphabet there starts at
zero. We use the general alphabet theorem again, so no relabelling lemma is
needed. The raw count below does not clip the mask. -/
namespace Stanley.LTS

def descSet (l : List ℕ) : Finset ℕ :=
  (Icc 1 (l.length - 1)).filter fun i => l.getD i 0 < l.getD (i - 1) 0

def beta (n : ℕ) (S : Finset ℕ) : ℕ :=
  (((List.range n).permutations').filter fun l => decide (descSet l = S)).length

def f (n : ℕ) : ℕ :=
  ((Icc 1 (n - 1)).powerset.filter fun S => Odd (beta n S)).card

lemma interval (n : ℕ) : Icc 1 (n - 1) = Ico 1 n := by
  ext i
  rw [mem_Icc, mem_Ico]
  omega

lemma desc_eq (l : List ℕ) : descSet l = desc l := by
  unfold descSet desc
  rw [interval]
  apply filter_congr
  intro i hi
  have h := (mem_Ico.mp hi).2
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by omega), dite_eq_left h]

lemma beta_eq (n : ℕ) (S : Finset ℕ) : beta n S = (cls (range n) S).card := by
  have hn := (List.permutations_perm_permutations' (List.range n)).nodup_iff.mp
    (List.nodup_permutations _ List.nodup_range)
  unfold beta
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext w
  simp only [cls, sort_range, mem_filter, List.mem_toFinset, List.mem_filter,
    List.mem_permutations, List.mem_permutations', decide_eq_true_eq, desc_eq]

theorem recurrence (n : ℕ) : f n = answer n := by
  unfold f answer
  rw [interval]
  congr 1
  apply filter_congr
  intro S hs
  have he : cuts n S = S := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => mem_powerset.mp hs hi)
  have hc := count S (cuts n S) (range n) (by simp) (by
    intro i hi j hj
    obtain ⟨hb,hm⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hb).1,
      lt_trans (mem_Ico.mp hb).2 (mem_Ico.mp (mem_filter.mp hi).1).2⟩,hm⟩)
  rw [card_range, ← dp_step, he] at hc
  rw [Nat.odd_iff, beta_eq, ← hc, ← (ZMod.val_injective 2).eq_iff,
    ZMod.val_natCast, ZMod.val_one]

end Stanley.LTS


/-! Exact cancellation on an antichain of a finite poset.
The two compulsory endpoints are external. Lists run downwards. -/
noncomputable section
namespace OddCut
open Finset
open scoped Classical
abbrev Bit := ZMod 2

lemma bit (b : Bit) : b = 0 ∨ b = 1 := by
  revert b
  decide

variable {P : Type} [PartialOrder P]

def below (t : Finset P) (v : P) := t.filter (· < v)

lemma smaller (t : Finset P) (v : P) (hv : v ∈ t) :
    (below t v).card < t.card :=
  card_lt_card (filter_ssubset.mpr ⟨v, hv, lt_irrefl _⟩)

def chains (t : Finset P) : Finset (List P) :=
  insert [] (t.attach.biUnion fun v =>
    (chains (below t v.val)).image (List.cons v.val))
termination_by t.card
decreasing_by exact smaller t v.val v.property

theorem mem_chains (t : Finset P) (l : List P) :
    l ∈ chains t ↔ l.Pairwise (· > ·) ∧ ∀ x ∈ l, x ∈ t := by
  induction l generalizing t with
  | nil => rw [chains]; simp
  | cons a l ih =>
    rw [chains]
    simp only [mem_insert, List.cons_ne_nil, false_or, mem_biUnion, mem_image,
      List.cons.injEq, List.pairwise_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨v, _, m, hm, ha, rfl⟩
      subst a
      obtain ⟨hp, ht⟩ := (ih _).mp hm
      exact ⟨⟨fun x hx => (mem_filter.mp (ht x hx)).2, hp⟩, v.property,
        fun x hx => (mem_filter.mp (ht x hx)).1⟩
    · rintro ⟨⟨h, hp⟩, ha, ht⟩
      exact ⟨⟨a, ha⟩, mem_attach _ _, l,
        (ih _).mpr ⟨hp, fun x hx => mem_filter.mpr ⟨ht x hx, h x hx⟩⟩, rfl, rfl⟩

theorem count (t : Finset P) :
    (chains t).card = 1 + ∑ v ∈ t, (chains (below t v)).card := by
  rw [chains, card_insert_of_notMem, card_biUnion, Nat.add_comm]
  · congr 1
    rw [← sum_attach t (fun v => (chains (below t v)).card)]
    exact sum_congr rfl fun v _ => card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro l hl hr
    obtain ⟨_, _, rfl⟩ := mem_image.mp hl
    obtain ⟨_, _, he⟩ := mem_image.mp hr
    exact hab (Subtype.ext (List.cons.inj he).1.symm)
  · simp

variable [Fintype P]
def parity (t : Finset P) : Bit := (chains t).card
def w (t : Finset P) (v : P) : Bit := if v ∈ t then parity (below t v) else 0
def pre (f : P → Bit) (v : P) : Bit := 1 + ∑ u, if u < v then f u else 0

lemma total (t : Finset P) : parity t = 1 + ∑ v, w t v := by
  unfold parity w
  rw [count, Nat.cast_add, Nat.cast_one, Nat.cast_sum, ← sum_filter]
  simp [parity]

omit [Fintype P] in
lemma local_eq {s t : Finset P} {v : P}
    (h : ∀ u, u < v → (u ∈ s ↔ u ∈ t)) : below s v = below t v := by
  ext u
  simp only [below, mem_filter]
  exact ⟨fun ⟨a,b⟩ => ⟨(h u b).mp a,b⟩, fun ⟨a,b⟩ => ⟨(h u b).mpr a,b⟩⟩

lemma activity (t : Finset P) (v : P) : parity (below t v) = pre (w t) v := by
  rw [total, pre]
  congr 1
  apply sum_congr rfl
  intro u _
  by_cases hu : u < v
  · have e : below (below t v) u = below t u :=
      local_eq fun x hx => by simp [below, hx.trans hu]
    simp only [w, e, ite_eq_left hu]
    simp [below, hu]
  · simp [w, below, hu]

lemma step (t : Finset P) (v : P) :
    w t v = if v ∈ t then pre (w t) v else 0 := by rw [w, activity]

/-- Every attainable support is odd on each of its own inclusive ideals. -/
def OddState (f : P → Bit) : Prop :=
  ∀ v, f v = 1 → (∑ u, if u ≤ v then f u else 0) = 1

lemma inclusive (f : P → Bit) (v : P) :
    (∑ u, if u ≤ v then f u else 0) =
      (∑ u, if u < v then f u else 0) + f v := by
  rw [← show (∑ u, if u = v then f u else 0) = f v by simp, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rcases eq_or_ne u v with rfl | h
  · simp
  · simp [le_iff_lt_or_eq, h]

lemma solve (t : Finset P) (f : P → Bit) :
    w t = f ↔ ∀ v, f v = if v ∈ t then pre f v else 0 := by
  constructor
  · rintro rfl
    exact step t
  · intro hf
    funext v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      have a : pre (w t) v = pre f v := by
        unfold pre
        congr 1
        apply sum_congr rfl
        intro u _
        split
        · exact ih u ‹u < v›
        · rfl
      rw [step, a, ← hf v]

def support (f : P → Bit) := univ.filter fun v => f v = 1
def allowed (f : P → Bit) := univ.filter fun v => f v = 1 ∨ pre f v = 0

lemma active (f : P → Bit) (hf : OddState f) {v : P} (hv : f v = 1) :
    pre f v = 1 := by
  have e := hf v hv
  rw [inclusive, hv, add_comm] at e
  exact e

theorem fiber (t : Finset P) (f : P → Bit) :
    w t = f ↔ OddState f ∧ t ∈ Icc (support f) (allowed f) := by
  rw [solve, mem_Icc]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [inclusive, hv, add_comm]
      have e := h v
      split at e
      · exact e.symm.trans hv
      · exact absurd (e.symm.trans hv) zero_ne_one
    · intro v hv
      by_contra ht
      have e := h v
      rw [ite_eq_right ht] at e
      exact zero_ne_one (e.symm.trans (mem_filter.mp hv).2)
    · intro v hv
      have e := h v
      rw [ite_eq_left hv] at e
      exact mem_filter.mpr ⟨mem_univ _, (bit (f v)).symm.imp_right (fun b => e.symm.trans b)⟩
  · rintro ⟨hf, hlo, hhi⟩ v
    rcases bit (f v) with e | e
    · by_cases hv : v ∈ t
      · have d := (mem_filter.mp (hhi hv)).2.resolve_left (by simp [e])
        rw [ite_eq_left hv, e, d]
      · rw [ite_eq_right hv, e]
    · have hv := hlo (show v ∈ support f from mem_filter.mpr ⟨mem_univ _, e⟩)
      rw [ite_eq_left hv, active f hf e, e]

lemma bounds (f : P → Bit) : support f ⊆ allowed f :=
  fun _ h => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp h).2⟩

theorem states (f : P → Bit) : (∃ t, w t = f) ↔ OddState f :=
  ⟨fun ⟨t,h⟩ => ((fiber t f).mp h).1,
   fun h => ⟨support f, (fiber _ _).mpr ⟨h, mem_Icc.mpr ⟨le_rfl, bounds f⟩⟩⟩⟩

theorem multiplicity (f : P → Bit) (hf : OddState f) :
    (univ.filter fun t : Finset P => w t = f).card =
      2 ^ ((allowed f).card - (support f).card) := by
  have eq : (univ.filter fun t : Finset P => w t = f) = Icc (support f) (allowed f) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, fiber, hf]
  rw [eq, card_Icc_finset (bounds f)]

def post (y : P → Bit) (v : P) := pre (P := Pᵒᵈ) y v
def rev (h : Finset P) : P → Bit := w (P := Pᵒᵈ) h

lemma transpose (f y : P → Bit) :
    (∑ u, f u * post y u) + ∑ v, y v =
    (∑ u, f u) + ∑ v, pre f v * y v := by
  have ep (u : P) : post y u = 1 + ∑ v, if u < v then y v else 0 := rfl
  simp only [ep, pre, mul_add, add_mul, one_mul, mul_one, mul_sum, sum_mul,
    mul_ite, ite_mul, zero_mul, mul_zero, sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun u v => if u < v then f u * y v else 0)]
  ring

/-- Eliminate an arbitrary selected upper region by transposition. -/
lemma flux (t h : Finset P) (hs : h ⊆ t) :
    parity t = 1 + (∑ v, rev h v) +
      ∑ v, (if v ∈ h then 0 else w t v) * post (rev h) v := by
  have e (v : P) : w t v * post (rev h) v =
      (if v ∈ h then 0 else w t v) * post (rev h) v + pre (w t) v * rev h v := by
    have a : rev h v = if v ∈ h then post (rev h) v else 0 := step (P := Pᵒᵈ) h v
    by_cases hv : v ∈ h
    · have b := step t v
      rw [ite_eq_left (hs hv)] at b
      rw [ite_eq_left hv] at a
      rw [ite_eq_left hv, b, a, zero_mul, zero_add]
    · rw [ite_eq_right hv] at a
      rw [ite_eq_right hv, a, mul_zero, add_zero]
  have z := transpose (w t) (rev h)
  simp only [e, sum_add_distrib] at z
  rw [add_right_comm] at z
  have q := add_right_cancel z
  rw [total, ← q]
  ring

variable (ρ : P → ℕ) (r : ℕ)
abbrev Mid := {v : P // ρ v = r}
def lo (a : Finset P) := a.filter fun v => ρ v < r
def hi (a : Finset P) := a.filter fun v => r < ρ v
def extend (s : Mid ρ r → Bit) (v : P) : Bit := if h : ρ v = r then s ⟨v,h⟩ else 0
def pick (a : Finset P) (s : Mid ρ r → Bit) :=
  univ.filter fun v => if ρ v = r then extend ρ r s v = 1 else v ∈ a

/-- Bottom-to-top, bottom-to-high, and low-to-(high or top) jumps. -/
def jump (a : Finset P) : Bit :=
  1 + (∑ v, rev (hi ρ r a) v) +
    ∑ v, w (lo ρ r a) v * post (rev (hi ρ r a)) v

def coeff (a : Finset P) (v : P) : Bit :=
  pre (w (lo ρ r a)) v * post (rev (hi ρ r a)) v

lemma at_cut (mono : StrictMono ρ) (a : Finset P) (s : Mid ρ r → Bit) (v : P) :
    (if v ∈ hi ρ r a then 0 else w (pick ρ r a s) v) * post (rev (hi ρ r a)) v =
    w (lo ρ r a) v * post (rev (hi ρ r a)) v + extend ρ r s v * coeff ρ r a v := by
  have eq (hv : ρ v ≤ r) : below (pick ρ r a s) v = below (lo ρ r a) v := by
    apply local_eq
    intro u hu
    have lt := lt_of_lt_of_le (mono hu) hv
    simp [pick, lo, lt, lt.ne]
  have hp : v ∈ pick ρ r a s ↔ (if ρ v = r then extend ρ r s v = 1 else v ∈ a) := by
    simp only [pick, mem_filter, mem_univ, true_and]
  have hl : v ∈ lo ρ r a ↔ v ∈ a ∧ ρ v < r := mem_filter
  have hh : v ∈ hi ρ r a ↔ v ∈ a ∧ r < ρ v := mem_filter
  rcases lt_trichotomy (ρ v) r with h | h | h
  · have zero : extend ρ r s v = 0 := by simp [extend, h.ne]
    by_cases hv : v ∈ a <;>
      simp [w, eq h.le, hp, hl, hh, hv, h, h.ne, not_lt_of_ge h.le, zero]
  · have act : parity (below (pick ρ r a s) v) = pre (w (lo ρ r a)) v :=
      (congrArg parity (eq h.le)).trans (activity _ _)
    rcases bit (extend ρ r s v) with e | e <;>
      simp [w, act, hp, hl, hh, h, e, coeff]
  · have zero : extend ρ r s v = 0 := by simp [extend, h.ne']
    by_cases hv : v ∈ a <;> simp [hp, hl, hh, w, zero, hv, h, h.ne', not_lt_of_ge h.le]

theorem cut (mono : StrictMono ρ) (a : Finset P) (s : Mid ρ r → Bit) :
    parity (pick ρ r a s) =
      jump ρ r a + ∑ v : Mid ρ r, s v * coeff ρ r a v := by
  have hs : hi ρ r a ⊆ pick ρ r a s := by
    intro v hv
    obtain ⟨ha,h⟩ := mem_filter.mp hv
    simp [pick, h.ne', ha]
  rw [flux _ _ hs]
  simp only [at_cut ρ r mono, sum_add_distrib, ← add_assoc, jump]
  congr 1
  let g := fun v => extend ρ r s v * coeff ρ r a v
  calc
    _ = ∑ v ∈ univ.filter (fun v => ρ v = r), g v := by
      rw [sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases h : ρ v = r <;> simp [g, extend, h]
    _ = ∑ v : Mid ρ r, g v := sum_subtype _ (by simp) _
    _ = _ := sum_congr rfl fun v _ => by simp [g, extend, v.property]

def sign (b : Bit) : ℤ := if b = 0 then 1 else -1

lemma toggle (b : Bit) : sign (b + 1) = -sign b := by
  rcases bit b with rfl | rfl <;> decide

/-- Uniform sum, with no division and no nonemptiness condition on I. -/
theorem fair {I : Type} [Fintype I] [DecidableEq I] (j : Bit) (c : I → Bit) :
    (∑ s : I → Bit, sign (j + ∑ v, s v * c v)) =
    if ∀ v, c v = 0 then (2 : ℤ) ^ Fintype.card I * sign j else 0 := by
  split
  next h => simp [h, Bit, ZMod.card]
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hc := (bit _).resolve_left hi
    let d : I → Bit := fun v => if v = i then 1 else 0
    let F (s : I → Bit) := sign (j + ∑ v, s v * c v)
    have hd : (∑ v, d v * c v) = 1 := by simp [d, ite_mul, hc]
    have flip (s : I → Bit) : F (s + d) = - F s := by
      simp only [F, Pi.add_apply, add_mul, sum_add_distrib, hd, ← add_assoc, toggle]
    have inv : Function.Involutive (fun s : I → Bit => s + d) := by
      intro s
      funext v
      change s v + d v + d v = s v
      have zz := neg_add_cancel (d v)
      rw [ZMod.neg_eq_self_mod_two] at zz
      rw [add_assoc, zz, add_zero]
    have eq : (∑ s, F s) = ∑ s, -F s :=
      Fintype.sum_bijective _ inv.bijective _ _ (fun s => by simp only [flip, neg_neg])
    rw [sum_neg_distrib] at eq
    change (∑ s, F s) = 0
    omega

theorem cancellation (mono : StrictMono ρ) (a : Finset P) :
    (∑ s : Mid ρ r → Bit, sign (parity (pick ρ r a s))) =
    if ∀ v : Mid ρ r, coeff ρ r a v = 0 then
      (2 : ℤ) ^ Fintype.card (Mid ρ r) * sign (jump ρ r a) else 0 := by
  simp only [cut ρ r mono]
  exact fair _ (fun v : Mid ρ r => coeff ρ r a v)

abbrev Outside := {a : Finset P // ∀ v ∈ a, ρ v ≠ r}

/-- Partition all selected vertices without redundant off-rank bits. -/
def splitMask : Finset P ≃ Outside ρ r × (Mid ρ r → Bit) where
  toFun t := (⟨t.filter fun v => ρ v ≠ r, fun _ h => (mem_filter.mp h).2⟩,
    fun v => if v.val ∈ t then 1 else 0)
  invFun u := pick ρ r u.1.val u.2
  left_inv t := by
    ext v
    by_cases h : ρ v = r <;> by_cases hv : v ∈ t <;> simp [pick, extend, h, hv]
  right_inv := by
    rintro ⟨a,s⟩
    apply Prod.ext
    · apply Subtype.ext
      ext v
      by_cases h : ρ v = r
      · have hv : v ∉ a.val := fun hm => a.property v hm h
        simp [h, hv]
      · simp [pick, h]
    · funext v
      rcases bit (s v) with e | e <;> simp [pick, extend, v.property, e]

def SumLaw : Prop :=
    (∑ t : Finset P, sign (parity t)) =
      (2 : ℤ) ^ Fintype.card (Mid ρ r) *
        ∑ a : Outside ρ r, if ∀ v : Mid ρ r, coeff ρ r a.val v = 0 then
          sign (jump ρ r a.val) else 0

theorem all_masks (mono : StrictMono ρ) : SumLaw ρ r := by
  unfold SumLaw
  let G := fun u : Outside ρ r × (Mid ρ r → Bit) => sign (parity (pick ρ r u.1.val u.2))
  have eq : (∑ t : Finset P, sign (parity t)) = ∑ u, G u :=
    Fintype.sum_equiv (splitMask ρ r).symm G _ (fun _ => rfl) |>.symm
  rw [eq, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [G, cancellation ρ r mono, mul_ite, mul_zero]

abbrev Interior (k : ℕ) := {v : Finset (Fin k) // v ≠ ∅ ∧ v ≠ univ}
def rank {k : ℕ} (v : Interior k) := v.val.card

theorem boolean (k r : ℕ) : SumLaw (@rank k) r :=
  all_masks (@rank k) r (fun x y h => card_lt_card (show x.val ⊂ y.val from h))

/-- If comparable sites are freed together, even the pointwise affine law can fail.
Both sites selected on a two-element chain give four chains, not three. -/
theorem tied_ranks :
    parity (univ : Finset Bool) ≠ (1 : Bit) + 1 + 1 := by
  have a : w univ false = 1 := by
    rw [step]
    simp [pre]
  have b : w univ true = 1 + 1 := by
    rw [step]
    rw [pre, Fintype.sum_bool, a]
    simp
  rw [total, Fintype.sum_bool, a, b]
  decide

end OddCut


/-! Binary reduction by Lucas’s theorem. -/
namespace StanleyBits
open Finset OddCut
open scoped Classical

abbrev bits (n : ℕ) := n.bitIndices.toFinset

lemma digit (n j : ℕ) : j ∈ bits n ↔ n / 2^j % 2 = 1 := by
  simp [bits, Nat.testBit_eq_decide_div_mod_eq]

lemma lucas (n i : ℕ) (hi : i < n) :
    (n.choose i : Bit) = if bits i ⊆ bits n then 1 else 0 := by
  have h := Choose.choose_modEq_prod_range_choose_nat n.lt_two_pow_self
    (hi.trans n.lt_two_pow_self)
  rw [(ZMod.natCast_eq_natCast_iff _ _ 2).mpr h]
  split
  next sub =>
    suffices (∏ j ∈ range n, (n / 2^j % 2).choose (i / 2^j % 2)) = 1 by rw [this, Nat.cast_one]
    apply prod_eq_one
    intro j _
    rcases Nat.mod_two_eq_zero_or_one (i / 2^j) with hz | ho
    · simp [hz]
    · rw [ho, (digit n j).mp (sub ((digit i j).mpr ho)), Nat.choose_self]
  next sub =>
    obtain ⟨j,hj,hj'⟩ := not_subset.mp sub
    have hjn : j < n :=
      (j.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices
        (List.mem_toFinset.mp hj))).trans hi
    have hz := (Nat.mod_two_eq_zero_or_one (n / 2^j)).resolve_right
      (mt (digit n j).mpr hj')
    suffices (∏ x ∈ range n, (n / 2^x % 2).choose (i / 2^x % 2)) = 0 by rw [this, Nat.cast_zero]
    apply prod_eq_zero (mem_range.mpr hjn)
    rw [hz, (digit i j).mp hj]
    decide

def Step (S : Finset ℕ) (b : ℕ → Bit) : Prop :=
  ∀ n : ℕ, b n = 1 + ∑ i ∈ (Ico 1 n).filter (· ∈ S), (n.choose i : Bit) * b i

def sites (S : Finset ℕ) (n : ℕ) :=
  ((Ico 1 n).filter (· ∈ S)).filter fun i => bits i ⊆ bits n

theorem binary {S b} (h : Step S b) (n : ℕ) :
    b n = 1 + ∑ i ∈ sites S n, b i := by
  rw [sites, sum_filter, h n]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [lucas n i (mem_Ico.mp (mem_filter.mp hi).1).2]
  by_cases hs : bits i ⊆ bits n <;> simp [hs]

variable {k : ℕ} (e : Fin k ↪ ℕ)
def code (u : Finset (Fin k)) : ℕ := ∑ j ∈ u.map e, 2^j

@[simp] lemma decode (u : Finset (Fin k)) : bits (code e u) = u.map e := by
  exact toFinset_bitIndices_sum_two_pow (u.map e)

lemma inj : Function.Injective (code e) := by
  intro u v h
  have a := congrArg bits h
  simpa only [decode, map_inj] using a

lemma strict : StrictMono (code e) := by
  intro u v h
  apply lt_of_le_of_ne _ (fun he => h.ne (inj e he))
  unfold code
  exact sum_le_sum_of_subset (map_subset_map.mpr h.le)

def mask (S : Finset ℕ) (u : Finset (Fin k)) : Finset (Interior k) :=
  univ.filter fun v => v.val ⊂ u ∧ code e v.val ∈ S

lemma lower (S : Finset ℕ) {u : Finset (Fin k)} {v : Interior k}
    (hv : v ∈ mask e S u) : below (mask e S u) v = mask e S v.val := by
  have h := (mem_filter.mp hv).2.1
  ext w
  simp only [below, mask, mem_filter, mem_univ, true_and]
  change ((w.val < u ∧ _) ∧ w.val < v.val) ↔ w.val < v.val ∧ _
  exact ⟨fun a => ⟨a.2,a.1.2⟩, fun a => ⟨⟨a.1.trans h,a.2⟩,a.1⟩⟩

theorem bridge {S b} (h : Step S b) (u : Finset (Fin k)) :
    b (code e u) = parity (mask e S u) := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rw [binary h, parity, OddCut.count, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    congr 1
    symm
    apply sum_bij (fun v _ => code e v.val)
    · intro v hv
      obtain ⟨hs,hm⟩ := (mem_filter.mp hv).2
      have hp := strict e (show (∅ : Finset (Fin k)) < v.val from
        bot_lt_iff_ne_bot.mpr v.property.1)
      have hz : code e ∅ = 0 := by simp [code]
      rw [hz] at hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hp,strict e hs⟩,hm⟩,
        by rw [decode, decode]; exact map_subset_map.mpr hs.1⟩
    · exact fun _ _ _ _ he => Subtype.ext (inj e he)
    · intro i hi
      obtain ⟨hi,hsub⟩ := mem_filter.mp hi
      obtain ⟨hr,hm⟩ := mem_filter.mp hi
      obtain ⟨hp,hl⟩ := mem_Ico.mp hr
      rw [decode] at hsub
      obtain ⟨v,hv,he⟩ := subset_map_iff.mp hsub
      have hc : code e v = i := by rw [code, ← he]; exact sum_toFinset_bitIndices_two_pow i
      have hs : v < u := lt_of_le_of_ne hv (fun eq => hl.ne (hc.symm.trans (congrArg (code e) eq)))
      have hn : v ≠ ∅ := by rintro rfl; simp [code] at hc; omega
      have ht : v ≠ univ := (hs.trans_le (subset_univ u)).ne
      exact ⟨⟨v,hn,ht⟩, mem_filter.mpr ⟨mem_univ _,hs, hc.symm ▸ hm⟩,hc⟩
    · intro v hv
      rw [lower e S hv]
      exact (ih v.val (mem_filter.mp hv).2.1).symm

end StanleyBits

namespace StanleyBits
open Finset OddCut
open scoped Classical
variable {k : ℕ} (e : Fin k ↪ ℕ)

def label : Interior k ↪ ℕ where
  toFun v := code e v.val
  inj' := fun _ _ h => Subtype.ext (inj e h)

lemma valid (v : Interior k) : label e v ∈ Ico 1 (code e univ) := by
  have hp := strict e (show (∅ : Finset (Fin k)) < v.val from
    bot_lt_iff_ne_bot.mpr v.property.1)
  have hz : code e ∅ = 0 := by simp [code]
  rw [hz] at hp
  exact mem_Ico.mpr ⟨hp,strict e (lt_top_iff_ne_top.mpr v.property.2)⟩

def project (S : Finset ℕ) := mask e S univ

lemma selected (S : Finset ℕ) (v : Interior k) :
    v ∈ project e S ↔ label e v ∈ S := by
  have hv : v.val < univ := lt_top_iff_ne_top.mpr v.property.2
  exact mem_filter.trans (and_iff_right (mem_univ _)) |>.trans (and_iff_right hv)

theorem beta (S : Finset ℕ) :
    (Stanley.β (code e univ) S : Bit) = parity (project e S) :=
  bridge e (S := S) (b := fun n => Stanley.β n S) (Stanley.beta_step S) univ

lemma fibers (t : Finset (Interior k)) :
    (((Ico 1 (code e univ)).powerset.filter fun S => project e S = t)).card =
    2 ^ (code e univ - 1 - Fintype.card (Interior k)) := by
  let A := Ico 1 (code e univ)
  let B := A \ univ.map (label e)
  have ha (t : Finset (Interior k)) : t.map (label e) ⊆ A := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_map.mp hi
    exact valid e v
  have eq : (A.powerset.filter fun S => project e S = t) =
      Icc (t.map (label e)) (t.map (label e) ∪ B) := by
    ext S
    rw [mem_filter, mem_powerset, mem_Icc]
    constructor
    · rintro ⟨hs,rfl⟩
      constructor
      · intro i hi
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
        exact (selected e S v).mp hv
      · intro i hi
        by_cases h : i ∈ univ.map (label e)
        · obtain ⟨v,_,rfl⟩ := mem_map.mp h
          exact mem_union_left _ (mem_map.mpr ⟨v,(selected e S v).mpr hi,rfl⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hs hi,h⟩)
    · rintro ⟨hl,hu⟩
      refine ⟨Subset.trans hu (union_subset (ha t) sdiff_subset), ?_⟩
      ext v
      rw [selected]
      constructor
      · intro hv
        rcases mem_union.mp (hu hv) with hm | hm
        · exact (mem_map' _).mp hm
        · exact False.elim ((mem_sdiff.mp hm).2 (mem_map.mpr ⟨v,mem_univ _,rfl⟩))
      · exact fun hv => hl (mem_map.mpr ⟨v,hv,rfl⟩)
  have hd : Disjoint (t.map (label e)) B :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (map_subset_map.mpr (subset_univ t) hi)
  rw [eq, card_Icc_finset subset_union_left, card_union_of_disjoint hd, Nat.add_sub_cancel_left]
  unfold B
  rw [card_sdiff_of_subset (ha univ), card_map, card_univ]
  simp [A]

theorem bias :
    (2 : ℤ)^(code e univ - 1) - 2 * Stanley.f (code e univ) =
      2^(code e univ - 1 - Fintype.card (Interior k)) *
        ∑ t : Finset (Interior k), sign (parity t) := by
  let n := code e univ
  let C := (Ico 1 n).powerset
  have hs : ∀ S, sign (parity (project e S)) =
      (1 : ℤ) - 2 * (if (Stanley.β n S : Bit) = 1 then 1 else 0) := by
    intro S
    rw [← beta]
    change sign ((Stanley.β n S : Bit)) = _
    rcases bit ((Stanley.β n S : Bit)) with h | h <;> rw [h] <;> decide
  have ht : ∑ S ∈ C, sign (parity (project e S)) =
      (2 : ℤ)^(n - 1) - 2 * Stanley.f n := by
    simp_rw [hs]
    rw [sum_sub_distrib, ← mul_sum, sum_boole, Stanley.f_beta]
    simp [C]
  change (2 : ℤ)^(n - 1) - 2 * Stanley.f n = _
  rw [← ht, ← sum_fiberwise' C (project e) (fun t => sign (parity t)), mul_sum]
  apply sum_congr rfl
  intro t _
  rw [sum_const, show (C.filter fun S => project e S = t).card = _ from fibers e t,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

noncomputable def positions (n : ℕ) : Fin (bits n).card ↪ ℕ :=
  (Fintype.equivFinOfCardEq (α := ↥(bits n)) (Fintype.card_coe _)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

lemma full (n : ℕ) : code (positions n) univ = n := by
  have hm : univ.map (positions n) = bits n := by
    ext j
    rw [mem_map]
    constructor
    · rintro ⟨v,_,rfl⟩
      exact ((Fintype.equivFinOfCardEq (α := ↥(bits n)) (Fintype.card_coe _)).symm v).property
    · intro hj
      let g := Fintype.equivFinOfCardEq (α := ↥(bits n)) (Fintype.card_coe _)
      exact ⟨g ⟨j,hj⟩,mem_univ _,congrArg Subtype.val (g.symm_apply_apply ⟨j,hj⟩)⟩
  rw [code, hm]
  exact sum_toFinset_bitIndices_two_pow n

/-- Signed sum after averaging out a rank, including its number of choices. -/
def rankSum {P : Type} [PartialOrder P] [Fintype P] (ρ : P → ℕ) (r : ℕ) : ℤ :=
  (2 : ℤ) ^ Fintype.card (Mid ρ r) *
    ∑ a : Outside ρ r, if ∀ v : Mid ρ r, coeff ρ r a.val v = 0 then
      sign (jump ρ r a.val) else 0

def cutValue (k r : ℕ) := rankSum (@rank k) r

lemma cutValue_eq (k r : ℕ) :
    (∑ t : Finset (Interior k), sign (parity t)) = cutValue k r :=
  boolean k r

theorem bias_all (n : ℕ) :
    (2 : ℤ)^(n-1) - 2 * Stanley.f n =
      2^(n-1-Fintype.card (Interior (bits n).card)) *
      ∑ t : Finset (Interior (bits n).card), sign (parity t) := by
  simpa only [full] using bias (positions n)

set_option maxHeartbeats 800000 in
theorem exact_cut (n r : ℕ) :
    (2 : ℤ)^(n-1) - 2 * Stanley.f n =
      2^(n-1-Fintype.card (Interior (bits n).card)) * cutValue (bits n).card r :=
  (bias_all n).trans (congrArg (fun z : ℤ =>
    2^(n-1-Fintype.card (Interior (bits n).card)) * z) (cutValue_eq (bits n).card r))

/-- The unclipped zero-based permutation count in the LTS statement. -/
theorem lts_exact_cut (n r : ℕ) :
    (2 : ℤ)^(n-1) - 2 * Stanley.LTS.f n =
      2^(n-1-Fintype.card (Interior (bits n).card)) * cutValue (bits n).card r := by
  rw [Stanley.LTS.recurrence, ← Stanley.recurrence]
  exact exact_cut n r

theorem beta_all (n : ℕ) (S : Finset ℕ) :
    (Stanley.β n S : Bit) = parity (project (positions n) S) := by
  simpa only [full] using beta (positions n) S

example : sites (range 11) 10 = {2,8} := by decide
example : sites (range 9) 8 = ∅ := by decide
example : sites (range 1) 0 = ∅ := by decide
end StanleyBits

namespace StanleyBits
open OddCut
open scoped Classical

/-- Raw equality of descent sets requires a legal mask. -/
theorem lts_parity (n : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 (n-1)) :
    (Stanley.LTS.beta n S : ZMod 2) = parity (project (positions n) S) := by
  rw [Stanley.LTS.interval] at hs
  have he : Stanley.cuts n S = S := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => hs hi)
  have hc := Stanley.count S (Stanley.cuts n S) (range n) (by simp) (by
    intro i hi j hj
    obtain ⟨hb,hm⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hb).1,
      lt_trans (mem_Ico.mp hb).2 (mem_Ico.mp (mem_filter.mp hi).1).2⟩,hm⟩)
  rw [card_range, ← Stanley.dp_step, he] at hc
  rw [Stanley.LTS.beta_eq, hc, ← beta_all, Stanley.beta_dp]

lemma interior_bound (n : ℕ) : Fintype.card (Interior (bits n).card) ≤ n-1 := by
  have h : univ.map (label (positions n)) ⊆ Ico 1 n := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_map.mp hi
    simpa only [full] using valid (positions n) v
  simpa using card_le_card h

/-- Removing positions that do not belong to the binary support merely
scales the number of odd classes. No normalization by real numbers is needed. -/
theorem lts_scale {m n : ℕ} (hm : 1 ≤ m) (hle : m ≤ n)
    (hk : (bits n).card = (bits m).card) :
    (Stanley.LTS.f n : ℤ) = 2^(n-m) * Stanley.LTS.f m := by
  have hb := interior_bound m
  have h := lts_exact_cut n 0
  rw [hk, show n-1-Fintype.card (Interior (bits m).card) =
      (n-m) + (m-1-Fintype.card (Interior (bits m).card)) by omega,
      pow_add, mul_assoc, ← lts_exact_cut m 0,
      show n-1 = (n-m)+(m-1) by omega, pow_add, mul_sub,
      ← mul_assoc _ (2 : ℤ) (Stanley.LTS.f m : ℤ),
      mul_comm ((2 : ℤ)^(n-m)) 2, mul_assoc (2 : ℤ)] at h
  omega

end StanleyBits
end

example : Stanley.LTS.beta 2 {2} = 0 ∧ Stanley.β 2 {2} = 1 := by
  refine ⟨by decide, ?_⟩
  rw [Stanley.β, show Stanley.cuts 2 {2} = ∅ by decide, Stanley.base]
example : Stanley.LTS.f 0 = 1 ∧ Stanley.LTS.f 3 = 2 := by decide


namespace Stanley
open Finset

/-- A query is a row of coefficients, restricted implicitly to the current positions. -/
def row (m i : ℕ) : Bit := m.choose i
def query (A : ℕ → Bit) (S : Finset ℕ) : Bit :=
  1 + ∑ i ∈ S, A i * dp S i

lemma query_row (m : ℕ) (S : Finset ℕ) (h : S ⊆ Ico 1 m) :
    query (row m) S = dp S m := by
  have he : cuts m S = S := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => h hi)
  unfold query row
  rw [dp_step S m, he]

lemma query_insert (m : ℕ) (A : ℕ → Bit) (S : Finset ℕ) (h : S ⊆ Ico 1 m) :
    query A (insert m S) = query A S + A m * query (row m) S := by
  have same (i : ℕ) (hi : i ≤ m) : dp (insert m S) i = dp S i := by
    have eq : cuts i (insert m S) = cuts i S := by
      ext j
      simp only [cuts, mem_filter, mem_Ico, mem_insert]
      by_cases hj : j = m
      · subst j; simp [Nat.not_lt.mpr hi]
      · simp [hj]
    rw [← beta_dp, ← beta_dp, β, β, eq]
  have hm : m ∉ S := fun hm => (Nat.lt_irrefl m) (mem_Ico.mp (h hm)).2
  rw [query_row m S h, query, sum_insert hm, same m le_rfl, add_comm (A m * _), ← add_assoc]
  unfold query
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [same i (mem_Ico.mp (h hi)).2.le]

def vote (b : Bit) : ℤ := if b = 1 then 1 else 0

lemma flip_vote (A B : ℕ → Bit) (S : Finset ℕ) :
    vote (query A S + query B S) = 1 - vote (query (A+B) S) := by
  simp only [query, Pi.add_apply, add_mul, sum_add_distrib]
  generalize (∑ i ∈ S, A i * dp S i) = a
  generalize (∑ i ∈ S, B i * dp S i) = b
  clear A B S
  revert a b
  decide

/-- Scalar recurrence on the number of unprocessed positions. -/
def H : ℕ → (ℕ → Bit) → ℤ
  | 0, _ => 1
  | m+1, A => if A (m+1) = 0 then 2 * H m A
      else H m A + 2^m - H m (A + row (m+1))

theorem H_count (m : ℕ) (A : ℕ → Bit) :
    H m A = ∑ S ∈ (Icc 1 m).powerset, vote (query A S) := by
  induction m generalizing A with
  | zero =>
    rw [H, show Icc 1 (0 : ℕ) = ∅ by decide, powerset_empty, sum_singleton]
    simp [query, vote]
  | succ m ih =>
    have eq (i : ℕ) : Icc 1 i = Ico 1 (i+1) := by
      ext j
      simp only [mem_Icc, mem_Ico, Nat.lt_succ_iff]
    have he : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      rw [eq, eq m, Nat.Ico_succ_right_eq_insert_Ico (by omega : 1 ≤ m+1)]
    rw [H, he, sum_powerset_insert (by simp : m+1 ∉ Icc 1 m)]
    have ins (S : Finset ℕ) (hs : S ∈ (Icc 1 m).powerset) :=
      query_insert (m+1) A S (by rw [← eq m]; exact mem_powerset.mp hs)
    rcases OddCut.bit (A (m+1)) with ha | ha
    · rw [ite_eq_left ha, two_mul, ih]
      congr 1
      apply sum_congr rfl
      intro S hs
      rw [ins S hs, ha, zero_mul, add_zero]
    · rw [ite_eq_right (show A (m+1) ≠ 0 by rw [ha]; decide), ih, ih, add_sub_assoc]
      congr 1
      have c : (2 : ℤ)^m = ∑ _S ∈ (Icc 1 m).powerset, (1 : ℤ) := by
        simp [eq m]
      rw [c, ← sum_sub_distrib]
      apply sum_congr rfl
      intro S hs
      rw [ins S hs, ha, one_mul, flip_vote]

theorem LTS.scalar (n : ℕ) : (LTS.f n : ℤ) = H (n-1) (row n) := by
  rw [LTS.recurrence, H_count, LTS.interval]
  unfold answer
  simp only [vote]
  rw [natCast_card_filter]
  apply sum_congr rfl
  intro S hs
  rw [query_row n S (mem_powerset.mp hs)]

end Stanley
