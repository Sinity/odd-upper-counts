import Deficit
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-! Prefix sums of a decreasing rearrangement. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- Sum of the k largest entries. -/
def top (k : ℕ) (m : Multiset ℕ) : ℕ := ((m.sort (· ≥ ·)).take k).sum

lemma take_shift (a : ℕ) (t : List ℕ) (h : ∀ b ∈ t, b ≤ a) (k : ℕ) :
    (t.take k).sum ≤ ((a :: t).take k).sum := by
  cases k with
  | zero => simp
  | succ k =>
    rw [List.take_succ_cons,List.sum_cons,List.take_add_one,List.sum_append,Nat.add_comm]
    refine Nat.add_le_add_right ?_ _
    cases e : t[k]? with
    | none => simp
    | some b => simpa using h b (List.mem_of_getElem? e)

lemma sublist_take : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ (s : List ℕ), s.Sublist l →
    ∀ k, s.length ≤ k → s.sum ≤ (l.take k).sum := by
  intro l
  induction l with
  | nil =>
    intro _ s hs k _
    rw [List.eq_nil_of_sublist_nil hs]
    simp
  | cons a t ih =>
    intro sorted s hs k len
    obtain ⟨big,rest⟩ := List.pairwise_cons.mp sorted
    cases hs with
    | cons _ hs => exact (ih rest s hs k len).trans (take_shift a t big k)
    | cons_cons _ hs =>
      rename_i s
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by simp only [List.length_cons] at len; omega⟩
      rw [List.take_succ_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add_left (ih rest s hs j (by simpa using len)) _

lemma top_max {m s : Multiset ℕ} (h : s ≤ m) {k : ℕ} (card : s.card ≤ k) : s.sum ≤ top k m := by
  rw [← Multiset.sort_eq m (· ≥ ·)] at h
  obtain ⟨l,rfl⟩ := Quot.exists_rep s
  obtain ⟨t,perm,sub⟩ := Multiset.coe_le.mp h
  change (l : Multiset ℕ).sum ≤ _
  rw [Multiset.sum_coe,perm.symm.sum_eq]
  refine sublist_take _ (Multiset.pairwise_sort m (· ≥ ·)) t sub k ?_
  rw [perm.length_eq]
  exact card

lemma top_mono (m : Multiset ℕ) {j k : ℕ} (h : j ≤ k) : top j m ≤ top k m := by
  unfold top
  exact ((List.take_sublist_take_left h).sum_le_sum (fun _ _ => Nat.zero_le _))

/-- Sizes of the parts cut out by S. -/
def sizes (S : Finset (Fin n)) : Multiset ℕ :=
  (labels S).val.map fun z => (univ.filter fun i => label S i = z).card

lemma conjugate_sizes (D : Finset (Fin n)) (k : ℕ) :
    conjugate D k = ((sizes D).map (min k)).sum := by
  rw [sizes,Multiset.map_map]
  rfl

lemma mass_sizes (S : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    mass S U = (U.val.map fun z => (univ.filter fun i => label S i = z).card).sum :=
  (by_runs S U).symm

/-- Choosing k run labels is the same as taking the k largest parts. -/
theorem largest_top (S : Finset (Fin n)) (k : ℕ) : largest S k = top k (sizes S) := by
  classical
  let size (z : Finset (Fin n)) := (univ.filter fun i => label S i = z).card
  apply le_antisymm
  · apply Finset.sup_le
    intro U hU
    obtain ⟨sub,card⟩ := mem_filter.mp hU
    rw [mass_sizes]
    exact top_max (Multiset.map_le_map (val_le_iff.mpr (mem_powerset.mp sub))) (by simpa using card)
  · let le (a b : Finset (Fin n)) : Bool := decide (size b ≤ size a)
    let L := (labels S).toList.mergeSort le
    have perm : L.Perm (labels S).toList := List.mergeSort_perm _ _
    have nodup : L.Nodup := perm.nodup_iff.mpr (nodup_toList _)
    have sorted : (L.map size).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      have h := List.pairwise_mergeSort (le := le)
        (fun a b c h g => by simp only [le,decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; omega) (labels S).toList
      exact h.imp fun h => by simpa only [le,decide_eq_true_eq] using h
    have same : (sizes S).sort (· ≥ ·) = L.map size := by
      apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h g => le_antisymm g h)
        (Multiset.pairwise_sort _ _) sorted
      rw [← Multiset.coe_eq_coe,Multiset.sort_eq,← Multiset.map_coe,
        Multiset.coe_eq_coe.mpr perm,coe_toList]
      rfl
    let U := (L.take k).toFinset
    have sub : U ⊆ labels S := fun z hz => by
      have := List.mem_of_mem_take (List.mem_toFinset.mp hz)
      exact mem_toList.mp (perm.mem_iff.mp this)
    have card : U.card ≤ k := (List.toFinset_card_le _).trans (by simp)
    have e : mass S U = top k (sizes S) := by
      rw [mass_sizes,top,same,← List.map_take,
        List.toFinset_val,List.dedup_eq_self.mpr (nodup.sublist (List.take_sublist _ _))]
      rfl
    rw [← e]
    exact le_sup (f := mass S) (mem_filter.mpr ⟨mem_powerset.mpr sub,card⟩)

/-- The comparison used in the other files is dominance of sorted parts. -/
theorem dominates_top (S T : Finset (Fin n)) :
    Dominates S T ↔ ∀ k, top k (sizes T) ≤ ((sizes Sᶜ).map (min k)).sum := by
  constructor
  · intro h k
    rw [← largest_top,← conjugate_sizes]
    exact prefixes h k
  · intro h U
    let V := U ∩ labels T
    have e : mass T U = mass T V := by
      unfold mass
      congr 1
      ext i
      have : label T i ∈ labels T := mem_image_of_mem _ (mem_univ i)
      simp [V,this]
    change mass T U ≤ conjugate Sᶜ U.card
    rw [e,mass_sizes,conjugate_sizes]
    refine le_trans (top_max (Multiset.map_le_map (val_le_iff.mpr inter_subset_right)) ?_) (h U.card)
    rw [Multiset.card_map]
    exact card_le_card (inter_subset_left : V ⊆ U)

end JointDescents

/-! Prefix sums of the conjugate partition. -/
namespace JointDescents
open Finset
variable {n : ℕ}

lemma sort_sorted (l : List ℕ) (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h g => le_antisymm g h)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))

/-- The first k rows of a diagram. -/
lemma rows_prefix (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.take k).sum = (μ.cells.filter fun c => c.1 < k).card := by
  have low (c : ℕ × ℕ) (hc : c ∈ μ.cells) : c.1 < μ.colLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le _) hc
  have maps : ∀ c ∈ μ.cells.filter (fun c => c.1 < k), c.1 ∈ range (min k (μ.colLen 0)) := by
    intro c hc
    obtain ⟨hc,lt⟩ := mem_filter.mp hc
    exact mem_range.mpr (lt_min lt (low c hc))
  have row (i) (hi : i ∈ range (min k (μ.colLen 0))) :
      ((μ.cells.filter fun c => c.1 < k).filter fun c => c.1 = i).card = μ.rowLen i := by
    rw [YoungDiagram.rowLen_eq_card,YoungDiagram.row,filter_filter]
    congr 1
    apply filter_congr
    intro c _
    have := (lt_min_iff.mp (mem_range.mp hi)).1
    constructor
    · exact And.right
    · intro e; exact ⟨by omega,e⟩
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl row,YoungDiagram.rowLens,← List.map_take,
    List.take_range]
  rfl

/-- The first k columns, counted by rows. -/
lemma columns_prefix (μ : YoungDiagram) (k : ℕ) :
    (μ.rowLens.map (min k)).sum = (μ.cells.filter fun c => c.2 < k).card := by
  have maps : ∀ c ∈ μ.cells.filter (fun c => c.2 < k), c.1 ∈ range (μ.colLen 0) := by
    intro c hc
    rw [mem_range,← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le _) (mem_filter.mp hc).1
  have row (i) (_ : i ∈ range (μ.colLen 0)) :
      ((μ.cells.filter fun c => c.2 < k).filter fun c => c.1 = i).card = min k (μ.rowLen i) := by
    have e : ((μ.cells.filter fun c => c.2 < k).filter fun c => c.1 = i) =
        {i} ×ˢ range (min k (μ.rowLen i)) := by
      ext ⟨a,b⟩
      simp only [mem_filter,mem_product,mem_singleton,mem_range,lt_min_iff]
      constructor
      · rintro ⟨⟨h,lt⟩,rfl⟩
        exact ⟨rfl,lt,YoungDiagram.mem_iff_lt_rowLen.mp h⟩
      · rintro ⟨rfl,lt,h⟩
        exact ⟨⟨YoungDiagram.mem_iff_lt_rowLen.mpr h,lt⟩,rfl⟩
    rw [e,card_product,card_singleton,card_range,Nat.one_mul]
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl row,YoungDiagram.rowLens,List.map_map]
  rfl

lemma transpose_prefix (μ : YoungDiagram) (k : ℕ) :
    (μ.transpose.cells.filter fun c => c.1 < k).card = (μ.cells.filter fun c => c.2 < k).card := by
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro c hc
    obtain ⟨h,lt⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨YoungDiagram.mem_transpose.mp h,lt⟩
  · intro c hc
    obtain ⟨h,lt⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨YoungDiagram.mem_transpose.mpr h,lt⟩

/-- Prefix sums of the conjugate partition are truncated sums. -/
theorem top_conjugate (p : n.Partition) (k : ℕ) :
    top k p.conjugate.parts = (p.parts.map (min k)).sum := by
  let μ := YoungDiagram.ofPartition p
  have rows : μ.rowLens = p.parts.sort (· ≥ ·) := YoungDiagram.rowLens_ofPartition_eq_sort_parts p
  have parts : p.parts = (μ.rowLens : Multiset ℕ) := by rw [rows,Multiset.sort_eq]
  have conj : p.conjugate.parts = (μ.transpose.rowLens : Multiset ℕ) := rfl
  rw [conj,top,sort_sorted _ μ.transpose.rowLens_sorted.pairwise,rows_prefix,transpose_prefix,
    ← columns_prefix,parts,Multiset.map_coe,Multiset.sum_coe]

end JointDescents

/-! The parts cut out by a mask are the blocks of a Mathlib composition. -/
namespace JointDescents
open Finset
variable {n : ℕ}

lemma index_mono (c : Composition n) {i j : Fin n} (h : i ≤ j) : c.index i ≤ c.index j := by
  by_contra! lt
  have a := c.lt_sizeUpTo_index_succ j
  have b := c.sizeUpTo_index_le i
  have m := c.monotone_sizeUpTo (show ((c.index j).succ : ℕ) ≤ c.index i by
    rw [Fin.val_succ]; exact lt)
  have : i.val ≤ j.val := h
  omega

/-- D cuts exactly at the inner boundaries of c. -/
def Cuts (D : Finset (Fin n)) (c : Composition n) : Prop :=
  ∀ i : Fin n, i.val+1 < n → (i ∈ D ↔ ∃ k, c.sizeUpTo k = i.val+1)

lemma label_index {D : Finset (Fin n)} {c : Composition n} (h : Cuts D c) (i j : Fin n) :
    label D i = label D j ↔ c.index i = c.index j := by
  wlog le : i ≤ j generalizing i j
  · rw [eq_comm,this j i (by omega),eq_comm]
  constructor
  · intro eq
    by_contra ne
    have lt : c.index i < c.index j := lt_of_le_of_ne (index_mono c le) ne
    have a := c.lt_sizeUpTo_index_succ i
    have b := c.sizeUpTo_index_le j
    have m := c.monotone_sizeUpTo (show ((c.index i).succ : ℕ) ≤ c.index j by
      rw [Fin.val_succ]; exact lt)
    let u : Fin n := ⟨c.sizeUpTo (c.index j) - 1,by omega⟩
    have eu : u.val + 1 = c.sizeUpTo (c.index j) := by
      change c.sizeUpTo (c.index j) - 1 + 1 = _
      omega
    exact no_cut D eq u (by omega) (by omega) ((h u (by omega)).mpr ⟨_,eu.symm⟩)
  · intro eq
    apply equal_between D le
    intro u lo hi hu
    obtain ⟨k,hk⟩ := (h u (by omega)).mp hu
    have a := c.sizeUpTo_index_le i
    have b := c.lt_sizeUpTo_index_succ j
    rw [← eq,Fin.val_succ] at b
    have low : (c.index i : ℕ) < k := by
      by_contra! g
      have := c.monotone_sizeUpTo g
      omega
    have := c.monotone_sizeUpTo (show (c.index i : ℕ)+1 ≤ k from low)
    omega

theorem sizes_blocks {D : Finset (Fin n)} {c : Composition n} (h : Cuts D c) :
    sizes D = (c.blocks : Multiset ℕ) := by
  let first (b : Fin c.length) : Fin n := c.embedding b ⟨0,c.one_le_blocksFun b⟩
  have index (b) : c.index (first b) = b := c.index_embedding b _
  let f (b : Fin c.length) := label D (first b)
  have inj : Function.Injective f := fun a b e => by
    have := (label_index h _ _).mp e
    rwa [index,index] at this
  have image : labels D = univ.image f := by
    ext z
    simp only [labels,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨c.index i,(label_index h _ _).mpr (index _)⟩
    · rintro ⟨b,rfl⟩
      exact ⟨first b,rfl⟩
  have size (b : Fin c.length) :
      (univ.filter fun i => label D i = f b).card = c.blocksFun b := by
    have e : (univ.filter fun i => label D i = f b) = univ.map (c.embedding b).toEmbedding := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_map]
      rw [label_index h,index]
      have r := c.mem_range_embedding_iff' (j := i) (i := b)
      constructor
      · intro e; exact r.mpr e.symm
      · intro e; exact (r.mp e).symm
    rw [e,card_map,card_univ,Fintype.card_fin]
  rw [sizes,image,image_val_of_injOn inj.injOn,Multiset.map_map]
  calc
    _ = (univ : Finset (Fin c.length)).val.map c.blocksFun :=
      Multiset.map_congr rfl fun b _ => size b
    _ = _ := by rw [Fin.univ_val_map,c.ofFn_blocksFun]

/-- The composition of n with cuts after the places in S, by Mathlib's bijection. -/
def comp (S : Finset (Fin (n-1))) : Composition n :=
  ((compositionAsSetEquiv n).symm S).toComposition

/-- The same cuts as positions in `Fin n`. -/
def lift (S : Finset (Fin (n-1))) : Finset (Fin n) := S.map (Fin.castLEEmb (Nat.sub_le n 1))

lemma mem_lift (S : Finset (Fin (n-1))) (i : Fin n) :
    i ∈ lift S ↔ ∃ j ∈ S, j.val = i.val := by
  simp only [lift,mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩; exact ⟨j,hj,rfl⟩
  · rintro ⟨j,hj,e⟩; exact ⟨j,hj,Fin.ext e⟩

lemma lift_cuts (S : Finset (Fin (n-1))) : Cuts (lift S) (comp S) := by
  intro i hi
  let b : Fin (n+1) := ⟨i.val+1,by omega⟩
  have eb : b.val = i.val+1 := rfl
  have left : i ∈ lift S ↔ b ∈ (comp S).boundaries := by
    rw [comp,CompositionAsSet.toComposition_boundaries,mem_lift]
    have : b ∈ ((compositionAsSetEquiv n).symm S).boundaries ↔
        b = 0 ∨ b = Fin.last n ∨ ∃ (j : Fin (n-1)) (_ : j ∈ S), (b : ℕ) = j+1 := by
      simp [compositionAsSetEquiv]
    rw [this]
    constructor
    · rintro ⟨j,hj,e⟩
      exact Or.inr (Or.inr ⟨j,hj,by omega⟩)
    · rintro (e|e|⟨j,hj,e⟩)
      · have := congrArg Fin.val e
        simp only [Fin.val_zero] at this
        omega
      · have := congrArg Fin.val e
        simp only [Fin.val_last] at this
        omega
      · exact ⟨j,hj,by omega⟩
  rw [left]
  simp only [Composition.boundaries,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,congrArg Fin.val hk⟩
  · rintro ⟨k,hk⟩
    have : k < (comp S).length + 1 := by
      by_contra! g
      have := (comp S).sizeUpTo_ofLength_le k (by omega)
      omega
    exact ⟨⟨k,this⟩,Fin.ext hk⟩

theorem sizes_lift (S : Finset (Fin (n-1))) : sizes (lift S) = ((comp S).blocks : Multiset ℕ) :=
  sizes_blocks (lift_cuts S)

end JointDescents

/-! Equation (4): the count of missing pairs as a sum over pairs of partitions. -/
namespace JointDescents
open Finset Nat
variable {n : ℕ}

/-- r!/∏ m_j! for r parts with multiplicities m_j. -/
def weight (m : Multiset ℕ) : ℕ := m.card ! / ∏ j ∈ m.toFinset, (m.count j)!

/-- All orders of the entries of m. -/
noncomputable def orders (m : Multiset ℕ) : Finset (List ℕ) := m.toList.permutations.toFinset

lemma mem_orders (m : Multiset ℕ) (l : List ℕ) : l ∈ orders m ↔ (l : Multiset ℕ) = m := by
  rw [orders,List.mem_toFinset,List.mem_permutations,← Multiset.coe_eq_coe,Multiset.coe_toList]

lemma orders_step (m : Multiset ℕ) (ne : m ≠ 0) :
    orders m = m.toFinset.biUnion fun a => (orders (m.erase a)).image (List.cons a) := by
  ext l
  simp only [mem_biUnion,mem_image,mem_orders,Multiset.mem_toFinset]
  constructor
  · rintro rfl
    cases l with
    | nil => exact (ne rfl).elim
    | cons a t => exact ⟨a,by simp,t,by simp,rfl⟩
  · rintro ⟨a,ha,t,ht,rfl⟩
    rw [← Multiset.cons_coe,ht,Multiset.cons_erase ha]

lemma orders_count (m : Multiset ℕ) :
    (orders m).card * ∏ j ∈ m.toFinset, (m.count j)! = m.card ! := by
  induction h : m.card generalizing m with
  | zero =>
    rw [Multiset.card_eq_zero] at h
    subst h
    have : orders 0 = {[]} := by ext l; simp [mem_orders]
    simp [this]
  | succ r ih =>
    have ne : m ≠ 0 := by rintro rfl; simp at h
    have dis : (m.toFinset : Set ℕ).PairwiseDisjoint
        fun a => (orders (m.erase a)).image (List.cons a) := by
      intro a _ b _ ab
      refine disjoint_left.mpr fun l hl hl' => ab ?_
      obtain ⟨s,_,rfl⟩ := mem_image.mp hl
      obtain ⟨t,_,e⟩ := mem_image.mp hl'
      exact (List.cons.inj e).1.symm
    have each (a) (ha : a ∈ m.toFinset) :
        (orders (m.erase a)).card * ∏ j ∈ m.toFinset, (m.count j)! = r ! * m.count a := by
      have ha' := Multiset.mem_toFinset.mp ha
      have card : (m.erase a).card = r := by rw [Multiset.card_erase_of_mem ha',h]; rfl
      have pos : 0 < m.count a := Multiset.count_pos.mpr ha'
      have small : ∏ j ∈ (m.erase a).toFinset, ((m.erase a).count j)! =
          ∏ j ∈ m.toFinset, ((m.erase a).count j)! := by
        apply prod_subset
        · intro j hj
          exact Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp hj))
        · intro j _ hj
          rw [Multiset.count_eq_zero.mpr (fun g => hj (Multiset.mem_toFinset.mpr g)),factorial_zero]
      have e : ∏ j ∈ m.toFinset, (m.count j)! =
          m.count a * ∏ j ∈ m.toFinset, ((m.erase a).count j)! := by
        rw [← mul_prod_erase _ _ ha,← mul_prod_erase _ (fun j => ((m.erase a).count j)!) ha,
          ← mul_assoc,Multiset.count_erase_self,Nat.mul_factorial_pred pos.ne']
        congr 1
        apply prod_congr rfl
        intro j hj
        rw [Multiset.count_erase_of_ne (ne_of_mem_erase hj)]
      rw [e,← small,← ih _ card]
      ring
    rw [orders_step m ne,card_biUnion dis,sum_mul]
    simp_rw [card_image_of_injective _ (List.cons_injective)]
    rw [sum_congr rfl each,← mul_sum,Multiset.toFinset_sum_count_eq,h,factorial_succ,Nat.mul_comm]

lemma orders_weight (m : Multiset ℕ) : (orders m).card = weight m := by
  have h := orders_count m
  exact Nat.eq_div_of_mul_eq_left (prod_ne_zero_iff.mpr fun _ _ => (factorial_pos _).ne') h

/-- The partition of the composition with cuts S. -/
def rows (S : Finset (Fin (n-1))) : n.Partition := Nat.Partition.ofComposition n (comp S)

lemma rows_parts (S : Finset (Fin (n-1))) : (rows S).parts = sizes (lift S) := (sizes_lift S).symm

/-- Mathlib's bijection between sets of cuts and compositions. -/
def masks (n : ℕ) : Finset (Fin (n-1)) ≃ Composition n :=
  (compositionAsSetEquiv n).symm.trans (compositionEquiv n).symm

theorem rows_count (p : n.Partition) :
    (univ.filter fun S : Finset (Fin (n-1)) => rows S = p).card = weight p.parts := by
  rw [← orders_weight]
  refine card_bij (fun S _ => (masks n S).blocks) ?_ ?_ ?_
  · intro S hS
    rw [mem_orders]
    exact congrArg Nat.Partition.parts (mem_filter.mp hS).2
  · intro S _ T _ e
    exact (masks n).injective (Composition.ext e)
  · intro l hl
    rw [mem_orders] at hl
    let c : Composition n := ⟨l,fun {i} hi => p.parts_pos (by rw [← hl]; exact hi),by
      rw [← Multiset.sum_coe,hl,p.parts_sum]⟩
    have e : masks n ((masks n).symm c) = c := (masks n).apply_symm_apply c
    refine ⟨(masks n).symm c,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [e]⟩
    apply Nat.Partition.ext
    change ((masks n ((masks n).symm c)).blocks : Multiset ℕ) = p.parts
    rw [e]
    exact hl

lemma rows_sum (f : n.Partition → ℕ) :
    ∑ S : Finset (Fin (n-1)), f (rows S) = ∑ p : n.Partition, weight p.parts * f p := by
  rw [← sum_fiberwise univ (fun S : Finset (Fin (n-1)) => rows S)]
  apply sum_congr rfl
  intro p _
  rw [sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2],sum_const,rows_count,smul_eq_mul]

/-- Dominance order: every prefix sum of p is at most that of q. -/
def Below (p q : n.Partition) : Prop := ∀ k, top k p.parts ≤ top k q.parts

lemma dominates_rows (S T : Finset (Fin (n-1))) :
    Dominates (lift T)ᶜ (lift S) ↔ Below (rows S) (rows T).conjugate := by
  rw [dominates_top,compl_compl]
  simp only [Below,top_conjugate,rows_parts]

lemma lift_injective : Function.Injective (lift (n := n)) := map_injective _

lemma board_lift : (board n).powerset = univ.map ⟨lift,lift_injective⟩ := by
  ext D
  simp only [mem_powerset,mem_map,mem_univ,true_and,Function.Embedding.coeFn_mk]
  constructor
  · intro h
    refine ⟨univ.filter fun j => Fin.castLE (Nat.sub_le n 1) j ∈ D,?_⟩
    ext i
    rw [mem_lift]
    constructor
    · rintro ⟨j,hj,e⟩
      have : Fin.castLE (Nat.sub_le n 1) j = i := Fin.ext e
      exact this ▸ (mem_filter.mp hj).2
    · intro hi
      have := (mem_filter.mp (h hi)).2
      exact ⟨⟨i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · rintro ⟨S,rfl⟩ i hi
    obtain ⟨j,_,e⟩ := (mem_lift S i).mp hi
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩

open scoped Classical in
/-- Equation (4). -/
theorem grouped (n : ℕ) (hn : 0 < n) :
    (realized n).card + 2 * ∑ X : n.Partition, ∑ Y : n.Partition,
      (if Below X Y.conjugate then 0 else weight X.parts * weight Y.parts) = 4^(n-1) := by
  rw [← enumeration n hn]
  congr 2
  have each (T : Finset (Fin (n-1))) : (bad (lift T)).card =
      ∑ S : Finset (Fin (n-1)), if Below (rows S) (rows T).conjugate then 0 else 1 := by
    unfold bad
    rw [board_lift,filter_map,card_map,card_filter]
    apply sum_congr rfl
    intro S _
    simp only [Function.comp,Function.Embedding.coeFn_mk,dominates_rows,ite_not]
  unfold deficit
  rw [board_lift,sum_map]
  simp only [Function.Embedding.coeFn_mk,each]
  rw [sum_congr rfl fun T _ => rows_sum fun X => if Below X (rows T).conjugate then 0 else 1,
    rows_sum fun Y => ∑ X : n.Partition, weight X.parts * if Below X Y.conjugate then 0 else 1]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  split_ifs <;> ring

end JointDescents
