import Partitions
import Mathlib.Data.List.GetD

/-! Conjecture 5.1 as printed: a pair occurs iff two dominance intervals meet. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- A run of S and a run of its complement share at most one position. -/
lemma dominates_self (S : Finset (Fin n)) : Dominates S S := by
  intro U
  rw [card_eq_sum_card_fiberwise (f := label Sᶜ) (t := univ.image (label Sᶜ))
    (fun i _ => mem_image_of_mem _ (mem_univ i))]
  apply sum_le_sum
  intro z _
  refine le_min ?_ (card_le_card (filter_subset_filter _ (subset_univ _)))
  apply card_le_card_of_injOn (label S)
  · intro i hi
    exact (mem_filter.mp (mem_filter.mp hi).1).2
  · have step (i j : Fin n) (a : label Sᶜ i = label Sᶜ j) (b : label S i = label S j) : j ≤ i := by
      by_contra! lt
      exact no_cut Sᶜ a i le_rfl lt (mem_compl.mpr (no_cut S b i le_rfl lt))
    intro i hi j hj e
    have a : label Sᶜ i = label Sᶜ j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact le_antisymm (step j i a.symm e.symm) (step i j a e)

/-- The last position never counts as a cut, so complements agree. -/
lemma label_rest (S : Finset (Fin (n-1))) : label (lift S)ᶜ = label (lift Sᶜ) := by
  funext i
  ext t
  simp only [label,mem_filter,mem_compl]
  refine and_congr_left fun lt => ?_
  let j : Fin (n-1) := ⟨t.val,by omega⟩
  have h (R : Finset (Fin (n-1))) : t ∈ lift R ↔ j ∈ R := by
    rw [mem_lift]
    constructor
    · rintro ⟨k,hk,e⟩
      have : k = j := Fin.ext e
      exact this ▸ hk
    · intro hj; exact ⟨j,hj,rfl⟩
  rw [h,h,mem_compl]

lemma dominates_columns (S T : Finset (Fin (n-1))) :
    Dominates (lift S) (lift T) ↔ Below (rows T) (rows Sᶜ).conjugate := by
  have e : sizes (lift S)ᶜ = sizes (lift Sᶜ) := by unfold sizes labels; rw [label_rest]
  rw [dominates_top,e]
  simp only [Below,top_conjugate,rows_parts]

lemma take_next (l : List ℕ) (k : ℕ) : (l.take (k+1)).sum = (l.take k).sum + l.getD k 0 := by
  rw [List.take_add_one,List.sum_append,List.getD_eq_getElem?_getD]
  cases l[k]? <;> simp

lemma getD_anti (l : List ℕ) (h : l.Pairwise (· ≥ ·)) (k : ℕ) : l.getD (k+1) 0 ≤ l.getD k 0 := by
  by_cases lt : k+1 < l.length
  · rw [List.getD_eq_getElem _ _ lt,List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp h k (k+1) (by omega) lt (by omega)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

lemma top_concave (m : Multiset ℕ) : Concave fun k => top k m := by
  intro k
  have a := getD_anti _ (Multiset.pairwise_sort m (· ≥ ·)) k
  simp only [top,take_next]
  omega

lemma top_full (p : n.Partition) (k : ℕ) (h : n ≤ k) : top k p.parts = n := by
  have card : p.parts.card ≤ n := by
    have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx => p.parts_pos hx
    simpa [p.parts_sum] using this
  rw [top,List.take_of_length_le (by rw [Multiset.length_sort]; omega),← Multiset.sum_coe,
    Multiset.sort_eq,p.parts_sum]

/-- Zero entries of a decreasing list do not change its prefix sums. -/
lemma filter_take : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ k,
    ((l.filter (· ≠ 0)).take k).sum = (l.take k).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro h k
    obtain ⟨big,rest⟩ := List.pairwise_cons.mp h
    by_cases z : a = 0
    · subst z
      have zero : ∀ b ∈ (0 :: t), b = 0 := by
        intro b hb
        rcases List.mem_cons.mp hb with e|e
        · exact e
        · exact Nat.le_zero.mp (big b e)
      have none : (0 :: t).filter (· ≠ 0) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp [zero b hb]
      rw [none,List.take_nil,List.sum_nil]
      exact (List.sum_eq_zero fun b hb => zero b (List.mem_of_mem_take hb)).symm
    · rw [List.filter_cons_of_pos (by simpa using z)]
      cases k with
      | zero => simp
      | succ k => rw [List.take_succ_cons,List.take_succ_cons,List.sum_cons,List.sum_cons,ih rest k]

/-- A concave function that starts at zero and is n from n on gives a partition. -/
lemma partition_of_concave (L : ℕ → ℕ) (zero : L 0 = 0) (mono : Monotone L)
    (conc : Concave L) (full : ∀ k, n ≤ k → L k = n) :
    ∃ p : n.Partition, ∀ k, top k p.parts = L k := by
  let d (i : ℕ) := L (i+1) - L i
  have anti : Antitone d := antitone_nat_of_succ_le fun i => by
    have a : L i + L (i+1+1) ≤ 2 * L (i+1) := conc i
    have b : L i ≤ L (i+1) := mono (Nat.le_succ i)
    have c : L (i+1) ≤ L (i+1+1) := mono (Nat.le_succ (i+1))
    change L (i+1+1) - L (i+1) ≤ L (i+1) - L i
    omega
  have sums (k : ℕ) : ∑ i ∈ range k, d i = L k := by
    rw [sum_range_tsub mono,zero,Nat.sub_zero]
  let l := (List.range n).map d
  have sorted : l.Pairwise (· ≥ ·) := List.pairwise_le_range.map _ fun _ _ h => anti h
  have total : (l : Multiset ℕ).sum = n := by
    rw [Multiset.sum_coe]
    exact (sums n).trans (full n le_rfl)
  let p := Nat.Partition.ofSums n (l : Multiset ℕ) total
  have parts : p.parts = (l.filter (· ≠ 0) : Multiset ℕ) := by
    simp only [p,Nat.Partition.ofSums,Multiset.filter_coe]
  refine ⟨p,fun k => ?_⟩
  rw [parts,top,sort_sorted _ (sorted.filter _),filter_take l sorted,← List.map_take,
    List.take_range]
  refine (sums (min k n)).trans ?_
  rcases le_total k n with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,full n le_rfl,full k h]

/-- Dominance order has binary meets. -/
lemma meet_exists (p q : n.Partition) :
    ∃ r : n.Partition, ∀ k, top k r.parts = min (top k p.parts) (top k q.parts) := by
  apply partition_of_concave
  · simp [top]
  · exact fun i j h => min_le_min (top_mono _ h) (top_mono _ h)
  · intro k
    have a := top_concave p.parts k
    have b := top_concave q.parts k
    simp only at a b ⊢
    omega
  · intro k h
    rw [top_full p k h,top_full q k h,min_self]

lemma lift_board (R : Finset (Fin (n-1))) : lift R ⊆ board n := by
  intro i hi
  obtain ⟨j,_,e⟩ := (mem_lift R i).mp hi
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

/-- Conjecture 5.1. The lower ends are the sorted lengths of the increasing
runs, the upper ends the conjugates of those of the decreasing runs. -/
theorem intervals (hn : 0 < n) (S T : Finset (Fin (n-1))) :
    (lift S,lift T) ∈ realized n ↔ ∃ p : n.Partition,
      (Below (rows S) p ∧ Below p (rows Sᶜ).conjugate) ∧
      (Below (rows T) p ∧ Below p (rows Tᶜ).conjugate) := by
  rw [real_iff _ _ hn (lift_board S) (lift_board T),dominates_columns,dominates_columns]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨p,hp⟩ := meet_exists (rows Sᶜ).conjugate (rows Tᶜ).conjugate
    have c := (dominates_columns S S).mp (dominates_self _)
    have d := (dominates_columns T T).mp (dominates_self _)
    exact ⟨p,⟨fun k => by rw [hp]; exact le_min (c k) (b k),
      fun k => by rw [hp]; exact min_le_left _ _⟩,
      ⟨fun k => by rw [hp]; exact le_min (a k) (d k),
      fun k => by rw [hp]; exact min_le_right _ _⟩⟩
  · rintro ⟨p,⟨a,b⟩,c,d⟩
    exact ⟨fun k => (c k).trans (b k),fun k => (a k).trans (d k)⟩

/-- The k largest parts exhaust the sum only when there are at most k parts. -/
lemma top_eq (p : n.Partition) (k : ℕ) : top k p.parts = n ↔ p.parts.card ≤ k := by
  constructor
  · intro h
    by_contra! lt
    have all : (p.parts.sort (· ≥ ·)).sum = n := by
      rw [← Multiset.sum_coe,Multiset.sort_eq,p.parts_sum]
    have split := List.sum_take_add_sum_drop (p.parts.sort (· ≥ ·)) k
    have ne : ((p.parts.sort (· ≥ ·)).drop k) ≠ [] := by
      rw [ne_eq,List.drop_eq_nil_iff,Multiset.length_sort]
      omega
    have pos : 0 < ((p.parts.sort (· ≥ ·)).drop k).sum :=
      List.sum_pos _ (fun x hx => p.parts_pos ((Multiset.mem_sort _).mp (List.mem_of_mem_drop hx))) ne
    change top k p.parts + _ = _ at split
    omega
  · intro h
    rw [top,List.take_of_length_le (by rw [Multiset.length_sort]; exact h),← Multiset.sum_coe,
      Multiset.sort_eq,p.parts_sum]

lemma labels_lift (hn : 0 < n) (S : Finset (Fin (n-1))) : (labels (lift S)).card = S.card + 1 := by
  rw [label_card _ hn,valid _ (lift_board S),lift,card_map]

/-- The common shape of section 1, with exactly the forced numbers of rows and columns. -/
theorem common_shape (hn : 0 < n) (S T : Finset (Fin (n-1))) (le : T.card ≤ S.card)
    (h : Below (rows T) (rows Sᶜ).conjugate) :
    ∃ p : n.Partition, Below (rows T) p ∧ Below p (rows Sᶜ).conjugate ∧
      p.parts.card = T.card + 1 ∧ top 1 p.parts = n - S.card := by
  have rest : (labels (lift S)ᶜ).card = n - S.card := by
    have e : labels (lift S)ᶜ = labels (lift Sᶜ) := by unfold labels; rw [label_rest]
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    rw [e,labels_lift hn,card_compl,Fintype.card_fin]
    omega
  have size : S.card ≤ n-1 := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have shape := common (lift S) (lift T) hn
    (by rw [labels_lift hn,rest]; omega) ((dominates_columns S T).mpr h)
  rw [labels_lift hn] at shape
  obtain ⟨zero,one,mono,conc,between,height,_⟩ := shape
  obtain ⟨p,hp⟩ := partition_of_concave (n := n) _ zero (monotone_nat_of_le_succ mono) conc
    fun k hk => (height k).mpr (by omega)
  have e : sizes (lift S)ᶜ = sizes (lift Sᶜ) := by unfold sizes labels; rw [label_rest]
  refine ⟨p,fun k => ?_,fun k => ?_,?_,?_⟩
  · rw [hp,rows_parts,← largest_top]
    exact (between k).1
  · rw [hp,top_conjugate,rows_parts,← e,← conjugate_sizes]
    exact (between k).2
  · apply le_antisymm
    · exact (top_eq p _).mp ((hp _).trans ((height _).mpr le_rfl))
    · exact (height _).mp ((hp _).symm.trans ((top_eq p _).mpr le_rfl))
  · rw [hp,one,rest]

end JointDescents

/-! Formula (3): a failed comparison in terms of the largest parts of both partitions. -/
namespace JointDescents
open Finset
variable {n : ℕ}

lemma top_zero (m : Multiset ℕ) : top 0 m = 0 := by simp [top]

lemma top_all (m : Multiset ℕ) (k : ℕ) (h : m.card ≤ k) : top k m = m.sum := by
  rw [top,List.take_of_length_le (by rw [Multiset.length_sort]; exact h),← Multiset.sum_coe,
    Multiset.sort_eq]

lemma truncated_list (k : ℕ) : ∀ (t : List ℕ) (l : ℕ),
    (t.map (min k)).sum + (t.take l).sum ≤ t.sum + k*l := by
  intro t
  induction t with
  | nil => simp
  | cons a t ih =>
    intro l
    cases l with
    | zero =>
      have := ih 0
      simp only [List.take_zero,List.sum_nil,List.map_cons,List.sum_cons] at this ⊢
      have := min_le_right k a
      omega
    | succ l =>
      have := ih l
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,Nat.mul_succ] at this ⊢
      have := min_le_left k a
      omega

lemma truncated_tight (k : ℕ) : ∀ (t : List ℕ), t.Pairwise (· ≥ ·) → ∃ l ≤ t.length,
    (t.map (min k)).sum + (t.take l).sum = t.sum + k*l := by
  intro t
  induction t with
  | nil => intro _; exact ⟨0,le_rfl,by simp⟩
  | cons a t ih =>
    intro h
    obtain ⟨big,rest⟩ := List.pairwise_cons.mp h
    by_cases le : a ≤ k
    · refine ⟨0,Nat.zero_le _,?_⟩
      have all : (a :: t).map (min k) = a :: t := by
        refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
        rcases List.mem_cons.mp hb with e|e
        · exact min_eq_right (e ▸ le)
        · exact min_eq_right ((big b e).trans le)
      rw [all]
      simp
    · obtain ⟨l,hl,e⟩ := ih rest
      refine ⟨l+1,by simpa using hl,?_⟩
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
      have := min_eq_left (show k ≤ a by omega)
      omega

lemma truncated (m : Multiset ℕ) (k : ℕ) :
    (m.map (min k)).sum = ((m.sort (· ≥ ·)).map (min k)).sum ∧ m.sum = (m.sort (· ≥ ·)).sum := by
  constructor
  · conv_lhs => rw [← Multiset.sort_eq m (· ≥ ·)]
    rw [Multiset.map_coe,Multiset.sum_coe]
  · conv_lhs => rw [← Multiset.sort_eq m (· ≥ ·)]
    rw [Multiset.sum_coe]

/-- Formula (3). -/
theorem failure (X Y : n.Partition) : ¬ Below X Y.conjugate ↔
    ∃ k l, 1 ≤ k ∧ k ≤ X.parts.card ∧ 1 ≤ l ∧ l ≤ Y.parts.card ∧
      n + k*l < top k X.parts + top l Y.parts := by
  have total : (Y.parts.sort (· ≥ ·)).sum = n := by
    rw [← (truncated Y.parts 0).2,Y.parts_sum]
  constructor
  · intro h
    simp only [Below,top_conjugate,not_forall,not_le] at h
    obtain ⟨j,hj⟩ := h
    let k := min j X.parts.card
    have hk : (Y.parts.map (min k)).sum < top k X.parts := by
      rcases le_total j X.parts.card with g|g
      · simpa only [k,min_eq_left g] using hj
      · have a : top k X.parts = top j X.parts := by
          rw [show k = X.parts.card from min_eq_right g,top_all _ _ le_rfl,top_all _ _ g]
        have b : (Y.parts.map (min k)).sum ≤ (Y.parts.map (min j)).sum :=
          Multiset.sum_map_le_sum_map _ _ fun _ _ => min_le_min (min_le_left _ _) le_rfl
        omega
    obtain ⟨l,hl,e⟩ := truncated_tight k _ (Multiset.pairwise_sort Y.parts (· ≥ ·))
    rw [← (truncated Y.parts k).1,total] at e
    rw [Multiset.length_sort] at hl
    change _ + top l Y.parts = _ at e
    refine ⟨k,l,?_,min_le_right _ _,?_,hl,by omega⟩
    · by_contra z
      have : k = 0 := by omega
      rw [this,top_zero] at hk
      omega
    · by_contra z
      have : l = 0 := by omega
      have cap : top k X.parts ≤ n :=
        (top_mono _ (le_max_left k n)).trans (top_full X _ (le_max_right _ _)).le
      rw [this,top_zero,Nat.mul_zero] at e
      omega
  · rintro ⟨k,l,_,_,_,_,h⟩ below
    have a := below k
    rw [top_conjugate,(truncated Y.parts k).1] at a
    have b := truncated_list k (Y.parts.sort (· ≥ ·)) l
    rw [total] at b
    change _ + top l Y.parts ≤ _ at b
    omega

end JointDescents
