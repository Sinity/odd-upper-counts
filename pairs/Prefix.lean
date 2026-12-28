import Runs
import Mathlib.Data.Finset.Lattice.Fold

namespace JointDescents
open Finset
variable {n : ℕ}

def labels (S : Finset (Fin n)) := univ.image (label S)

lemma represented (S : Finset (Fin n)) (i : Fin n) : label S i ∈ (starts S).image (label S) := by
  by_cases h : i ∈ starts S
  · exact mem_image_of_mem _ h
  simp only [starts,mem_filter,mem_univ,true_and] at h
  push Not at h
  obtain ⟨j,hj,out⟩ := h
  have eq : label S i = label S j := by
    ext x
    simp only [label,mem_filter]
    constructor
    · rintro ⟨hx,hxi⟩
      have ne : x ≠ j := by rintro rfl; contradiction
      exact ⟨hx,by omega⟩
    · rintro ⟨hx,hxj⟩
      exact ⟨hx,by omega⟩
  rw [eq]
  exact represented S j
termination_by i.val
decreasing_by omega

lemma label_count (S : Finset (Fin n)) : (labels S).card = (starts S).card := by
  have h : labels S = (starts S).image (label S) := by
    refine Subset.antisymm ?_ (image_mono (label S) (subset_univ _))
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact represented S i
  rw [h,card_image_of_injOn (starts_injective S)]

lemma label_positive (S : Finset (Fin n)) (hn : 0 < n) : 1 ≤ (labels S).card :=
  card_pos.mpr ⟨_,mem_image_of_mem (label S) (mem_univ (⟨0,hn⟩ : Fin n))⟩

/-- Prefix of the decreasing rearrangement, maximized over at most j runs. -/
def largest (T : Finset (Fin n)) (j : ℕ) :=
  ((labels T).powerset.filter fun U => U.card ≤ j).sup (mass T)

/-- Prefix of the conjugate partition. -/
def conjugate (D : Finset (Fin n)) (j : ℕ) :=
  ∑ z ∈ labels D, min j (univ.filter fun i => label D i = z).card

lemma conjugate_mono (D : Finset (Fin n)) {i j : ℕ} (h : i ≤ j) :
    conjugate D i ≤ conjugate D j :=
  sum_le_sum fun _ _ => min_le_min h le_rfl

lemma conjugate_concave (D : Finset (Fin n)) : Concave (conjugate D) := by
  intro j
  unfold conjugate
  rw [← sum_add_distrib,Nat.two_mul,← sum_add_distrib]
  exact sum_le_sum fun _ _ => by omega

lemma conjugate_width (D : Finset (Fin n)) : conjugate D 1 = (labels D).card := by
  have h (z) (hz : z ∈ labels D) : min 1 (univ.filter fun i => label D i = z).card = 1 := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp hz
    exact min_eq_left (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩)
  unfold conjugate
  rw [sum_congr rfl h]
  simp

lemma largest_cap (T : Finset (Fin n)) (j : ℕ) : largest T j ≤ n := by
  apply Finset.sup_le
  intro U _
  simpa [mass] using card_le_univ (univ.filter fun i => label T i ∈ U)

lemma largest_full (T : Finset (Fin n)) (j : ℕ) (h : (labels T).card ≤ j) :
    largest T j = n := by
  apply le_antisymm (largest_cap T j)
  have e : mass T (labels T) = n := by
    unfold mass labels
    rw [filter_true_of_mem (fun i hi => mem_image_of_mem _ hi),card_univ,Fintype.card_fin]
  exact e.symm.le.trans (le_sup (mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),h⟩))

lemma largest_hook (T : Finset (Fin n)) (j : ℕ) : largest T j ≤ n - (labels T).card + j := by
  apply Finset.sup_le
  intro U h
  have hu : U.card ≤ j := (mem_filter.mp h).2
  have := mass_bound T U
  rw [label_count]
  omega

lemma prefixes {S T : Finset (Fin n)} (h : Dominates S T) (j : ℕ) :
    largest T j ≤ conjugate Sᶜ j := by
  apply Finset.sup_le
  intro U hu
  exact (h U).trans (conjugate_mono Sᶜ (mem_filter.mp hu).2)

/-- The shape conclusion for actual cuts. The orientation condition says
that the numbers of increasing runs of the inverse and decreasing runs of
the permutation sum to at most n+1. -/
theorem common (S T : Finset (Fin n)) (hn : 0 < n)
    (orient : (labels T).card + (labels Sᶜ).card ≤ n+1) (h : Dominates S T) :
    let a := (labels T).card
    let L := meet n a (conjugate Sᶜ)
    L 0 = 0 ∧ L 1 = (labels Sᶜ).card ∧ (∀ j, L j ≤ L (j+1)) ∧ Concave L ∧
    (∀ j, largest T j ≤ L j ∧ L j ≤ conjugate Sᶜ j) ∧ (∀ j, L j = n ↔ a ≤ j) ∧
    (∀ j, L (j+2) - L (j+1) ≤ L (j+1) - L j) :=
  shape (label_positive T hn) (label_positive Sᶜ hn) orient
    (by simp [conjugate]) (conjugate_width Sᶜ) (fun _ => conjugate_mono Sᶜ (by omega))
    (conjugate_concave Sᶜ) (prefixes h) (largest_hook T) (largest_cap T) (largest_full T)

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def gaps (S : Finset (Fin n)) := S.filter fun i => i.val + 1 < n

theorem label_card (S : Finset (Fin n)) (hn : 0 < n) :
    (labels S).card = (gaps S).card + 1 := by
  let z : Fin n := ⟨0,hn⟩
  have hz : z ∈ starts S := by simp [z,starts]
  let next (i : Fin n) (hi : i ∈ gaps S) : Fin n := ⟨i.val + 1,(mem_filter.mp hi).2⟩
  have e : (gaps S).card = ((starts S).erase z).card := by
    refine card_bij next ?_ ?_ ?_
    · intro i hi
      refine mem_erase.mpr ⟨by simp [next,z],mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro j hj
      change j.val + 1 = i.val + 1 at hj
      have eq : j = i := by omega
      exact eq.symm ▸ (mem_filter.mp hi).1
    · intro i hi j hj eq
      have h := congrArg Fin.val eq
      change i.val + 1 = j.val + 1 at h
      omega
    · intro j hj
      obtain ⟨ne,s⟩ := mem_erase.mp hj
      have h0 : z.val = 0 := rfl
      let i : Fin n := ⟨j.val-1,by omega⟩
      have eq : i.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
      exact ⟨i,mem_filter.mpr ⟨(mem_filter.mp s).2 i eq,by omega⟩,Fin.ext eq⟩
  rw [label_count,e,card_erase_of_mem hz]
  have := card_pos.mpr ⟨z,hz⟩
  omega

lemma gaps_total (S : Finset (Fin n)) (hn : 0 < n) :
    (gaps S).card + (gaps Sᶜ).card + 1 = n := by
  let last : Fin n := ⟨n-1,by omega⟩
  have join : gaps S ∪ gaps Sᶜ = univ.erase last := by
    ext i
    have e : last.val = n-1 := rfl
    simp only [gaps,mem_union,mem_filter,mem_compl,mem_erase,mem_univ,and_true]
    by_cases h : i ∈ S <;> simp only [h,not_true_eq_false,not_false_eq_true,
      true_and,false_and,false_or,or_false] <;> omega
  have dis : Disjoint (gaps S) (gaps Sᶜ) := by
    exact disjoint_left.mpr fun _ h g => (mem_compl.mp (mem_filter.mp g).1) (mem_filter.mp h).1
  rw [← card_union_of_disjoint dis,join,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem oriented (S T : Finset (Fin n)) (hn : 0 < n) :
    (labels T).card + (labels Sᶜ).card ≤ n+1 ↔ (gaps T).card ≤ (gaps S).card := by
  rw [label_card _ hn,label_card _ hn]
  have := gaps_total S hn
  omega

end JointDescents
