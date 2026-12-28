import Shape
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace JointDescents
open Finset
variable {n : ℕ}

/-- A gap is named by the position immediately before it. The last index
has no successor, so is never in the descent set. -/
def drops (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ j : Fin n, j.val = i.val + 1 ∧ w j < w i

/-- Label a run by the set of preceding cuts. Fibres in order are the
parts of the composition. Complementing the cuts creates decreasing runs. -/
def label (S : Finset (Fin n)) (i : Fin n) := S.filter fun t => t < i

lemma no_cut (S : Finset (Fin n)) {i j : Fin n} (eq : label S i = label S j)
    (t : Fin n) (lo : i ≤ t) (hi : t < j) : t ∉ S := by
  intro h
  have g : t ∈ label S j := mem_filter.mpr ⟨h,hi⟩
  rw [← eq] at g
  exact lo.not_gt (mem_filter.mp g).2

lemma along {α : Type} [LinearOrder α] (f : Fin n → α) (i j : Fin n) (ij : i < j)
    (step : ∀ t u : Fin n, i ≤ t → u ≤ j → u.val = t.val + 1 → f t < f u) :
    f i < f j := by
  let k : Fin n := ⟨i.val + 1,by omega⟩
  have ik : i < k := by change i.val < i.val + 1; omega
  have kj : k ≤ j := by change i.val + 1 ≤ j.val; omega
  have h := step i k le_rfl kj rfl
  rcases kj.eq_or_lt with e|e
  · exact e ▸ h
  · exact h.trans (along f k j e (fun t u ht => step t u (ik.le.trans ht)))
termination_by j.val - i.val
decreasing_by omega

lemma rise (w : Equiv.Perm (Fin n)) {i j : Fin n} (ij : i < j)
    (eq : label (drops w) i = label (drops w) j) : w i < w j := by
  apply along w i j ij
  intro t u lo hi adj
  have ne : w t ≠ w u := w.injective.ne (by omega)
  exact lt_of_le_of_ne (le_of_not_gt (fun h => no_cut _ eq t lo (by omega)
    (mem_filter.mpr ⟨mem_univ _,u,adj,h⟩))) ne

lemma fall (w : Equiv.Perm (Fin n)) {i j : Fin n} (ij : i < j)
    (eq : label (drops w)ᶜ i = label (drops w)ᶜ j) : w j < w i := by
  apply along (α := (Fin n)ᵒᵈ) (fun t => OrderDual.toDual (w t)) i j ij
  intro t u lo hi adj
  have hd : t ∈ drops w := by
    by_contra hn
    exact no_cut _ eq t lo (by omega) (mem_compl.mpr hn)
  obtain ⟨s,hs,h⟩ := (mem_filter.mp hd).2
  have : s = u := by omega
  subst s
  exact h

lemma one_cell (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : label (drops w)ᶜ i = label (drops w)ᶜ j)
    (g : label (drops w.symm) (w i) = label (drops w.symm) (w j)) : i = j := by
  rcases lt_trichotomy i j with ij|ij|ij
  · have t := rise w.symm (fall w ij h) g.symm
    simp only [Equiv.symm_apply_apply] at t
    exact (ij.not_gt t).elim
  · exact ij
  · have t := rise w.symm (fall w ij h.symm) g
    simp only [Equiv.symm_apply_apply] at t
    exact (ij.not_gt t).elim

/-- Every selection of increasing inverse runs meets each decreasing
run in at most one entry per selected label. Taking the largest runs
gives the prefix inequalities without needing any sorting convention. -/
def Dominates (S T : Finset (Fin n)) : Prop :=
  ∀ U : Finset (Finset (Fin n)),
    (univ.filter fun v => label T v ∈ U).card ≤
      ∑ z ∈ univ.image (label Sᶜ), min U.card (univ.filter fun i => label Sᶜ i = z).card

theorem necessary (w : Equiv.Perm (Fin n)) : Dominates (drops w) (drops w.symm) := by
  intro U
  let r := label (drops w)ᶜ
  let c := label (drops w.symm)
  let A := univ.filter (fun i => c (w i) ∈ U)
  have lower : (univ.filter fun v => c v ∈ U).card ≤ A.card := by
    apply card_le_card_of_injOn w.symm _ w.symm.injective.injOn
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hv).2⟩
  have parts : (∑ z ∈ univ.image r, (A.filter fun i => r i = z).card) = A.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun i _ => mem_image_of_mem r (mem_univ i)
  apply lower.trans
  rw [← parts]
  refine sum_le_sum fun z _ => le_min ?_ ?_
  · apply card_le_card_of_injOn (fun i => c (w i))
    · exact fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2
    · intro i hi j hj eq
      exact one_cell w ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq
  · exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

lemma crossing {α : Type} [DecidableEq α] (I : Finset α) (Y : α → ℕ) (x k : ℕ) :
    (∑ i ∈ I, min k (Y i)) < x ↔
      ∃ V ⊆ I, (∑ i ∈ I, Y i) + k*V.card < x + ∑ i ∈ V, Y i := by
  let V := I.filter fun i => k < Y i
  have split : (∑ i ∈ I, min k (Y i)) + (∑ i ∈ V, Y i) =
      (∑ i ∈ I, Y i) + k*V.card := by
    have e : k*V.card = ∑ _i ∈ V, k := by simp [Nat.mul_comm]
    rw [e]
    unfold V
    rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  constructor
  · intro h
    exact ⟨V,filter_subset _ _,by omega⟩
  · rintro ⟨W,hw,h⟩
    have e : k*W.card = ∑ _i ∈ W, k := by simp [Nat.mul_comm]
    have g : (∑ i ∈ I, min k (Y i)) + (∑ i ∈ W, Y i) ≤ (∑ i ∈ I, Y i) + k*W.card := by
      have f : I.filter (· ∈ W) = W := by
        ext i
        exact ⟨fun h => (mem_filter.mp h).2,fun hi => mem_filter.mpr ⟨hw hi,hi⟩⟩
      rw [e,← f,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum fun i _ => by split <;> omega
    omega

def mass (S : Finset (Fin n)) (U : Finset (Finset (Fin n))) : ℕ :=
  (univ.filter fun i => label S i ∈ U).card

lemma by_runs (S : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    ∑ z ∈ U, (univ.filter fun i => label S i = z).card = mass S U :=
  sum_card_fiberwise_eq_card_filter _ _ _

/-- Symmetric cut form of the failure criterion (equation 3), with runs
chosen as subsets. Taking the largest parts maximizes the two masses. -/
theorem witness (S T : Finset (Fin n)) :
    ¬ Dominates S T ↔ ∃ U V : Finset (Finset (Fin n)),
      V ⊆ univ.image (label Sᶜ) ∧ n + U.card*V.card < mass T U + mass Sᶜ V := by
  unfold Dominates
  rw [not_forall]
  apply exists_congr
  intro U
  rw [not_le,crossing,by_runs]
  have total : mass Sᶜ (univ.image (label Sᶜ)) = n := by
    unfold mass
    rw [filter_true_of_mem (fun i hi => mem_image_of_mem _ hi),card_univ,Fintype.card_fin]
  rw [total]
  simp only [by_runs,mass]
end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def starts (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∀ j : Fin n, j.val+1 = i.val → j ∈ S

lemma starts_many (S : Finset (Fin n)) (hn : 0 < n) :
    n+1 ≤ (starts S).card + (starts Sᶜ).card := by
  have join : starts S ∪ starts Sᶜ = univ := by
    ext i
    simp only [starts,mem_union,mem_filter,mem_univ,true_and,iff_true]
    by_cases h : ∀ j : Fin n, j.val+1 = i.val → j ∈ S
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨j,hj,h⟩ := h
      intro k hk
      have e : k = j := by omega
      exact mem_compl.mpr (e.symm ▸ h)
  have both : 0 < (starts S ∩ starts Sᶜ).card := by
    apply card_pos.mpr
    exact ⟨⟨0,hn⟩,by simp [starts]⟩
  rw [← card_union_add_card_inter,join,card_univ,Fintype.card_fin]
  omega

lemma starts_injective (S : Finset (Fin n)) : Set.InjOn (label S) (starts S) := by
  have sep (i j : Fin n) (ij : i < j) (hj : j ∈ starts S) (eq : label S i = label S j) :
      False := by
    let t : Fin n := ⟨j.val-1,by omega⟩
    have e : t.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
    exact no_cut S eq t (by omega) (by omega) ((mem_filter.mp hj).2 t e)
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact (sep i j h hj eq).elim
  · exact h
  · exact (sep j i h hi eq.symm).elim

lemma mass_bound (S : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    mass S U + (starts S).card ≤ n + U.card := by
  let A := univ.filter fun i => label S i ∈ U
  have sub : (starts S ∩ A).image (label S) ⊆ U := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (mem_inter.mp hi).2).2
  have le := card_le_card sub
  rw [card_image_of_injOn ((starts_injective S).mono (by
    intro i hi; exact (mem_inter.mp hi).1))] at le
  have all := card_le_univ (starts S ∪ A)
  rw [Fintype.card_fin] at all
  have h := card_union_add_card_inter (starts S) A
  change A.card + _ ≤ _
  omega

theorem obstruction_length (S T : Finset (Fin n)) (h : ¬ Dominates S T) :
    (starts T).card + (starts Sᶜ).card ≤ n := by
  obtain ⟨U,V,_,bad⟩ := (witness S T).mp h
  have nonempty (A : Finset (Fin n)) (B : Finset (Finset (Fin n))) : mass A B ≤ n := by
    simpa [mass] using card_le_univ (univ.filter fun i => label A i ∈ B)
  have u : 1 ≤ U.card := by
    by_contra! h
    have e : U = ∅ := card_eq_zero.mp (by omega)
    rw [e] at bad
    have z : mass T ∅ = 0 := by simp [mass]
    rw [z,card_empty,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at bad
    exact bad.not_ge (nonempty _ _)
  have v : 1 ≤ V.card := by
    by_contra! h
    have e : V = ∅ := card_eq_zero.mp (by omega)
    rw [e] at bad
    have z : mass Sᶜ ∅ = 0 := by simp [mass]
    rw [z,card_empty,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at bad
    exact bad.not_ge (nonempty _ _)
  exact (witnessLength u v (mass_bound T U) (mass_bound Sᶜ V) bad).1

theorem disjoint_failures (S T : Finset (Fin n)) (hn : 0 < n) (h : ¬ Dominates S T) :
    Dominates T S := by
  by_contra g
  have a := obstruction_length S T h
  have b := obstruction_length T S g
  have c := starts_many S hn
  have d := starts_many T hn
  omega
end JointDescents
