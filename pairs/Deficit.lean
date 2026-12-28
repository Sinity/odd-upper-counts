import Criterion
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three unnormalized binomial moments used to count long parts.
The tilt by 2⁻¹ per cut accounts for the forced gaps in the other mask. -/
namespace JointDescents
open Finset
variable {α : Type} [DecidableEq α]

noncomputable def tilt (S : Finset α) : ℝ := (1 / 2 : ℝ)^S.card

lemma tilt_insert {a : α} {S : Finset α} (ha : a ∉ S) :
    tilt (insert a S) = tilt S / 2 := by
  rw [tilt,tilt,card_insert_of_notMem ha,pow_succ]
  ring

lemma moments (B : Finset α) :
    (∑ S ∈ B.powerset, tilt S) = (3/2:ℝ)^B.card ∧
    (∑ S ∈ B.powerset, S.card * tilt S) = B.card / 3 * (3/2:ℝ)^B.card ∧
    (∑ S ∈ B.powerset, (S.card:ℝ)^2 * tilt S) =
      ((B.card:ℝ)^2 + 2 * B.card) / 9 * (3/2:ℝ)^B.card := by
  induction B using Finset.induction_on with
  | empty => simp [tilt]
  | @insert a B ha ih =>
    obtain ⟨zero,one,two⟩ := ih
    have no (S) (hs : S ∈ B.powerset) := notMem_mono (mem_powerset.mp hs) ha
    have h0 : (∑ S ∈ B.powerset, tilt (insert a S)) =
        (∑ S ∈ B.powerset, tilt S) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun S hs => tilt_insert (no S hs)
    have h1 : (∑ S ∈ B.powerset, ((insert a S).card:ℝ) * tilt (insert a S)) =
        ((∑ S ∈ B.powerset, S.card * tilt S) + ∑ S ∈ B.powerset, tilt S) / 2 := by
      rw [← sum_add_distrib,sum_div]
      apply sum_congr rfl
      intro S hs
      rw [tilt_insert (no S hs),card_insert_of_notMem (no S hs),Nat.cast_add,Nat.cast_one]
      ring
    have h2 : (∑ S ∈ B.powerset, ((insert a S).card:ℝ)^2 * tilt (insert a S)) =
        ((∑ S ∈ B.powerset, (S.card:ℝ)^2 * tilt S) +
          2 * (∑ S ∈ B.powerset, S.card * tilt S) + ∑ S ∈ B.powerset, tilt S) / 2 := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib,sum_div]
      apply sum_congr rfl
      intro S hs
      rw [tilt_insert (no S hs),card_insert_of_notMem (no S hs),Nat.cast_add,Nat.cast_one]
      ring
    simp only [sum_powerset_insert ha,h2,h1,h0,two,one,zero,card_insert_of_notMem ha,
      Nat.cast_add,Nat.cast_one,pow_succ (3/2:ℝ)]
    exact ⟨by ring,by ring,by ring⟩

/-- Weighting by the length of the forced gap interval makes the total
contribution of each pair at most the number of available gaps. -/
lemma weighted_starts (B : Finset α) :
    (∑ S ∈ B.powerset, ((S.card:ℝ)+1) * ((B.card:ℝ)-S.card-1) * tilt S) =
      (2*(B.card:ℝ)^2 + B.card - 9) / 9 * (3/2:ℝ)^B.card := by
  obtain ⟨zero,one,two⟩ := moments B
  have eq (S : Finset α) :
      ((S.card:ℝ)+1) * ((B.card:ℝ)-S.card-1) * tilt S =
        ((B.card:ℝ)-2)*(S.card * tilt S) + ((B.card:ℝ)-1)*tilt S - (S.card:ℝ)^2*tilt S := by
    ring
  simp_rw [eq]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,two,one,zero]
  ring
end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def extra (B S : Finset (Fin n)) := (starts S ∩ B) \ S
def cost (B S : Finset (Fin n)) := S.card + (extra B S).card

lemma charge (B S : Finset (Fin n)) (hn : 0 < n) (hb : ∀ i ∈ B, i.val+1 < n)
    (hs : S ⊆ B) : cost B S + 1 ≤ conjugate S 2 := by
  let V := (extra B S).image (label S)
  have incl : V ⊆ labels S := image_mono _ (subset_univ _)
  have size : V.card = (extra B S).card := card_image_of_injOn ((starts_injective S).mono
    (by intro i h; exact (mem_inter.mp (mem_sdiff.mp h).1).1))
  have g : gaps S = S := filter_true_of_mem (fun i hi => hb i (hs hi))
  have tot : cost B S + 1 = ∑ z ∈ labels S, (1 + if z ∈ V then 1 else 0 : ℕ) := by
    have e : (labels S).filter (· ∈ V) = V :=
      Subset.antisymm (fun _ h => (mem_filter.mp h).2)
        (fun _ h => mem_filter.mpr ⟨incl h,h⟩)
    rw [sum_add_distrib,← sum_filter,e]
    simp only [sum_const,smul_eq_mul,Nat.mul_one,size,label_card S hn,g,cost]
    omega
  rw [tot]
  apply sum_le_sum
  intro z hz
  split
  next h =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨wherei,out⟩ := mem_sdiff.mp hi
    let j : Fin n := ⟨i.val+1,hb i (mem_inter.mp wherei).2⟩
    have ej : j.val = i.val+1 := rfl
    have eq : label S j = label S i := by
      ext t
      simp only [label,mem_filter]
      by_cases e : t = i
      · subst t; simp [out]
      · exact and_congr Iff.rfl (by omega)
    have sub : ({i,j} : Finset (Fin n)) ⊆ univ.filter (fun t => label S t = label S i) := by
      simp [insert_subset_iff,eq]
    exact le_min le_rfl ((card_pair_eq_two_iff.mpr (show i ≠ j by omega)).symm.le.trans
      (card_le_card sub))
  next =>
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact le_min (by decide) (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

noncomputable def light (B S : Finset (Fin n)) := (1/2:ℝ)^(cost B S)

lemma light_le (B S D T : Finset (Fin n)) (r : ℕ)
    (le : cost B S + r ≤ cost D T) : light D T ≤ light B S * (1/2:ℝ)^r := by
  unfold light
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) le

lemma pair_charge (B : Finset (Fin n)) (x y : Fin n) (adj : y.val = x.val+1)
    (hx : x ∉ B) (hy : y ∉ B) :
    let D := insert y (insert x B)
    (∑ T ∈ D.powerset, light D T) ≤ 2 * ∑ S ∈ B.powerset, light B S := by
  intro D
  have yx : y ≠ x := by omega
  have yn : y ∉ insert x B := by simp [yx,hy]
  have e : D.powerset = (insert y (insert x B)).powerset := rfl
  rw [e,sum_powerset_insert yn,sum_powerset_insert hx,sum_powerset_insert hx,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro S hs
  have sb := mem_powerset.mp hs
  have xs := notMem_mono sb hx
  have ys := notMem_mono sb hy
  have keep (T : Finset (Fin n)) (inc : S ⊆ T) (back : ∀ i ∈ B, i ∈ T → i ∈ S) :
      extra B S ⊆ extra D T := by
    intro i hi
    obtain ⟨h,ho⟩ := mem_sdiff.mp hi
    obtain ⟨start,mem⟩ := mem_inter.mp h
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_,mem_insert_of_mem (mem_insert_of_mem mem)⟩,
      fun t => ho (back i mem t)⟩
    exact mem_filter.mpr ⟨mem_univ _,fun j hj => inc ((mem_filter.mp start).2 j hj)⟩
  have e0 := keep S Subset.rfl (fun _ _ h => h)
  have ex := keep (insert x S) (subset_insert _ _) (by
    intro i hi h
    exact (mem_insert.mp h).resolve_left (fun eq => hx (eq ▸ hi)))
  have ey := keep (insert y S) (subset_insert _ _) (by
    intro i hi h
    exact (mem_insert.mp h).resolve_left (fun eq => hy (eq ▸ hi)))
  have eb := keep (insert y (insert x S)) ((subset_insert x S).trans (subset_insert _ _)) (by
    intro i hi h
    exact (mem_insert.mp ((mem_insert.mp h).resolve_left (fun eq => hy (eq ▸ hi)))).resolve_left
      (fun eq => hx (eq ▸ hi)))
  have strict : (extra B S).card < (extra D (insert x S)).card := by
    apply card_lt_card
    refine ⟨ex,fun sub => hy (mem_inter.mp (mem_sdiff.mp (sub ?_)).1).2⟩
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_,mem_insert_self _ _⟩,by simp [yx,ys]⟩
    exact mem_filter.mpr ⟨mem_univ _,fun j hj => mem_insert.mpr (Or.inl (by omega))⟩
  have a := light_le B S D S 0 (by unfold cost; have := card_le_card e0; omega)
  have b := light_le B S D (insert x S) 2 (by
    unfold cost; rw [card_insert_of_notMem xs]; omega)
  have c := light_le B S D (insert y S) 1 (by
    unfold cost; rw [card_insert_of_notMem ys]; have := card_le_card ey; omega)
  have d := light_le B S D (insert y (insert x S)) 2 (by
    unfold cost
    rw [card_insert_of_notMem (by simp [yx,ys]),card_insert_of_notMem xs]
    have := card_le_card eb
    omega)
  linarith

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def firstGaps (n k : ℕ) := univ.filter fun i : Fin n => i.val < k

lemma advance (k : ℕ) (hk : k < n) :
    firstGaps n (k+1) = insert ⟨k,hk⟩ (firstGaps n k) := by
  ext i
  simp only [firstGaps,mem_insert,mem_filter,mem_univ,true_and]
  have e : (⟨k,hk⟩ : Fin n).val = k := rfl
  omega

lemma pair_decay (k : ℕ) (hk : k ≤ n) :
    (∑ S ∈ (firstGaps n k).powerset, light (firstGaps n k) S) ≤ 2 * (10/7:ℝ)^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [firstGaps,light,cost,extra]
  | one =>
    have le : (∑ S ∈ (firstGaps n 1).powerset, light (firstGaps n 1) S) ≤
        ∑ _S ∈ (firstGaps n 1).powerset, (1:ℝ) :=
      sum_le_sum fun _ _ => by unfold light; exact pow_le_one₀ (by norm_num) (by norm_num)
    have e : (firstGaps n 1).card = 1 := by rw [advance 0 hk]; simp [firstGaps]
    rw [sum_const,nsmul_eq_mul,card_powerset,e] at le
    norm_num at le ⊢
    linarith
  | more k ih _ =>
    let x : Fin n := ⟨k,by omega⟩
    let y : Fin n := ⟨k+1,hk⟩
    have h := pair_charge (firstGaps n k) x y rfl (by simp [x,firstGaps])
      (by simp [y,firstGaps])
    rw [advance (k+1) hk,advance k (by omega)]
    apply h.trans
    have := ih (by omega)
    rw [pow_add]
    linarith [show (0:ℝ) ≤ (10/7:ℝ)^k by positivity]

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def board (n : ℕ) := univ.filter fun i : Fin n => i.val+1 < n
lemma board_card (n : ℕ) : (board n).card = n-1 := by
  have e : board n = univ.filter fun i : Fin n => i.val < n-1 := by
    ext i
    simp only [board,mem_filter,mem_univ,true_and]
    omega
  rw [e,layer_count _ (by omega)]

lemma equal_between (S : Finset (Fin n)) {i j : Fin n} (ij : i ≤ j)
    (h : ∀ t : Fin n, i ≤ t → t < j → t ∉ S) : label S i = label S j := by
  ext t
  simp only [label,mem_filter]
  exact ⟨fun g => ⟨g.1,g.2.trans_le ij⟩,
    fun g => ⟨g.1,lt_of_not_ge (fun e => h t e g.2 g.1)⟩⟩

def strips {k : ℕ} (p : Fin k → Fin n × Fin n) :=
  univ.biUnion fun i => Ico (p i).1 (p i).2

lemma strip_board {k : ℕ} (p : Fin k → Fin n × Fin n) : strips p ⊆ board n := by
  intro t ht
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
  have := (mem_Ico.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

lemma strips_of_mass (S : Finset (Fin n)) (U : Finset (Finset (Fin n))) (sub : U ⊆ labels S) :
    ∃ p : Fin U.card → Fin n × Fin n,
      Disjoint (strips p) S ∧ mass S U ≤ (strips p).card + U.card := by
  let fibre (z : ↥U) := univ.filter fun i => label S i = z.val
  have nonempty (z : ↥U) : (fibre z).Nonempty := by
    obtain ⟨i,hi,e⟩ := mem_image.mp (sub z.property)
    exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let pair (z : ↥U) := ((fibre z).min' (nonempty z),(fibre z).max' (nonempty z))
  let p := pair ∘ e
  have left (z) : label S (pair z).1 = z.val :=
    (mem_filter.mp (min'_mem (fibre z) (nonempty z))).2
  have right (z) : label S (pair z).2 = z.val :=
    (mem_filter.mp (max'_mem (fibre z) (nonempty z))).2
  refine ⟨p,disjoint_left.mpr ?_,?_⟩
  · intro t ht hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact no_cut S ((left (e i)).trans (right (e i)).symm) t
      (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 hs
  · let ends := univ.image fun i => (p i).2
    have le : ends.card ≤ U.card := card_image_le.trans (by simp)
    refine le_trans (card_le_card (t := strips p ∪ ends) ?_)
      (card_union_le _ _ |>.trans (Nat.add_le_add_left le _))
    intro t ht
    let z : ↥U := ⟨label S t,(mem_filter.mp ht).2⟩
    have hz : t ∈ fibre z := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have lo : (pair z).1 ≤ t := min'_le _ _ hz
    have hi : t ≤ (pair z).2 := le_max' _ _ hz
    obtain ⟨i,ei⟩ := e.surjective z
    rw [← ei] at lo hi
    rcases hi.eq_or_lt with h|h
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_Ico.mpr ⟨lo,h⟩⟩)

def started (B S : Finset (Fin n)) (q : ℕ) :=
  B.filter fun i => i ∈ S ∧ i.val + q < n-1 ∧
    ∀ j ∈ S, i < j → i.val + q < j.val

lemma started_disjoint (S : Finset (Fin n)) (q : ℕ) :
    (started (board n) S q).card * q ≤ n := by
  let A := started (board n) S q
  let w (i : Fin n) := univ.filter fun j : Fin n => i < j ∧ j.val ≤ i.val+q
  have dis : (A : Set (Fin n)).PairwiseDisjoint w := by
    intro i hi j hj ne
    obtain ⟨si,_,gi⟩ := (mem_filter.mp hi).2
    obtain ⟨sj,_,gj⟩ := (mem_filter.mp hj).2
    apply disjoint_left.mpr
    intro t hti htj
    obtain ⟨_,i1,i2⟩ := mem_filter.mp hti
    obtain ⟨_,j1,j2⟩ := mem_filter.mp htj
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := gi j sj lt
      omega
    · have := gj i si lt
      omega
  have len (i) (hi : i ∈ A) : (w i).card = q := by
    have h := (mem_filter.mp hi).2.2.1
    let k : Fin n := ⟨i.val+q,by omega⟩
    have e : w i = Ioc i k := by
      ext t
      simp only [w,mem_filter,mem_univ,true_and,mem_Ioc]
      rfl
    rw [e,Fin.card_Ioc]
    exact Nat.add_sub_cancel_left _ _
  have bound := card_le_univ (A.biUnion w)
  rw [card_biUnion dis, Fintype.card_fin,sum_congr rfl len,sum_const,smul_eq_mul] at bound
  exact bound

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

lemma starts_count (q : ℕ) (i : Fin n) (hi : i.val + q < n-1) :
    ((board n).powerset.filter fun S => i ∈ started (board n) S q).card =
      2^(n-1-(q+1)) := by
  let k : Fin n := ⟨i.val+q,by omega⟩
  have ek : k.val = i.val+q := rfl
  have incl : Icc i k ⊆ board n := by
    intro j hj
    have := (mem_Icc.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have bi : i ∈ board n := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have size : (Icc i k).card = q+1 := by rw [Fin.card_Icc]; omega
  have e : ((board n \ Icc i k).powerset).card = 2^(n-1-(q+1)) := by
    rw [card_powerset,card_sdiff_of_subset incl,board_card,size]
  rw [← e]
  refine card_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨sub,mem⟩ := mem_filter.mp hs
    obtain ⟨_,_,_,out⟩ := mem_filter.mp mem
    apply mem_powerset.mpr
    intro t ht
    obtain ⟨ne,inside⟩ := mem_erase.mp ht
    refine mem_sdiff.mpr ⟨mem_powerset.mp sub inside,?_⟩
    intro w
    obtain ⟨it,tk⟩ := mem_Icc.mp w
    have := out t inside (by omega)
    omega
  · intro T ht
    have sub := mem_powerset.mp ht
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset bi
      (sub.trans sdiff_subset)),mem_filter.mpr ⟨bi,mem_insert_self _ _,hi,?_⟩⟩
    intro t h it
    have out := (mem_sdiff.mp (sub ((mem_insert.mp h).resolve_left it.ne'))).2
    exact lt_of_not_ge (fun le => out (mem_Icc.mpr ⟨it.le,by omega⟩))
  · exact fun S hs => insert_erase ((mem_filter.mp (mem_filter.mp hs).2).2.1)
  · intro T ht
    exact erase_insert (fun h => (mem_sdiff.mp (mem_powerset.mp ht h)).2
      (mem_Icc.mpr ⟨le_rfl,by omega⟩))

lemma all_starts (n q : ℕ) :
    ∑ S ∈ (board n).powerset, (started (board n) S q).card =
      (n-1-q) * 2^(n-1-(q+1)) := by
  let A := univ.filter fun i : Fin n => i.val < n-1-q
  have e (S : Finset (Fin n)) :
      (started (board n) S q).card =
        ∑ i ∈ A, if i ∈ started (board n) S q then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    apply congrArg Finset.card
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
      have := (mem_filter.mp h).2.2.1
      omega⟩,h⟩,fun h => (mem_filter.mp h).2⟩
  simp_rw [e]
  rw [sum_comm]
  have size : A.card = n-1-q := layer_count _ (by omega)
  rw [← size,← Nat.mul_one (2^(n-1-(q+1)))]
  have z : (∑ _i ∈ A, 2^(n-1-(q+1))) = A.card * (2^(n-1-(q+1)) * 1) := by simp
  rw [← z]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
  have := (mem_filter.mp hi).2
  exact starts_count q i (by omega)

lemma start_obstructs (S Y : Finset (Fin n)) (hy : Y ⊆ board n) (i : Fin n)
    (hi : i ∈ started (board n) S (Y.card+1)) : ¬ Dominates Yᶜ S := by
  obtain ⟨_,_,len,out⟩ := mem_filter.mp hi
  let j : Fin n := ⟨i.val+1,by omega⟩
  let k : Fin n := ⟨i.val+1+(Y.card+1),by omega⟩
  have ej : j.val = i.val+1 := rfl
  have ek : k.val = i.val+1+(Y.card+1) := rfl
  have sub : Icc j k ⊆ univ.filter (fun t => label S t ∈ ({label S j} : Finset _)) := by
    intro t ht
    obtain ⟨jt,tk⟩ := mem_Icc.mp ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,mem_singleton.mpr (equal_between S jt ?_).symm⟩
    intro u ju ut hu
    have := out u hu (by omega)
    omega
  intro dom
  have bad := dom {label S j}
  rw [compl_compl,card_singleton] at bad
  have g : gaps Y = Y := filter_true_of_mem (fun t ht => (mem_filter.mp (hy ht)).2)
  have size : conjugate Y 1 = Y.card+1 := by
    rw [conjugate_width,label_card _ (by omega),g]
  have h := (card_le_card sub).trans (bad.trans_eq size)
  rw [Fin.card_Icc] at h
  omega

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

open scoped Classical in
noncomputable def bad (Y : Finset (Fin n)) :=
  (board n).powerset.filter fun S => ¬ Dominates Yᶜ S

noncomputable def deficit (n : ℕ) := ∑ Y ∈ (board n).powerset, (bad Y).card

lemma holds_lower (Y : Finset (Fin n)) (hy : Y ⊆ board n) :
    (n-1-(Y.card+1)) * 2^(n-1-(Y.card+1+1)) * (Y.card+1) ≤ n * (bad Y).card := by
  classical
  rw [← all_starts, sum_mul]
  have support : (∑ S ∈ (board n).powerset, (started (board n) S (Y.card+1)).card *
      (Y.card+1)) = ∑ S ∈ bad Y, (started (board n) S (Y.card+1)).card * (Y.card+1) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro S hs out
    have e : started (board n) S (Y.card+1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i hi => out (mem_filter.mpr ⟨hs,start_obstructs S Y hy i hi⟩)
    simp [e]
  rw [support,Nat.mul_comm]
  exact (sum_le_sum (fun S _ => started_disjoint S (Y.card+1))).trans_eq
    (by simp)

lemma lower_term (Y : Finset (Fin n)) (hy : Y ⊆ board n) :
    2^((board n).card) / 4 *
      (((Y.card:ℝ)+1) * (((board n).card:ℝ)-Y.card-1) * tilt Y) ≤
        (n:ℝ) * (bad Y).card := by
  let m := (board n).card
  by_cases small : m ≤ Y.card + 1
  · have sign : ((board n).card:ℝ) - Y.card - 1 ≤ 0 := by
      have hh : ((board n).card:ℝ) ≤ Y.card + 1 := by exact_mod_cast small
      linarith
    have nonneg : 0 ≤ tilt Y := by unfold tilt; positivity
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) sign)
        nonneg)).trans (by positivity)
  have size : (board n).card = n-1 := board_card _
  have large : Y.card+1+1 ≤ n-1 := by unfold m at small; omega
  have cmp : ((n-1-(Y.card+1):ℕ):ℝ) * (2:ℝ)^(n-1-(Y.card+1+1)) * (Y.card+1) ≤
      (n:ℝ) * (bad Y).card := by exact_mod_cast holds_lower Y hy
  refine le_trans (le_of_eq ?_) cmp
  rw [size,Nat.cast_sub (show Y.card+1 ≤ n-1 by omega),Nat.cast_add,Nat.cast_one]
  have factor : (2:ℝ)^(n-1) = 2^(n-1-(Y.card+1+1)) * 2^Y.card * 4 := by
    calc
      _ = (2:ℝ)^(n-1-(Y.card+1+1)+Y.card+2) := by congr 1; omega
      _ = _ := by rw [pow_add,pow_add]; ring
  rw [factor,tilt,div_pow,one_pow]
  field_simp
  ring

theorem lower_count (n : ℕ) (hn : 6 ≤ n) :
    (n:ℝ) * 3^(n-1) ≤ 36 * deficit n := by
  let B := board n
  have h := sum_le_sum (s := B.powerset)
    (fun Y hY => lower_term Y (mem_powerset.mp hY))
  rw [← mul_sum,← mul_sum,weighted_starts] at h
  have e : (∑ Y ∈ B.powerset, ((bad Y).card:ℝ)) = deficit n := by
    simp [deficit,B]
  rw [e,board_card] at h
  have h6 : (6:ℝ) ≤ n := by exact_mod_cast hn
  have mass : (2:ℝ)^(n-1) * (3/2:ℝ)^(n-1) = 3^(n-1) := by
    rw [← mul_pow]; norm_num
  have poly : (n:ℝ)^2 ≤ 2*((n-1:ℕ):ℝ)^2 + ((n-1:ℕ):ℝ) - 9 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    nlinarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
  calc
    _ = (n:ℝ)^2 * 3^(n-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right poly (show (0:ℝ) ≤ 3^(n-1) by positivity)
    _ ≤ _ := by rw [← mass]; linarith

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def small (X Y : Finset (Fin n)) :=
  ∃ U ⊆ labels X, U.card ≤ Nat.sqrt n ∧ conjugate Y U.card < mass X U

lemma full_mass (X : Finset (Fin n)) : mass X (labels X) = n := by
  unfold mass labels
  rw [filter_true_of_mem (fun i hi => mem_image_of_mem _ hi),card_univ,Fintype.card_fin]

lemma cut_cross (X Y : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    conjugate Y U.card < mass X U ↔
      ∃ V ⊆ labels Y, n + U.card*V.card < mass X U + mass Y V := by
  unfold conjugate
  rw [crossing,by_runs,full_mass]
  simp only [by_runs]

lemma smaller_failure (X Y : Finset (Fin n)) (h : ¬ Dominates Yᶜ X) :
    small X Y ∨ small Y X := by
  unfold Dominates at h
  rw [compl_compl,not_forall] at h
  obtain ⟨W,hw⟩ := h
  let U := W ∩ labels X
  have sub : U ⊆ labels X := inter_subset_right
  have eq : mass X U = mass X W := by
    unfold mass U
    apply congrArg Finset.card
    ext i
    have hi : label X i ∈ labels X := mem_image_of_mem _ (mem_univ i)
    simp [hi]
  have lt : conjugate Y U.card < mass X U := by
    rw [eq]
    exact (conjugate_mono _ (card_le_card inter_subset_left)).trans_lt (not_le.mp hw)
  obtain ⟨V,hV,e⟩ := (cut_cross X Y U).mp lt
  have bound (T : Finset (Fin n)) (P : Finset (Finset (Fin n))) : mass T P ≤ n := by
    unfold mass
    exact (card_filter_le _ _).trans (by simp)
  have size : U.card*V.card < n := by
    have := bound X U
    have := bound Y V
    omega
  by_cases k : U.card ≤ Nat.sqrt n
  · exact Or.inl ⟨U,sub,k,lt⟩
  have l : V.card ≤ Nat.sqrt n := by
    by_contra! hV'
    have h' := Nat.mul_le_mul (show Nat.sqrt n + 1 ≤ U.card by omega)
      (show Nat.sqrt n + 1 ≤ V.card by omega)
    exact (Nat.lt_succ_sqrt n).not_ge (h'.trans size.le)
  exact Or.inr ⟨V,hV,l,(cut_cross Y X V).mpr ⟨U,sub,by rwa [Nat.mul_comm,Nat.add_comm (mass Y V)]⟩⟩

lemma pad {k l : ℕ} (p : Fin k → Fin n × Fin n) (le : k ≤ l) (hn : 0 < n) :
    ∃ r : Fin l → Fin n × Fin n, strips r = strips p := by
  let z : Fin n := ⟨0,hn⟩
  let r (i : Fin l) := if h : i.val < k then p ⟨i.val,h⟩ else (z,z)
  refine ⟨r,?_⟩
  ext j
  simp only [strips,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i.val < k
    · exact ⟨⟨i.val,h⟩,by simpa only [r,dif_pos h] using hi⟩
    · simp [r,h] at hi
  · rintro ⟨i,hi⟩
    exact ⟨⟨i.val,i.isLt.trans_le le⟩,by simpa only [r,dif_pos i.isLt] using hi⟩

def window (i : Fin n) (q : ℕ) :=
  (board n).filter fun j => i ≤ j ∧ j.val < i.val + q

def avoid (n q : ℕ) (D : Finset (Fin n)) :=
  if q ≤ D.card then (board n \ D).powerset else ∅

def shortList (Y : Finset (Fin n)) :=
  univ.biUnion fun i : Fin n => avoid n (Y.card+1) (window i (Y.card+1))

def longList (Y : Finset (Fin n)) :=
  univ.biUnion fun p : Fin (Nat.sqrt n) → Fin n × Fin n =>
    avoid n (cost (board n) Y - Nat.sqrt n) (strips p)

lemma cover (X Y : Finset (Fin n)) (hn : 0 < n) (hx : X ⊆ board n) (hy : Y ⊆ board n)
    (h : small X Y) : X ∈ shortList Y ∪ longList Y := by
  obtain ⟨U,sub,le,lt⟩ := h
  obtain ⟨p,dis,size⟩ := strips_of_mass X U sub
  by_cases one : U.card ≤ 1
  · have eq : U.card = 1 := by
      by_contra! ne
      have empty := card_eq_zero.mp (show U.card = 0 by omega)
      simp [empty,mass] at lt
    have g : gaps Y = Y := filter_true_of_mem (fun i hi => (mem_filter.mp (hy hi)).2)
    rw [eq,conjugate_width,label_card Y hn,g] at lt
    let j : Fin U.card := ⟨0,by omega⟩
    have single : strips p = Ico (p j).1 (p j).2 := by
      ext t
      simp only [strips,mem_biUnion,mem_univ,true_and]
      exact ⟨fun ⟨i,hi⟩ => (show i = j by omega) ▸ hi,fun hi => ⟨j,hi⟩⟩
    rw [single,Fin.card_Ico] at size
    let i := (p j).1
    let t : Fin n := ⟨i.val+ (Y.card+1),by dsimp [i]; omega⟩
    have et : t.val = i.val+(Y.card+1) := rfl
    have e : window i (Y.card+1) = Ico i t := by
      ext u
      simp only [window,board,mem_filter,mem_univ,true_and,mem_Ico]
      omega
    apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    have card : (window i (Y.card+1)).card = Y.card+1 := by rw [e,Fin.card_Ico]; omega
    rw [avoid,if_pos card.ge,e]
    refine mem_powerset.mpr (fun u hu => mem_sdiff.mpr ⟨hx hu,fun ht => ?_⟩)
    apply disjoint_left.mp dis _ hu
    rw [single]
    obtain ⟨lo,hi⟩ := mem_Ico.mp ht
    exact mem_Ico.mpr ⟨lo,by dsimp [i] at et; omega⟩
  · have big := (charge (board n) Y hn (fun i hi => (mem_filter.mp hi).2) hy).trans
      (conjugate_mono Y (show 2 ≤ U.card by omega))
    obtain ⟨r,eq⟩ := pad p le hn
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨r,mem_univ _,?_⟩
    rw [eq,avoid,if_pos (by omega)]
    exact mem_powerset.mpr (fun u hu => mem_sdiff.mpr ⟨hx hu,disjoint_right.mp dis hu⟩)

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

lemma avoid_count (q r : ℕ) (D : Finset (Fin n)) (sub : D ⊆ board n) :
    ((avoid n (q-r) D).card:ℝ) ≤ (2:ℝ)^((board n).card) * 2^r * (1/2:ℝ)^q := by
  unfold avoid
  split
  next h =>
    rw [card_powerset,card_sdiff_of_subset sub,Nat.cast_pow,Nat.cast_ofNat,
        div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity),← pow_add,← pow_add]
    have := card_le_card sub
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  next => simp only [card_empty,Nat.cast_zero]; positivity

lemma counted_union {ι : Type} [Fintype ι] {α : Type} [DecidableEq α] (f : ι → Finset α)
    (u : ℝ) (h : ∀ i, ((f i).card:ℝ) ≤ u) :
    ((univ.biUnion f).card:ℝ) ≤ (Fintype.card ι:ℝ) * u := by
  calc
    _ ≤ ((∑ i, (f i).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ i, ((f i).card:ℝ) := by simp
    _ ≤ ∑ _i : ι, u := sum_le_sum fun i _ => h i
    _ = _ := by simp

lemma count_short (Y : Finset (Fin n)) :
    ((shortList Y).card:ℝ) ≤ (n:ℝ) * (2:ℝ)^(n-1) * tilt Y := by
  have e : (n:ℝ) * 2^(n-1) * tilt Y =
      (Fintype.card (Fin n):ℝ) * (2^((board n).card) * tilt Y) := by simp [board_card,mul_assoc]
  rw [e]
  apply counted_union
  intro i
  have h := avoid_count (Y.card+1) 0 (window i (Y.card+1)) (filter_subset _ _)
  simp only [Nat.sub_zero,pow_zero,mul_one,pow_succ] at h
  unfold tilt
  linarith [show (0:ℝ) ≤ 2^((board n).card) * (1/2:ℝ)^Y.card by positivity]

lemma count_long (Y : Finset (Fin n)) :
    ((longList Y).card:ℝ) ≤ ((n:ℝ)^2*2)^(Nat.sqrt n) * 2^(n-1) * light (board n) Y := by
  let I := Fin (Nat.sqrt n) → Fin n × Fin n
  have e : ((n:ℝ)^2*2)^(Nat.sqrt n) * 2^(n-1) * light (board n) Y =
      (Fintype.card I:ℝ) * ((2:ℝ)^((board n).card) * 2^(Nat.sqrt n) * light (board n) Y) := by
    simp only [I,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,
      board_card,mul_pow,← pow_two]
    ring
  rw [e]
  apply counted_union
  intro p
  exact avoid_count _ _ _ (strip_board p)

def candidates (Y : Finset (Fin n)) := shortList Y ∪ longList Y

lemma cover_deficit (n : ℕ) (hn : 0 < n) :
    deficit n ≤ 2 * ∑ Y ∈ (board n).powerset, (candidates Y).card := by
  classical
  let A := (board n).powerset
  have each (Y) (hy : Y ∈ A) :
      (bad Y).card ≤ (candidates Y).card + ∑ X ∈ A, if Y ∈ candidates X then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro X hx
    obtain ⟨sub,fail⟩ := mem_filter.mp hx
    rcases smaller_failure X Y fail with h|h
    · exact mem_union_left _ (cover X Y hn (mem_powerset.mp sub) (mem_powerset.mp hy) h)
    · exact mem_union_right _ (mem_filter.mpr ⟨sub,
        cover Y X hn (mem_powerset.mp hy) (mem_powerset.mp sub) h⟩)
  apply (sum_le_sum each).trans
  rw [sum_add_distrib, sum_comm,two_mul]
  apply Nat.add_le_add le_rfl
  apply sum_le_sum
  intro X _
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
  exact card_le_card fun _ h => (mem_filter.mp h).2

lemma upper_count (n : ℕ) (hn : 0 < n) :
    (deficit n : ℝ) ≤ 2 * ((n:ℝ) * 3^(n-1) +
      ((n:ℝ)^2*2)^(Nat.sqrt n) * 2^(n-1) * (2 * (10/7:ℝ)^(n-1))) := by
  let B := board n
  have e : B = firstGaps n (n-1) := by
    ext i
    simp only [B,board,firstGaps,mem_filter,mem_univ,true_and]
    omega
  have decay : (∑ Y ∈ B.powerset, light B Y) ≤ 2 * (10/7:ℝ)^(n-1) := by
    rw [e]
    exact pair_decay _ (by omega)
  have each (Y : Finset (Fin n)) :
      ((candidates Y).card:ℝ) ≤ n * (2:ℝ)^(n-1) * tilt Y +
        ((n:ℝ)^2*2)^(Nat.sqrt n) * 2^(n-1) * light B Y := by
    refine le_trans ?_ (add_le_add (count_short Y) (count_long Y))
    exact_mod_cast card_union_le (shortList Y) (longList Y)
  have cap : (deficit n:ℝ) ≤ 2 * ∑ Y ∈ B.powerset, ((candidates Y).card:ℝ) := by
    exact_mod_cast cover_deficit n hn
  refine cap.trans (mul_le_mul_of_nonneg_left ((sum_le_sum (fun i _ => each i)).trans ?_)
    (by norm_num))
  rw [sum_add_distrib,← mul_sum,← mul_sum,(moments B).1]
  apply add_le_add
  · have size : B.card = n-1 := board_card _
    rw [size,mul_assoc,← mul_pow]
    norm_num
  · exact mul_le_mul_of_nonneg_left decay (by positivity)

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def realized (n : ℕ) := univ.image (fun w : Equiv.Perm (Fin n) => (drops w,drops w.symm))

lemma valid (S : Finset (Fin n)) (h : S ⊆ board n) : gaps S = S :=
  filter_true_of_mem fun i hi => (mem_filter.mp (h hi)).2

lemma real_iff (S T : Finset (Fin n)) (hn : 0 < n) (hs : S ⊆ board n) (ht : T ⊆ board n) :
    (S,T) ∈ realized n ↔ Dominates S T ∧ Dominates T S := by
  constructor
  · intro h
    obtain ⟨w,_,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨necessary w,by simpa using necessary w.symm⟩
  · rintro ⟨h,g⟩
    rcases le_total T.card S.card with le|le
    · obtain ⟨w,hw,hi⟩ := (criterion S T hn (valid _ hs) (valid _ ht) le).mpr h
      exact mem_image.mpr ⟨w,mem_univ _,Prod.ext hw hi⟩
    · obtain ⟨w,hw,hi⟩ := (criterion T S hn (valid _ ht) (valid _ hs) le).mpr g
      exact mem_image.mpr ⟨w.symm,mem_univ _,Prod.ext hi (by simpa using hw)⟩

lemma swap_first (Y X : Finset (Fin n)) :
    Dominates (board n \ Y) X ↔ Dominates Yᶜ X := by
  have e : label (board n \ Y)ᶜ = label Y := by
    funext i
    ext j
    by_cases h : j < i
    · have h' : j ∈ board n := mem_filter.mpr ⟨mem_univ _,by omega⟩
      simp [label,h,h']
    · simp [label,h]
  unfold Dominates
  rw [e,compl_compl]

theorem enumeration (n : ℕ) (hn : 0 < n) :
    (realized n).card + 2 * deficit n = 4^(n-1) := by
  classical
  let B := board n
  let P := B.powerset
  let fail (S T : Finset (Fin n)) : ℕ := if Dominates S T then 0 else 1
  let F (S : Finset (Fin n)) := ∑ T ∈ P, fail S T
  have one : ∑ S ∈ P, F S = deficit n := by
    unfold deficit
    refine sum_bij' (fun S _ => B \ S) (fun S _ => B \ S)
      (fun S _ => mem_powerset.mpr sdiff_subset) (fun S _ => mem_powerset.mpr sdiff_subset)
      (fun S h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun S h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro S h
    have eq (T : Finset (Fin n)) : Dominates (B \ S)ᶜ T ↔ Dominates S T := by
      rw [← swap_first,show board n \ (B \ S) = S from Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)]
    have e : F S = ∑ T ∈ P, if ¬ Dominates (B \ S)ᶜ T then 1 else 0 := by
      apply sum_congr rfl
      intro T _
      by_cases good : Dominates S T <;> simp [eq T,fail,good]
    rw [e,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    rfl
  have sub : realized n ⊆ P ×ˢ P := by
    have drops_sub (w : Equiv.Perm (Fin n)) : drops w ∈ P := by
      apply mem_powerset.mpr
      intro i hi
      obtain ⟨j,e,_⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    intro t ht
    obtain ⟨w,_,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨drops_sub _,drops_sub _⟩
  have val (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ P ×ˢ P) :
      (if p ∈ realized n then 1 else 0) + fail p.1 p.2 + fail p.2 p.1 = 1 := by
    obtain ⟨S,T⟩ := p
    have a := real_iff S T hn (mem_powerset.mp (mem_product.mp hp).1)
      (mem_powerset.mp (mem_product.mp hp).2)
    have b := disjoint_failures S T hn
    simp only [a,fail]
    split_ifs <;> grind
  have r : (P ×ˢ P).filter (· ∈ realized n) = realized n :=
    Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨sub h,h⟩)
  have size : (P ×ˢ P).card = 4^(n-1) := by
    rw [card_product]
    unfold P B
    rw [card_powerset,board_card,← mul_pow]; rfl
  have both : (∑ p ∈ P ×ˢ P, fail p.1 p.2) = deficit n := by rw [sum_product]; exact one
  have rev : (∑ p ∈ P ×ˢ P, fail p.2 p.1) = deficit n := by rw [sum_product,sum_comm]; exact one
  have h := sum_congr rfl val
  rw [sum_add_distrib,sum_add_distrib,both,rev,← sum_filter,r,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,Nat.mul_one,Nat.mul_one,size] at h
  omega

end JointDescents

namespace JointDescents
open Filter Topology

lemma encoding :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)^2 * 2)^(Nat.sqrt n) ≤ (21/20:ℝ)^n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1:ℝ) < 21/20 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num)))
  filter_upwards [eventually_ge_atTop (k*k+1)] with n hn
  let t := Nat.sqrt n
  have pos : 1 ≤ t := Nat.sqrt_pos.mpr (by omega)
  have kt : k ≤ t := Nat.le_sqrt.mpr (by omega)
  have small : (t:ℝ)^4 / (21/20:ℝ)^t < 1/32 := hk t kt
  have lt := (div_lt_iff₀ (by positivity)).mp small
  have grow : (n:ℝ) ≤ 4*(t:ℝ)^2 := by
    have e : n < (t+1)^2 := Nat.lt_succ_sqrt' n
    have p : (1:ℝ) ≤ t := by exact_mod_cast pos
    have r : (n:ℝ) < ((t:ℝ)+1)^2 := by exact_mod_cast e
    nlinarith
  have base : (n:ℝ)^2*2 ≤ (21/20:ℝ)^t := by
    have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ n by positivity) grow 2
    linarith
  calc
    _ ≤ ((21/20:ℝ)^t)^t := pow_le_pow_left₀ (by positivity) base _
    _ = _ := pow_mul (21/20:ℝ) t t |>.symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.sqrt_le n)

theorem deficit_bounds :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*3^(n-1) ≤ 36 * deficit n ∧
      (deficit n : ℝ) ≤ 3*n*3^(n-1) := by
  filter_upwards [encoding,eventually_ge_atTop 6] with n enc hn
  refine ⟨lower_count n hn, (upper_count n (by omega)).trans ?_⟩
  have e : (21/20:ℝ)^n * 2^(n-1) * (2*(10/7:ℝ)^(n-1)) =
      (21/10:ℝ) * 3^(n-1) := by
    have h : (21/20:ℝ)^n = (21/20:ℝ)^(n-1) * (21/20:ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h]
    have q : (3:ℝ)^(n-1) = ((21/20:ℝ)*2*(10/7))^(n-1) := by norm_num
    rw [q,mul_pow,mul_pow]
    ring
  have up := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right enc (show (0:ℝ) ≤ 2^(n-1) by positivity))
    (show (0:ℝ) ≤ 2*(10/7:ℝ)^(n-1) by positivity)
  rw [e] at up
  have h : (6:ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 3^(n-1) by positivity),
    show (0:ℝ) ≤ 3^(n-1) by positivity]

/-- Conjecture 3.8, in its asymptotic sense. The count is the cardinality
of the image of all permutations, without repeated descent-set pairs. -/
theorem jandhyala :
    ∀ᶠ n : ℕ in atTop,
      let ratio := (1 - ((realized n).card:ℝ) / 4^(n-1)) / ((n:ℝ)*(3/4:ℝ)^n)
      2/27 ≤ ratio ∧ ratio ≤ 8 := by
  filter_upwards [deficit_bounds,eventually_ge_atTop 6] with n h hn
  obtain ⟨lo,hi⟩ := h
  have e : ((realized n).card:ℝ) + 2 * deficit n = 4^(n-1) := by
    exact_mod_cast enumeration n (by omega)
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a : (3/4:ℝ)^n = (3:ℝ)^(n-1) / 4^(n-1) * (3/4:ℝ) := by
    rw [← div_pow,← pow_succ,Nat.sub_add_cancel (by omega)]
  constructor
  · rw [le_div_iff₀ (by positivity),a]
    field_simp
    linarith
  · rw [div_le_iff₀ (by positivity),a]
    field_simp
    linarith

end JointDescents
