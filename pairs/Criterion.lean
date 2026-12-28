import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.SplitIfs
import Prefix

/-! Binary margins via Hall's theorem. For each column reserve one dummy
request per unused row. Both ordinary and dummy requests match to cells. -/
namespace JointDescents
open Finset
variable {A R C : Type} [Fintype A] [Fintype R] [Fintype C]
  [DecidableEq C] [DecidableEq R]

abbrev Spare (R : Type) [Fintype R] (cap : C → ℕ) :=
  Σ j, Fin (Fintype.card R - cap j)

def fits (row : A → R) (cap : C → ℕ) : A ⊕ Spare R cap → R × C → Prop
  | .inl x, p => p.1 = row x
  | .inr y, p => p.2 = y.1

theorem margins (row : A → R) (cap : C → ℕ)
    (cut : ∀ I : Finset R, (univ.filter fun x => row x ∈ I).card ≤
      ∑ j, min I.card (cap j)) :
    ∃ col : A → C, Function.Injective (fun x => (row x, col x)) ∧
      ∀ j, (univ.filter fun x => col x = j).card ≤ cap j := by
  classical
  have hall (s : Finset (A ⊕ Spare R cap)) :
      s.card ≤ (univ.filter fun p => ∃ a ∈ s, fits row cap a p).card := by
    let I := s.toLeft.image row
    let N := univ.filter fun p => ∃ a ∈ s, fits row cap a p
    have left : s.toLeft.card ≤ ∑ j, min I.card (cap j) :=
      (card_le_card (show s.toLeft ⊆ univ.filter fun x => row x ∈ I from
        fun x hx => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem row hx⟩)).trans (cut I)
    change s.card ≤ N.card
    rw [← card_toLeft_add_card_toRight]
    apply (Nat.add_le_add_right left _).trans
    rw [card_eq_sum_card_fiberwise (s := s.toRight) (t := univ) (f := Sigma.fst)
      (fun _ _ => mem_univ _), card_eq_sum_card_fiberwise (s := N) (t := univ) (f := Prod.snd)
      (fun _ _ => mem_univ _), ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    let B := s.toRight.filter fun t => t.1 = j
    let D := N.filter fun p => p.2 = j
    change min I.card (cap j) + B.card ≤ D.card
    by_cases h : B.Nonempty
    · obtain ⟨y,hy⟩ := h
      have sub : B ⊆ univ.image (fun z : Fin (Fintype.card R - cap j) =>
          (⟨j,z⟩ : Spare R cap)) := by
        rintro ⟨i,z⟩ hz
        have eq : i = j := (mem_filter.mp hz).2
        subst i
        exact mem_image_of_mem _ (mem_univ z)
      have ub := (card_le_card sub).trans card_image_le
      rw [card_univ, Fintype.card_fin] at ub
      have lb : (univ : Finset R).card ≤ D.card := by
        apply card_le_card_of_injOn (fun i => (i,j))
        · intro i _
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr y,
            mem_toRight.mp (mem_filter.mp hy).1,(mem_filter.mp hy).2.symm⟩,rfl⟩
        · exact fun _ _ _ _ eq => (Prod.mk.inj eq).1
      have pos := card_pos.mpr (show B.Nonempty from ⟨y,hy⟩)
      rw [card_univ] at lb
      omega
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.add_zero]
      apply (min_le_left _ _).trans
      apply card_le_card_of_injOn (fun i => (i,j))
      · intro i hi
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl x,mem_toLeft.mp hx,rfl⟩,rfl⟩
      · exact fun _ _ _ _ eq => (Prod.mk.inj eq).1
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fits row cap)).mp hall
  refine ⟨fun x => (f (.inl x)).2,?_,?_⟩
  · intro x y he
    apply Sum.inl.inj (β := Spare R cap)
    apply inj
    have hx : (f (.inl x)).1 = row x := hf (.inl x)
    have hy : (f (.inl y)).1 = row y := hf (.inl y)
    exact Prod.ext (hx.trans ((Prod.mk.inj he).1.trans hy.symm)) (Prod.mk.inj he).2
  · intro j
    let P := univ.filter fun x => (f (.inl x)).2 = j
    let Q := univ.image (fun z : Fin (Fintype.card R - cap j) => (⟨j,z⟩ : Spare R cap))
    have cq : Q.card = Fintype.card R - cap j := by
      unfold Q
      rw [card_image_of_injective _ (fun x y h => eq_of_heq (Sigma.mk.inj h).2)]
      simp
    have bound : (P.disjSum Q).card ≤ (univ : Finset R).card := by
      have fix (x) (hx : x ∈ P.disjSum Q) : (f x).2 = j := by
        cases x with
        | inl a => exact (mem_filter.mp (inl_mem_disjSum.mp hx)).2
        | inr b =>
          obtain ⟨z,_,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hx)
          exact hf (.inr ⟨j,z⟩)
      exact card_le_card_of_injOn (fun x => (f x).1) (fun _ _ => mem_univ _)
        (fun x hx y hy he => inj (Prod.ext he ((fix x hx).trans (fix y hy).symm)))
    rw [card_disjSum,cq,card_univ] at bound
    change P.card ≤ cap j
    omega
end JointDescents

/-! Inverse growth diagrams. Rows are numbered from one. The value zero
denotes no deletion. Both boundary words are read from last to first. -/
namespace JointDescents.Growth

abbrev Shape := ℕ → ℕ
def Good (s : Shape) := ∀ i, 0 < i → s (i+1) ≤ s i
def Corner (s : Shape) (r : ℕ) := r = 0 ∨ s (r+1) < s r
def remove (s : Shape) (r i : ℕ) := if i = r ∧ 0 < i then s i - 1 else s i
def step (r t : ℕ) := if r = t then r - 1 else r

lemma smaller {s : Shape} {r : ℕ} (h : Good s) (hr : Corner s r) :
    Good (remove s r) := by
  intro i hi
  have := h i hi
  unfold remove
  unfold Corner at hr
  by_cases e : i = r
  · subst r
    split_ifs <;> omega
  · split_ifs <;> omega

lemma legal {s : Shape} {r t : ℕ} (h : Good s) (hr : Corner s r) :
    Corner (remove s t) (step r t) := by
  unfold Corner step remove
  unfold Corner at hr
  by_cases e : r = t
  · subst t
    rw [if_pos rfl]
    by_cases small : r ≤ 1
    · left; omega
    right
    have := h (r-1) (by omega)
    rw [show r-1+1 = r by omega] at *
    split_ifs <;> omega
  · rw [if_neg e]
    rcases hr with h0|lt
    · exact Or.inl h0
    right
    split_ifs <;> omega

lemma commute (s : Shape) (r t : ℕ) :
    remove (remove s r) (step t r) = remove (remove s t) (step r t) := by
  by_cases e : r = t
  · subst r; rfl
  funext i
  simp only [step,if_neg e,if_neg (Ne.symm e),remove]
  split_ifs <;> omega

/-- Labels on the horizontal and vertical steps leaving each vertex. -/
def grid (a b : ℕ → ℕ) (i j : ℕ) : ℕ × ℕ :=
  (match j with
   | 0 => a i
   | l+1 => let z := grid a b i l; step z.1 z.2,
   match i with
   | 0 => b j
   | k+1 => let z := grid a b k j; step z.2 z.1)
termination_by i+j

structure Diagram (a b : ℕ → ℕ) where
  x : ℕ → ℕ → ℕ
  y : ℕ → ℕ → ℕ
  left : ∀ i, x i 0 = a i
  top : ∀ j, y 0 j = b j
  horiz : ∀ i j, x i (j+1) = step (x i j) (y i j)
  vert : ∀ i j, y (i+1) j = step (y i j) (x i j)

def build (a b : ℕ → ℕ) : Diagram a b where
  x i j := (grid a b i j).1
  y i j := (grid a b i j).2
  left i := by rw [grid.eq_def]
  top j := by rw [grid.eq_def]
  horiz i j := by rw [grid.eq_def]
  vert i j := by rw [grid.eq_def]

variable {a b : ℕ → ℕ} (d : Diagram a b)
def Diagram.flip : Diagram b a where
  x i j := d.y j i
  y i j := d.x j i
  left := d.top
  top := d.left
  horiz i j := d.vert j i
  vert i j := d.horiz j i

def walk (s : Shape) (a : ℕ → ℕ) : ℕ → Shape
  | 0 => s
  | i+1 => remove (walk s a i) (a i)

structure Word (s : Shape) (n : ℕ) (a : ℕ → ℕ) : Prop where
  start : Good s
  pos : ∀ i < n, 0 < a i
  allowed : ∀ i < n, Corner (walk s a i) (a i)
  finish : walk s a n = fun _ => 0

def Diagram.atCell (s : Shape) (i j : ℕ) := walk (walk s a i) (d.y i) j

lemma Diagram.down (s : Shape) (i j : ℕ) :
    d.atCell s (i+1) j = remove (d.atCell s i j) (d.x i j) := by
  induction j with
  | zero => simp [atCell,walk,d.left]
  | succ j ih =>
    change remove (d.atCell s (i+1) j) (d.y (i+1) j) =
      remove (remove (d.atCell s i j) (d.y i j)) (d.x i (j+1))
    rw [ih,d.vert,d.horiz,commute]

variable {n : ℕ} {s : Shape}
lemma Diagram.vanish (ha : Word s n a) (hb : Word s n b) (i : ℕ) (hi : i < n) :
    d.x i n = 0 := by
  have start : ∀ k ≤ n, Good (walk s a k) := by
    intro k hk
    induction k with
    | zero => exact ha.start
    | succ k ih => exact smaller (ih (by omega)) (ha.allowed k hk)
  have corners (k : ℕ) (hk : k < n) (j : ℕ) (hj : j ≤ n) :
      Good (d.atCell s k j) ∧ Corner (d.atCell s k j) (d.x k j) := by
    induction j generalizing k with
    | zero =>
      rw [d.left]
      exact ⟨start k hk.le,ha.allowed k hk⟩
    | succ j ih =>
      have vl : Corner (d.atCell s k j) (d.y k j) := by
        induction k with
        | zero =>
          rw [d.top]
          have e : d.atCell s 0 j = walk s b j := by simp [atCell,walk,funext d.top]
          rw [e]
          exact hb.allowed j hj
        | succ k prev =>
          rw [d.down,d.vert]
          exact legal (ih k (by omega) (by omega)).1 (prev (by omega))
      obtain ⟨h,c⟩ := ih k hk (by omega)
      rw [d.horiz]
      exact ⟨smaller h vl,legal h c⟩
  have empty (k : ℕ) : d.atCell s k n = fun _ => 0 := by
    induction k with
    | zero => simpa [atCell,walk,funext d.top] using hb.finish
    | succ k ih =>
      rw [d.down,ih]
      funext t
      simp [remove]
  have z := (corners i hi n le_rfl).2
  rw [empty] at z
  exact z.resolve_right (by simp)

end JointDescents.Growth

namespace JointDescents.Growth

variable {a b : ℕ → ℕ} {n : ℕ} {s : Shape} (d : Diagram a b)

def Diagram.Hit (i j : ℕ) := 0 < d.x i j ∧ d.x i (j+1) = 0

lemma Diagram.reflect (i j : ℕ) : d.Hit i j ↔ d.flip.Hit j i := by
  change (0 < d.x i j ∧ d.x i (j+1) = 0) ↔ (0 < d.y i j ∧ d.y (i+1) j = 0)
  rw [d.horiz,d.vert]
  unfold step
  split_ifs <;> omega

lemma Diagram.hit (ha : Word s n a) (hb : Word s n b) (i : Fin n) :
    ∃ j : Fin n, d.Hit i j := by
  have h : ∃ t, d.x i t = 0 := ⟨n,d.vanish ha hb i i.isLt⟩
  have hn := Nat.find_min' h (d.vanish ha hb i i.isLt)
  have he := Nat.find_spec h
  have pos : 0 < Nat.find h := by
    by_contra! hz
    rw [show Nat.find h = 0 by omega,d.left] at he
    exact (ha.pos i i.isLt).ne' he
  refine ⟨⟨Nat.find h - 1,by omega⟩, Nat.pos_of_ne_zero (Nat.find_min h (by
    change Nat.find h - 1 < Nat.find h; omega)),?_⟩
  change d.x i (Nat.find h - 1 + 1) = 0
  rwa [Nat.sub_add_cancel pos]

lemma Diagram.anti (i : ℕ) : Antitone (d.x i) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [d.horiz]
  unfold step
  split <;> omega

lemma Diagram.only {i j k : ℕ} (hj : d.Hit i j) (hk : d.Hit i k) : j = k := by
  rcases lt_trichotomy j k with e|e|e
  · exact (hk.1.not_ge ((d.anti i e).trans_eq hj.2)).elim
  · exact e
  · exact (hj.1.not_ge ((d.anti i e).trans_eq hk.2)).elim

lemma adjacent {r t u : ℕ} (hr : 0 < r) (ht : 0 < t) :
    t < r ↔ step t (step u r) < step r u := by
  unfold step
  split_ifs <;> omega

lemma Diagram.order {i j k : ℕ} (hj : d.Hit i j) (hk : d.Hit (i+1) k) :
    a (i+1) < a i ↔ k < j := by
  have cmp (t : ℕ) (ht : t ≤ min j k + 1) :
      a (i+1) < a i ↔ d.x (i+1) t < d.x i t := by
    induction t with
    | zero => rw [d.left,d.left]
    | succ t ih =>
      rw [ih (by omega), d.horiz, d.horiz i t, d.vert]
      exact adjacent (hj.1.trans_le (d.anti i (by omega))) (hk.1.trans_le (d.anti _ (by omega)))
  rcases le_or_gt j k with e|e
  · rw [cmp (j+1) (by omega),hj.2]
    omega
  · rw [cmp (k+1) (by omega),hk.2]
    exact iff_of_true (hj.1.trans_le (d.anti i e)) e

/-- Indices read backwards, so a descent compares the earlier label
(i+1) with the later label i. -/
theorem inverse (ha : Word s n a) (hb : Word s n b) :
    ∃ p : Equiv.Perm (Fin n),
      (∀ i j : Fin n, j.val = i.val + 1 → (a j < a i ↔ p j < p i)) ∧
      (∀ i j : Fin n, j.val = i.val + 1 → (b j < b i ↔ p.symm j < p.symm i)) := by
  let g := build a b
  choose f hf using g.hit ha hb
  choose e he using g.flip.hit hb ha
  have l : Function.LeftInverse e f := fun i =>
    Fin.ext (g.flip.only (he (f i)) ((g.reflect _ _).mp (hf i)))
  have r : Function.RightInverse e f := fun j =>
    Fin.ext (g.only (hf (e j)) ((g.reflect _ _).mpr (he j)))
  refine ⟨⟨f,e,l,r⟩,?_,?_⟩
  · intro i j eq
    change a j.val < a i.val ↔ (f j).val < (f i).val
    rw [eq]
    exact g.order (hf i) (eq ▸ hf j : g.Hit (i.val+1) (f j))
  · intro i j eq
    change b j.val < b i.val ↔ (e j).val < (e i).val
    rw [eq]
    exact g.flip.order (he i) (eq ▸ he j : g.flip.Hit (i.val+1) (e j))

end JointDescents.Growth

namespace JointDescents
open Finset
variable {n : ℕ} {C : Type} [DecidableEq C]

def height (f : Fin n → C) (t : ℕ) (j : C) :=
  (univ.filter fun i => i.val < t ∧ f i = j).card

def depth (f : Fin n → C) (i : Fin n) := height f (i.val+1) (f i)

lemma depth_le (f : Fin n → C) (i : Fin n) : depth f i ≤ n :=
  by unfold depth height; exact (card_filter_le _ _).trans (by simp)

lemma depth_pos (f : Fin n → C) (i : Fin n) : 0 < depth f i :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _,rfl⟩⟩

lemma sorted_within (k v : Fin n → ℕ) (hk : Monotone k) (hv : ∀ i, v i ≤ n) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, k (p i) = k i) ∧
      ∀ i j, i < j → k i = k j → v (p j) ≤ v (p i) := by
  let score (i : Fin n) := k i * (n+1) + (n-v i)
  let p := Tuple.sort score
  have hs : Monotone (score ∘ p) := Tuple.monotone_sort _
  have mono : Monotone (k ∘ p) := by
    intro i j ij
    have e : score (p i) ≤ score (p j) := hs ij
    change k (p i) ≤ k (p j)
    by_contra! h
    have h' := Nat.mul_le_mul_right (n+1) (show k (p j) + 1 ≤ k (p i) from h)
    rw [Nat.add_mul, Nat.one_mul] at h'
    unfold score at e
    omega
  have keep : ∀ i, k (p i) = k i := fun i =>
    congrFun (Tuple.unique_monotone (τ := Equiv.refl _) mono hk) i
  refine ⟨p,keep,?_⟩
  intro i j ij eq
  have e : score (p i) ≤ score (p j) := hs ij.le
  unfold score at e
  rw [keep,keep,eq] at e
  have := hv (p i)
  have := hv (p j)
  omega

lemma rerank (k : Fin n → ℕ) (f : Fin n → C) (hk : Monotone k)
    (hinj : Function.Injective fun i => (k i,f i)) :
    ∃ g : Fin n → C, (∀ j, height g n j = height f n j) ∧
      ∀ i j, i < j → k i = k j → depth g j ≤ depth g i := by
  obtain ⟨p,kept,down⟩ := sorted_within k (depth f) hk (depth_le f)
  have unchanged (i : Fin n) : depth (f ∘ p) i = depth f (p i) := by
    have rule (j : Fin n) (eq : f (p j) = f (p i)) : j ≤ i ↔ p j ≤ p i := by
      have aux (h : k j = k i) : j = i :=
        p.injective (hinj (Prod.ext (by simp only [kept,h]) eq))
      constructor
      · intro le
        by_contra! lt
        have h := hk lt.le
        rw [kept,kept] at h
        exact lt.ne (congrArg p (aux (le_antisymm (hk le) h)).symm)
      · intro le
        by_contra! lt
        have h := hk le
        rw [kept,kept] at h
        exact lt.ne (aux (le_antisymm h (hk lt.le))).symm
    unfold depth height
    apply card_bij' (fun j _ => p j) (fun j _ => p.symm j)
    · intro j hj
      simp only [mem_filter,mem_univ,true_and, Function.comp_apply,Nat.lt_succ_iff] at hj ⊢
      exact ⟨(rule j hj.2).mp hj.1,hj.2⟩
    · intro j hj
      simp only [mem_filter,mem_univ,true_and,Function.comp_apply,Nat.lt_succ_iff,
        Equiv.apply_symm_apply] at hj ⊢
      have e := rule (p.symm j) (by simpa using hj.2)
      rw [Equiv.apply_symm_apply] at e
      exact ⟨e.mpr hj.1,hj.2⟩
    · exact fun j _ => p.symm_apply_apply j
    · exact fun j _ => p.apply_symm_apply j
  refine ⟨f ∘ p,?_,?_⟩
  · intro j
    unfold height
    apply card_bij' (fun i _ => p i) (fun i _ => p.symm i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(p i).isLt,(mem_filter.mp hi).2.2⟩
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(p.symm i).isLt,by simpa using (mem_filter.mp hi).2.2⟩
    · exact fun i _ => p.symm_apply_apply i
    · exact fun i _ => p.apply_symm_apply i
  · intro i j ij eq
    rw [unchanged,unchanged]
    exact down i j ij eq

end JointDescents

namespace JointDescents
open Finset Growth
variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

def conjugated (h : C → ℕ) (r : ℕ) :=
  (univ.filter fun c => 0 < r ∧ r ≤ h c).card

lemma good_columns (h : C → ℕ) : Good (conjugated h) := by
  intro i hi
  apply card_le_card
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,hi,le_trans (Nat.le_succ _) (mem_filter.mp hc).2.2⟩

lemma height_step (f : Fin n → C) (i : Fin n) (j : C) :
    height f (i.val+1) j = height f i.val j + if f i = j then 1 else 0 := by
  unfold height
  by_cases h : f i = j
  · rw [if_pos h]
    have e : (univ.filter fun t => t.val < i.val+1 ∧ f t = j) =
        insert i (univ.filter fun t => t.val < i.val ∧ f t = j) := by
      ext t
      simp only [mem_insert,mem_filter,mem_univ,true_and]
      by_cases eq : t = i
      · subst t; simp [h]
      · simp only [eq,false_or]; exact and_congr (by omega) Iff.rfl
    rw [e,card_insert_of_notMem (by simp)]
  · simp only [if_neg h,Nat.add_zero]
    apply congrArg Finset.card
    ext t
    simp only [mem_filter,mem_univ,true_and]
    by_cases eq : t = i
    · subst t; simp [h]
    · exact and_congr (by omega) Iff.rfl

lemma edge (f : Fin n → C) (i : Fin n) :
    Corner (conjugated (height f (i.val+1))) (depth f i) := by
  right
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro j hj
    obtain ⟨_,_,le⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,depth_pos _ _,by omega⟩
  · intro sub
    have := sub (show f i ∈ univ.filter (fun j => 0 < depth f i ∧
        depth f i ≤ height f (i.val+1) j) from
      mem_filter.mpr ⟨mem_univ _,depth_pos _ _,le_rfl⟩)
    exact (Nat.not_succ_le_self _) (mem_filter.mp this).2.2

lemma peel (f : Fin n → C) (i : Fin n) :
    remove (conjugated (height f (i.val+1))) (depth f i) =
      conjugated (height f i.val) := by
  funext r
  have dep : depth f i = height f i.val (f i) + 1 := by simp [depth,height_step]
  unfold remove conjugated
  split
  next h =>
    have e : (univ.filter fun j => 0 < r ∧ r ≤ height f (i.val+1) j) =
        insert (f i) (univ.filter fun j => 0 < r ∧ r ≤ height f i.val j) := by
      ext j
      simp only [mem_filter,mem_insert,mem_univ,true_and]
      rw [height_step]
      split_ifs with eq
      · subst j
        exact iff_of_true ⟨h.2,by rw [h.1,dep]⟩ (Or.inl rfl)
      · simp [Ne.symm eq]
    rw [e,card_insert_of_notMem (by simp only [mem_filter]; omega),Nat.add_sub_cancel]
  next h =>
    apply congrArg Finset.card
    ext j
    simp only [mem_filter,mem_univ,true_and]
    rw [height_step]
    split_ifs with eq
    · subst j; omega
    · simp

def reverseRows (f : Fin n → C) (t : ℕ) :=
  if h : t < n then depth f ⟨n-1-t,by omega⟩ else 0

lemma column_walk (f : Fin n → C) (t : ℕ) (ht : t ≤ n) :
    walk (conjugated (height f n)) (reverseRows f) t =
      conjugated (height f (n-t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin n := ⟨n-1-t,by omega⟩
    rw [walk,ih (by omega),show n-t = i.val+1 by dsimp [i]; omega,
      show n-(t+1) = i.val by dsimp [i]; omega]
    unfold reverseRows
    rw [dif_pos (show t < n by omega)]
    exact peel f i

theorem tableau (f : Fin n → C) : Word (conjugated (height f n)) n (reverseRows f) where
  start := good_columns _
  pos i hi := by rw [reverseRows,dif_pos hi]; exact depth_pos _ _
  allowed t ht := by
    let i : Fin n := ⟨n-1-t,by omega⟩
    rw [column_walk f t ht.le,show n-t = i.val+1 by dsimp [i]; omega,
      reverseRows,dif_pos ht]
    exact edge f i
  finish := by
    rw [column_walk _ _ le_rfl,Nat.sub_self]
    funext r
    simp [conjugated,height] <;> omega

end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ} {C : Type} [DecidableEq C]

def rises (f : Fin n → C) := univ.filter fun i =>
  ∃ j : Fin n, j.val = i.val + 1 ∧ depth f i < depth f j

lemma column_strict (f : Fin n → C) {x y : Fin n} (xy : x < y) (same : f x = f y) :
    depth f x < depth f y := by
  unfold depth height
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨_,lt,eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,by omega,eq.trans same⟩
  · intro sub
    have := sub (show y ∈ univ.filter (fun j => j.val < y.val + 1 ∧ f j = f y)
      from mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _,rfl⟩)
    have := (mem_filter.mp this).2.1
    omega

lemma no_rise (f : Fin n → C) (x y : Fin n) (xy : x ≤ y)
    (none : ∀ i : Fin n, x ≤ i → i < y → i ∉ rises f) : depth f y ≤ depth f x := by
  rcases xy.eq_or_lt with e|lt
  · rw [e]
  let z : Fin n := ⟨x.val+1,by omega⟩
  have ez : z.val = x.val+1 := rfl
  have first : depth f z ≤ depth f x := le_of_not_gt (fun h =>
    none x le_rfl lt (mem_filter.mpr ⟨mem_univ _,z,ez,h⟩))
  exact (no_rise f z y (by omega) (fun i hi => none i (by omega))).trans first
termination_by y.val - x.val
decreasing_by omega

lemma height_bound (f : Fin n → C) (j : C) :
    height f n j ≤ (labels (rises f)).card := by
  apply card_le_card_of_injOn (label (rises f))
  · exact fun i _ => mem_image_of_mem _ (mem_univ _)
  · intro x hx y hy eq
    have same := (mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm
    rcases lt_trichotomy x y with lt|e|gt
    · exact ((column_strict f lt same).not_ge (no_rise f x y lt.le (no_cut _ eq))).elim
    · exact e
    · exact ((column_strict f gt same.symm).not_ge (no_rise f y x gt.le (no_cut _ eq.symm))).elim

theorem forced (S : Finset (Fin n)) (f : Fin n → C) (hn : 0 < n)
    (full : ∃ j, (labels S).card ≤ height f n j)
    (down : ∀ i j, i < j → (label S i).card = (label S j).card → depth f j ≤ depth f i) :
    rises f = gaps S := by
  have sub : rises f ⊆ gaps S := by
    intro i hi
    obtain ⟨j,eq,h⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨?_,by omega⟩
    by_contra no
    apply h.not_ge
    apply down i j (by omega)
    congr 1
    ext x
    simp only [label,mem_filter]
    constructor
    · exact fun e => ⟨e.1,by omega⟩
    · intro e
      have ne : x ≠ i := fun g => no (g ▸ e.1)
      exact ⟨e.1,by omega⟩
  obtain ⟨j,hj⟩ := full
  have h := hj.trans (height_bound f j)
  rw [label_card _ hn,label_card _ hn] at h
  exact eq_of_subset_of_card_le sub ((Nat.le_of_succ_le_succ h).trans (card_filter_le _ _))

end JointDescents

namespace JointDescents.Growth
open Finset
variable {s : Shape} {n : ℕ} {a : ℕ → ℕ}

def transpose (n : ℕ) (s : Shape) := conjugated (fun i : Fin n => s (i.val+1))

lemma declines (h : Good s) {i j : ℕ} (hi : 0 < i) (ij : i ≤ j) : s j ≤ s i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).trans ih

lemma column_corner {i : ℕ} (hi : 0 < i) (hin : i ≤ n) (c : Corner s i) :
    Corner (transpose n s) (s i) := by
  have pos : 0 < s i := (Nat.zero_le _).trans_lt (c.resolve_left hi.ne')
  right
  unfold transpose conjugated
  apply card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,pos,(Nat.le_succ _).trans (mem_filter.mp hj).2.2⟩
  · intro sub
    let j : Fin n := ⟨i-1,by omega⟩
    have e : j.val+1 = i := by dsimp [j]; omega
    have hj : j ∈ univ.filter (fun t : Fin n => 0 < s i ∧ s i ≤ s (t.val+1)) :=
      mem_filter.mpr ⟨mem_univ _,pos,by rw [e]⟩
    have lt : s i + 1 ≤ s (j.val+1) := (mem_filter.mp (sub hj)).2.2
    rw [e] at lt
    omega

lemma column_remove {i : ℕ} (hi : 0 < i) (hin : i ≤ n) (c : Corner s i) :
    transpose n (remove s i) = remove (transpose n s) (s i) := by
  let j : Fin n := ⟨i-1,by omega⟩
  have e : j.val+1 = i := by dsimp [j]; omega
  have pos : 0 < s i := (Nat.zero_le _).trans_lt (c.resolve_left hi.ne')
  funext r
  change _ = if r = s i ∧ 0 < r then transpose n s r - 1 else transpose n s r
  unfold transpose conjugated
  split
  next h =>
    have eq : (univ.filter fun t : Fin n => 0 < r ∧ r ≤ s (t.val+1)) =
        insert j (univ.filter fun t : Fin n => 0 < r ∧ r ≤ remove s i (t.val+1)) := by
      ext t
      simp only [mem_insert,mem_filter,mem_univ,true_and]
      unfold remove
      by_cases ht : t = j
      · subst t; simp [e,h.1,pos]
      · rw [if_neg (by omega), or_iff_right ht]
    rw [eq,card_insert_of_notMem (by simp [remove,e,h.1,hi] <;> omega),Nat.add_sub_cancel]
  next h =>
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and]
    unfold remove
    by_cases ht : t.val+1 = i
    · rw [ht,if_pos ⟨rfl,hi⟩]; omega
    · rw [if_neg (by omega)]

def columnWord (s : Shape) (a : ℕ → ℕ) (t : ℕ) := walk s a t (a t)

lemma transposed (h : Word s n a) (bounded : ∀ i < n, a i ≤ n) :
    Word (transpose n s) n (columnWord s a) := by
  have eq (t : ℕ) (ht : t ≤ n) :
      walk (transpose n s) (columnWord s a) t = transpose n (walk s a t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [walk, ih (by omega),walk,
        column_remove (h.pos t ht) (bounded t ht) (h.allowed t ht)]
      rfl
  refine ⟨good_columns _,?_,?_,?_⟩
  · intro i hi
    exact (Nat.zero_le _).trans_lt ((h.allowed i hi).resolve_left (h.pos i hi).ne')
  · intro i hi
    rw [eq i hi.le]
    exact column_corner (h.pos i hi) (bounded i hi) (h.allowed i hi)
  · rw [eq n le_rfl,h.finish]
    funext r
    simp [transpose,conjugated] <;> omega

lemma complement (h : Word s n a) (t : ℕ) (ht : t+1 < n) :
    columnWord s a (t+1) < columnWord s a t ↔ ¬ (a (t+1) < a t) := by
  have good (k : ℕ) (hk : k ≤ n) : Good (walk s a k) := by
    induction k with
    | zero => exact h.start
    | succ k ih => exact smaller (ih (by omega)) (h.allowed k hk)
  have p := h.pos t (by omega)
  have q := h.pos (t+1) ht
  have c := (h.allowed t (by omega)).resolve_left p.ne'
  unfold columnWord
  rw [walk]
  unfold remove
  rcases lt_trichotomy (a (t+1)) (a t) with lt|eq|gt
  · have := declines (good t (by omega)) q lt.le
    rw [if_neg (by omega)]
    omega
  · rw [eq,if_pos ⟨rfl,p⟩]
    omega
  · have le := declines (good t (by omega)) (Nat.succ_pos (a t)) gt
    rw [if_neg (by omega)]
    exact iff_of_true (le.trans_lt c) gt.not_gt
end JointDescents.Growth

namespace JointDescents
open Finset Growth
variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

def reversed (p : Equiv.Perm (Fin n)) := (Fin.revPerm.trans p).trans Fin.revPerm

lemma desc_reversed (p : Equiv.Perm (Fin n)) (a : ℕ → ℕ)
    (ord : ∀ i j : Fin n, j.val = i.val + 1 → (a j < a i ↔ p j < p i))
    (i j : Fin n) (eq : j.val = i.val+1) :
    reversed p j < reversed p i ↔ a i.rev < a j.rev := by
  change (p j.rev).rev < (p i.rev).rev ↔ _
  rw [Fin.rev_lt_rev]
  exact (ord j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm

lemma row_at (f : Fin n → C) (i : Fin n) :
    reverseRows f i.rev.val = depth f i := by
  rw [reverseRows,dif_pos i.rev.isLt]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

lemma eq_at_gaps (w : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (h : ∀ i j : Fin n, j.val = i.val + 1 → (w j < w i ↔ i ∈ U)) :
    drops w = gaps U := by
  ext i
  simp only [drops,gaps,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,e,hj⟩
    exact ⟨(h i j e).mp hj,by omega⟩
  · rintro ⟨hi,lt⟩
    exact ⟨⟨_,lt⟩,rfl,(h i ⟨_,lt⟩ rfl).mpr hi⟩

lemma rise_at (f : Fin n → C) (U : Finset (Fin n)) (h : rises f = gaps U)
    (i j : Fin n) (eq : j.val = i.val + 1) :
    reverseRows f i.rev < reverseRows f j.rev ↔ i ∈ U := by
  rw [row_at,row_at]
  constructor
  · intro lt
    have mem : i ∈ rises f := mem_filter.mpr ⟨mem_univ _,j,eq,lt⟩
    rw [h] at mem
    exact (mem_filter.mp mem).1
  · intro hi
    have mem : i ∈ gaps U := mem_filter.mpr ⟨hi,by omega⟩
    rw [← h] at mem
    obtain ⟨k,ek,lt⟩ := (mem_filter.mp mem).2
    rwa [show j = k by omega]

/-- Column assignments for the two ordered compositions, one transposed,
give the prescribed descent sets with no surplus or missing descents. -/
theorem realize (S T : Finset (Fin n)) (f g : Fin n → C)
    (hf : rises f = gaps Sᶜ) (hg : rises g = gaps T)
    (shape : transpose n (conjugated (height f n)) = conjugated (height g n)) :
    ∃ w : Equiv.Perm (Fin n), drops w = gaps S ∧ drops w.symm = gaps T := by
  have ht := transposed (tableau f) (by
    intro i hi
    rw [reverseRows,dif_pos hi]
    apply depth_le)
  rw [shape] at ht
  obtain ⟨p,hp,he⟩ := Growth.inverse ht (tableau g)
  refine ⟨reversed p,eq_at_gaps _ _ ?_,eq_at_gaps _ _ ?_⟩
  · intro i j eq
    rw [desc_reversed p _ hp i j eq]
    have adj : i.rev.val = j.rev.val+1 := by simp only [Fin.val_rev]; omega
    have flip := complement (tableau f) j.rev.val (by omega)
    rw [← adj,rise_at f _ hf i j eq,mem_compl,not_not] at flip
    exact flip
  · intro i j eq
    change reversed p.symm j < reversed p.symm i ↔ _
    rw [desc_reversed p.symm _ he i j eq,rise_at g _ hg i j eq]
end JointDescents

namespace JointDescents
open Finset
variable {n : ℕ}

def lines (n : ℕ) (L : ℕ → ℕ) (i : Fin n) := L (i.val+1) - L i.val
def flipLines (f : Fin n → ℕ) (i : Fin n) := conjugated f (i.val+1)

lemma telescope {L : ℕ → ℕ} (start : L 0 = 0) (mono : ∀ i, L i ≤ L (i+1))
    (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), lines n L i = L k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    have e : (univ.filter fun i : Fin n => i.val < k+1) =
        insert j (univ.filter fun i : Fin n => i.val < k) := by
      ext i
      simp only [mem_insert,mem_filter,mem_univ,true_and]
      have : j.val = k := rfl
      omega
    rw [e,sum_insert (by simp [j]),ih (by omega)]
    exact Nat.sub_add_cancel (mono k)

lemma sum_lines {L : ℕ → ℕ} (start : L 0 = 0) (mono : ∀ i, L i ≤ L (i+1)) :
    ∑ i, lines n L i = L n := by
  simpa only [filter_true_of_mem (s := univ) (p := fun i : Fin n => i.val < n)
    (fun i _ => i.isLt)] using telescope start mono n le_rfl

lemma layer_count (t : ℕ) (ht : t ≤ n) :
    (univ.filter fun i : Fin n => i.val < t).card = t := by
  have e : (univ.filter fun i : Fin n => i.val < t).card =
      (univ : Finset (Fin t)).card := by
    refine card_bij' (fun i h => ⟨i.val,(mem_filter.mp h).2⟩)
      (fun i _ => ⟨i.val,i.isLt.trans_le ht⟩) (fun _ _ => mem_univ _)
      (fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩) ?_ ?_
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  simpa using e

lemma layer_sum (f : Fin n → ℕ) (hf : ∀ i, f i ≤ n) (k : ℕ) (hk : k ≤ n) :
    ∑ i, min k (f i) = ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), flipLines f j := by
  have per (i : Fin n) : min k (f i) =
      ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), if j.val < f i then 1 else 0 := by
    rw [← sum_filter,filter_filter]
    simpa [lt_min_iff] using (layer_count (min k (f i)) ((min_le_left _ _).trans hk)).symm
  simp_rw [per]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  simp [flipLines,conjugated,Nat.succ_le_iff]

lemma entry (f : Fin n → ℕ) (anti : Antitone f) (i j : Fin n) :
    i.val < flipLines f j ↔ j.val < f i := by
  simp only [flipLines,conjugated,Nat.succ_pos,true_and,Nat.succ_le_iff]
  exact Tuple.lt_card_gt_iff_apply_gt_of_antitone anti

lemma twice (f : Fin n → ℕ) (anti : Antitone f) (hf : ∀ i, f i ≤ n) :
    flipLines (flipLines f) = f := by
  funext i
  change (univ.filter fun j => 0 < i.val+1 ∧ i.val+1 ≤ flipLines f j).card = _
  simp only [Nat.succ_pos,true_and,Nat.succ_le_iff,entry f anti]
  exact layer_count _ (hf i)

lemma anti_lines {L : ℕ → ℕ} (dec : ∀ j, L (j+2)-L (j+1) ≤ L (j+1)-L j) :
    Antitone (lines n L) := by
  have h : Antitone (fun j => L (j+1) - L j) := antitone_nat_of_succ_le dec
  exact fun _ _ e => h e

lemma sum_flip (f : Fin n → ℕ) (hf : ∀ i, f i ≤ n) :
    ∑ i, flipLines f i = ∑ i, f i := by
  have h := layer_sum f hf n le_rfl
  rw [filter_true_of_mem (fun i _ => i.isLt)] at h
  exact h.symm.trans (sum_congr rfl (fun i _ => min_eq_right (hf i)))

lemma dual_bound (D : Finset (Fin n)) (L : ℕ → ℕ) (start : L 0 = 0)
    (mono : ∀ i, L i ≤ L (i+1)) (total : L n = n)
    (dec : ∀ j, L (j+2)-L (j+1) ≤ L (j+1)-L j)
    (bound : ∀ j, L j ≤ conjugate D j)
    (U : Finset (Finset (Fin n))) (sub : U ⊆ labels D) :
    mass D U ≤ ∑ i, min U.card (lines n L i) := by
  let f := lines n L
  let V := univ.filter fun i => U.card < f i
  have size : V.card ≤ n := (card_filter_le _ _).trans (by simp)
  have interval : V = univ.filter (fun i : Fin n => i.val < V.card) := by
    ext i
    have h : i.val < V.card ↔ U.card < f i :=
      Tuple.lt_card_gt_iff_apply_gt_of_antitone (anti_lines dec)
    simp only [V,mem_filter,mem_univ,true_and] at h ⊢
    exact h.symm
  have su : ∑ i ∈ V, f i = L V.card := by
    exact (sum_congr interval (fun _ _ => rfl)).trans (telescope start mono V.card size)
  have eq : (∑ i, min U.card (f i)) + (∑ i ∈ V, f i) =
      (∑ i, f i) + U.card*V.card := by
    have e : U.card*V.card = ∑ _i ∈ V, U.card := by simp [Nat.mul_comm]
    rw [e]
    unfold V
    rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  have full : ∑ i, f i = n := (sum_lines start mono).trans total
  have all : mass D (labels D) = n := by
    unfold mass labels
    rw [filter_true_of_mem (fun i hi => mem_image_of_mem _ hi),card_univ,Fintype.card_fin]
  have no := bound V.card
  unfold conjugate at no
  rw [← not_lt,crossing,by_runs,all] at no
  rw [su,full] at eq
  change mass D U ≤ ∑ i, min U.card (f i)
  by_contra! h
  apply no
  exact ⟨U,sub,by rw [by_runs,Nat.mul_comm V.card]; omega⟩

end JointDescents

namespace JointDescents
open Finset Growth
variable {n : ℕ}

lemma label_mono (S : Finset (Fin n)) : Monotone (label S) := by
  intro i j ij x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le ij⟩

lemma fill (S : Finset (Fin n)) (hn : 0 < n) (cap : Fin n → ℕ)
    (total : ∑ j, cap j = n) (full : ∃ j, (labels S).card ≤ cap j)
    (cut : ∀ U ⊆ labels S, mass S U ≤ ∑ j, min U.card (cap j)) :
    ∃ f : Fin n → Fin n, height f n = cap ∧ rises f = gaps S := by
  have every (U : Finset (Finset (Fin n))) : mass S U ≤ ∑ j, min U.card (cap j) := by
    have e : mass S U = mass S (U ∩ labels S) := by
      unfold mass
      congr 1
      ext i
      have hi : label S i ∈ labels S := mem_image_of_mem _ (mem_univ i)
      simp [hi]
    rw [e]
    exact (cut _ inter_subset_right).trans (sum_le_sum fun _ _ =>
      min_le_min (card_le_card inter_subset_left) le_rfl)
  obtain ⟨f,inj,le⟩ := margins (label S) cap every
  have sat : height f n = cap := by
    have eq (j) : height f n j = (univ.filter fun i => f i = j).card := by
      simp only [height,Fin.isLt,true_and]
    have sum : ∑ j, height f n j = n := by
      simp_rw [eq]
      rw [← card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
        (fun _ _ => mem_univ _),card_univ,Fintype.card_fin]
    have lt (j) : height f n j ≤ cap j := by rw [eq]; exact le j
    funext j
    refine le_antisymm (lt j) (le_of_not_gt fun h => ?_)
    have := sum_lt_sum (s := univ) (fun i _ => lt i) ⟨j,mem_univ _,h⟩
    omega
  let k := fun i => (label S i).card
  have mono : Monotone k := fun _ _ ij => card_le_card (label_mono S ij)
  have both : Function.Injective fun i => (k i,f i) := by
    intro x y he
    have same := (Prod.mk.inj he).1
    apply inj
    refine Prod.ext ?_ (Prod.mk.inj he).2
    rcases le_total x y with h|h
    · exact eq_of_subset_of_card_le (label_mono S h) (le_of_eq same.symm)
    · exact (eq_of_subset_of_card_le (label_mono S h) (le_of_eq same)).symm
  obtain ⟨g,hg,down⟩ := rerank k f mono both
  have sat' := (funext hg).trans sat
  exact ⟨g,sat',forced S g hn (by rw [sat']; exact full) down⟩

theorem sufficient (S T : Finset (Fin n)) (hn : 0 < n)
    (orient : (gaps T).card ≤ (gaps S).card) (h : Dominates S T) :
    ∃ w : Equiv.Perm (Fin n), drops w = gaps S ∧ drops w.symm = gaps T := by
  let a := (labels T).card
  let L := meet n a (conjugate Sᶜ)
  let p := lines n L
  have ha : a ≤ n := card_image_le.trans (by simp)
  obtain ⟨start,width,mono,_,between,endL,dec⟩ :=
    common S T hn ((oriented S T hn).mpr orient) h
  have total : L n = n := (endL n).mpr ha
  have sp : ∑ i, p i = n := (sum_lines start mono).trans total
  have bound (i : Fin n) : p i ≤ n :=
    (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq sp
  have wf : ∃ i, (labels Sᶜ).card ≤ p i := by
    refine ⟨⟨0,hn⟩,?_⟩
    change (labels Sᶜ).card ≤ L 1 - L 0
    change L 1 = _ at width
    change L 0 = 0 at start
    rw [width,start,Nat.sub_zero]
  obtain ⟨f,hf,ef⟩ := fill Sᶜ hn p sp wf (dual_bound Sᶜ L start mono total dec
    (fun j => (between j).2))
  have flipbound (j : Fin n) : flipLines p j ≤ n := by
    unfold flipLines conjugated
    exact (card_filter_le _ _).trans (by simp)
  have wp : a ≤ flipLines p ⟨0,hn⟩ := by
    have e := telescope start mono (flipLines p ⟨0,hn⟩)
      (flipbound ⟨0,hn⟩)
    apply (endL _).mp
    rw [← e, sum_filter]
    refine Eq.trans ?_ sp
    apply sum_congr rfl
    intro i _
    have hi : i.val < flipLines p ⟨0,hn⟩ ↔ 0 < p i := entry p (anti_lines dec) i _
    change (if i.val < flipLines p ⟨0,hn⟩ then p i else 0) = p i
    split <;> omega
  have cuts (U : Finset (Finset (Fin n))) (sub : U ⊆ labels T) :
      mass T U ≤ ∑ j, min U.card (flipLines p j) := by
    have kn := (card_le_card sub).trans ha
    rw [layer_sum (flipLines p) flipbound _ kn,
      twice p (anti_lines dec) bound]
    have e : ∑ j ∈ univ.filter (fun j : Fin n => j.val < U.card), p j = L U.card :=
      telescope start mono _ kn
    rw [e]
    apply le_trans _ (between U.card).1
    unfold largest
    exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub,le_rfl⟩)
  obtain ⟨g,hg,eg⟩ := fill T hn (flipLines p) ((sum_flip p bound).trans sp) ⟨_,wp⟩ cuts
  exact realize S T f g ef eg (by rw [hf,hg]; rfl)

theorem criterion (S T : Finset (Fin n)) (hn : 0 < n)
    (hs : gaps S = S) (ht : gaps T = T) (orient : T.card ≤ S.card) :
    (∃ w : Equiv.Perm (Fin n), drops w = S ∧ drops w.symm = T) ↔ Dominates S T := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact necessary w
  · intro h
    simpa only [hs,ht] using sufficient S T hn (by rwa [hs,ht]) h
end JointDescents
