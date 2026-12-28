import Deficit
import Mathlib.Tactic.LinearCombination

/-! Each part is an interval of positions. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- Length of the part of i. -/
def size (X : Finset (Fin n)) (i : Fin n) : ℕ := (univ.filter fun t => label X t = label X i).card

lemma span_card (x y : ℕ) (h : y ≤ n) :
    (univ.filter fun t : Fin n => x ≤ t.val ∧ t.val < y).card = y - x := by
  have e : (univ.filter fun t : Fin n => x ≤ t.val ∧ t.val < y).image Fin.val = Finset.Ico x y := by
    ext v
    simp only [mem_image,mem_filter,mem_univ,true_and,Finset.mem_Ico]
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ht
    · intro hv; exact ⟨⟨v,by omega⟩,hv,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,Nat.card_Ico]

lemma block {X : Finset (Fin n)} {i : Fin n} (hi : i ∈ starts X) :
    (∀ t, label X t = label X i ↔ i.val ≤ t.val ∧ t.val < i.val + size X i) ∧
    i.val + size X i ≤ n ∧ 0 < size X i ∧
    (∀ t : Fin n, i.val ≤ t.val → t.val+1 < i.val + size X i → t ∉ X) ∧
    (∀ t : Fin n, t.val+1 = i.val + size X i → t.val+1 < n → t ∈ X) := by
  let F := univ.filter fun t => label X t = label X i
  have ne : F.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let b := F.max' ne
  have hb : label X b = label X i := (mem_filter.mp (max'_mem F ne)).2
  have start := (mem_filter.mp hi).2
  have mem (t : Fin n) : label X t = label X i ↔ i ≤ t ∧ t ≤ b := by
    constructor
    · intro h
      refine ⟨?_,le_max' F t (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
      by_contra! lt
      let j : Fin n := ⟨i.val-1,by omega⟩
      have ej : j.val = i.val-1 := rfl
      exact no_cut X h j (by omega) (by omega) (start j (by omega))
    · rintro ⟨lo,hi⟩
      exact (equal_between X lo fun u a u' => no_cut X hb.symm u a (by omega)).symm
  have ib : i ≤ b := ((mem i).mp rfl).2
  have count : size X i = b.val + 1 - i.val := by
    unfold size
    rw [← span_card (n := n) i.val (b.val+1) (by omega)]
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and,mem]
    omega
  refine ⟨fun t => (mem t).trans (by omega),by omega,by omega,fun t lo hi => ?_,fun t e lt => ?_⟩
  · exact no_cut X hb.symm t lo (by omega)
  · by_contra out
    let s : Fin n := ⟨t.val+1,lt⟩
    have es : s.val = t.val+1 := rfl
    have tb : t = b := by omega
    have : label X t = label X s := equal_between X (by omega) fun u a u' hu => by
      have : u = t := by omega
      exact out (this ▸ hu)
    have := ((mem s).mp (this.symm.trans (tb ▸ hb))).2
    omega

/-- Every label comes from a start. -/
lemma label_start {X : Finset (Fin n)} {z : Finset (Fin n)} (hz : z ∈ labels X) :
    ∃ i ∈ starts X, label X i = z := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mp (represented X t)

end JointDescents

/-! Positions far from the start of their part, and weights for their number. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- Positions up to k preceded by at least j consecutive noncuts. -/
def far (S : Finset (Fin n)) (j k : ℕ) : Finset (Fin n) :=
  univ.filter fun p => p.val ≤ k ∧ j ≤ p.val ∧
    ∀ u : Fin n, u < p → p.val ≤ u.val + j → u ∉ S

/-- The last d of the first k gaps are noncuts. -/
def quiet (S : Finset (Fin n)) (k d : ℕ) : Prop :=
  d ≤ k ∧ ∀ u : Fin n, u.val < k → k ≤ u.val + d → u ∉ S

lemma far_skip (S : Finset (Fin n)) (j k : ℕ) (hj : 1 ≤ j) (hk : k+1 < n)
    (hs : S ⊆ firstGaps n k) [Decidable (quiet S k (j-1))] :
    (far S j (k+1)).card = (far S j k).card + if quiet S k (j-1) then 1 else 0 := by
  let y : Fin n := ⟨k+1,hk⟩
  have ey : y.val = k+1 := rfl
  have low (u : Fin n) (hu : u ∈ S) : u.val < k := (mem_filter.mp (hs hu)).2
  have at_y : y ∈ far S j (k+1) ↔ quiet S k (j-1) := by
    simp only [far,mem_filter,mem_univ,true_and,quiet]
    constructor
    · rintro ⟨_,a,h⟩
      exact ⟨by omega,fun u hu g => h u (by omega) (by omega)⟩
    · rintro ⟨a,h⟩
      refine ⟨by omega,by omega,fun u hu g hS => ?_⟩
      exact h u (low u hS) (by omega) hS
  have rest (p : Fin n) (hp : p ≠ y) : p ∈ far S j (k+1) ↔ p ∈ far S j k := by
    have : p.val ≠ k+1 := fun h => hp (Fin.ext h)
    simp only [far,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨a,b⟩; exact ⟨by omega,b⟩
    · rintro ⟨a,b⟩; exact ⟨by omega,b⟩
  have out : y ∉ far S j k := by
    intro h
    have := (mem_filter.mp h).2.1
    omega
  by_cases h : quiet S k (j-1)
  · have e : far S j (k+1) = insert y (far S j k) := by
      ext p
      by_cases hp : p = y
      · subst hp; simp [at_y,h]
      · simp [hp,rest p hp]
    rw [e,card_insert_of_notMem out]; simp [h]
  · have e : far S j (k+1) = far S j k := by
      ext p
      by_cases hp : p = y
      · subst hp; simp [at_y,h,out]
      · exact rest p hp
    rw [e]; simp [h]

lemma far_cut (S : Finset (Fin n)) (j k : ℕ) (hj : 1 ≤ j) (hk : k+1 < n) :
    (far (insert ⟨k,by omega⟩ S) j (k+1)).card = (far S j k).card := by
  let x : Fin n := ⟨k,by omega⟩
  have ex : x.val = k := rfl
  congr 1
  ext p
  simp only [far,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,b,h⟩
    have : p.val ≤ k := by
      by_contra g
      exact h x (by omega) (by omega) (mem_insert_self _ _)
    exact ⟨this,b,fun u hu g hS => h u hu g (mem_insert_of_mem hS)⟩
  · rintro ⟨a,b,h⟩
    refine ⟨by omega,b,fun u hu g hS => ?_⟩
    rcases mem_insert.mp hS with e|e
    · have : u.val = k := by rw [e]
      omega
    · exact h u hu g e

open scoped Classical in
/-- One more gap, with weight w for each far position. -/
lemma far_step (w : ℝ) (j k : ℕ) (hj : 1 ≤ j) (hk : k+1 < n) (g : Finset (Fin n) → ℝ) :
    ∑ T ∈ (firstGaps n (k+1)).powerset, w^(far T j (k+1)).card * g T =
      ∑ S ∈ (firstGaps n k).powerset, w^(far S j k).card *
        ((if quiet S k (j-1) then w else 1) * g S + g (insert ⟨k,by omega⟩ S)) := by
  rw [advance k (by omega),sum_powerset_insert (by simp [firstGaps]),← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  rw [far_skip S j k hj hk (mem_powerset.mp hS),far_cut S j k hj hk]
  by_cases h : quiet S k (j-1)
  · simp only [h,ite_true,pow_succ]; ring
  · simp only [h,ite_false,Nat.add_zero]; ring

lemma quiet_skip (S : Finset (Fin n)) (k d : ℕ) (hs : S ⊆ firstGaps n k) :
    quiet S (k+1) (d+1) ↔ quiet S k d := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨by omega,fun u hu g => h u (by omega) (by omega)⟩
  · rintro ⟨a,h⟩
    refine ⟨by omega,fun u hu g hS => ?_⟩
    exact h u (mem_filter.mp (hs hS)).2 (by omega) hS

lemma quiet_cut (S : Finset (Fin n)) (k d : ℕ) (hk : k < n) :
    ¬ quiet (insert ⟨k,hk⟩ S) (k+1) (d+1) := by
  rintro ⟨_,h⟩
  exact h ⟨k,hk⟩ (Nat.lt_succ_self k) (by simp) (mem_insert_self _ _)

lemma quiet_zero (S : Finset (Fin n)) (k : ℕ) : quiet S k 0 :=
  ⟨Nat.zero_le _,fun u hu g => by omega⟩

open scoped Classical in
/-- Parts of size at least three. The rate 5/2 is above 1+√2 and below φ². -/
theorem weight_three (k : ℕ) (hk : k < n) :
    ∑ S ∈ (firstGaps n k).powerset, (2:ℝ)^(far S 3 k).card *
      (if quiet S k 2 then 2 else if quiet S k 1 then 3/2 else 1) ≤ (5/2:ℝ)^k := by
  induction k with
  | zero =>
    have e : firstGaps n 0 = ∅ := by simp [firstGaps]
    have f : (far (∅ : Finset (Fin n)) 3 0) = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro p _ ⟨a,b,_⟩
      omega
    have q : ¬ quiet (∅ : Finset (Fin n)) 0 1 := fun h => by simpa using h.1
    have r : ¬ quiet (∅ : Finset (Fin n)) 0 2 := fun h => by simpa using h.1
    simp [e,f,q,r]
  | succ k ih =>
    rw [far_step 2 3 k (by omega) hk,pow_succ,mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    have s := mem_powerset.mp hS
    have a : quiet S (k+1) 1 := (quiet_skip S k 0 s).mpr (quiet_zero S k)
    have a2 : quiet S (k+1) 2 ↔ quiet S k 1 := quiet_skip S k 1 s
    have b := quiet_cut S k 0 (by omega)
    have b2 := quiet_cut S k 1 (by omega)
    rw [Nat.zero_add] at b
    have two_one : quiet S k 2 → quiet S k 1 := fun h =>
      ⟨by have := h.1; omega,fun u hu g => h.2 u hu (by omega)⟩
    simp only [a,a2,b,b2,ite_true,ite_false]
    have p : (0:ℝ) < 2^(far S 3 k).card := by positivity
    by_cases h2 : quiet S k 2
    · simp only [show (3-1:ℕ) = 2 from rfl,h2,two_one h2,ite_true]
      linarith
    · by_cases h1 : quiet S k 1
      · simp only [show (3-1:ℕ) = 2 from rfl,h2,h1,ite_true,ite_false]
        linarith
      · simp only [show (3-1:ℕ) = 2 from rfl,h2,h1,ite_false]
        linarith

lemma board_first (n : ℕ) : board n = firstGaps n (n-1) := by
  ext i
  simp only [board,firstGaps,mem_filter,mem_univ,true_and]
  omega

theorem total_three (n : ℕ) (hn : 0 < n) :
    ∑ S ∈ (board n).powerset, (2:ℝ)^(far S 3 (n-1)).card ≤ (5/2:ℝ)^(n-1) := by
  classical
  rw [board_first]
  refine le_trans (sum_le_sum ?_) (weight_three (n := n) (n-1) (by omega))
  intro S _
  have p : (0:ℝ) < 2^(far S 3 (n-1)).card := by positivity
  split_ifs <;> linarith

/-- In each part exactly the first j positions are not far. -/
theorem capped (S : Finset (Fin n)) (j : ℕ) :
    conjugate S j + (far S j (n-1)).card = n := by
  let F := far S j (n-1)
  have each (z) (hz : z ∈ labels S) :
      min j (univ.filter fun i => label S i = z).card + (F.filter fun i => label S i = z).card =
        (univ.filter fun i => label S i = z).card := by
    obtain ⟨a,ha,rfl⟩ := label_start hz
    obtain ⟨mem,top,_,free,_⟩ := block ha
    have start := (mem_filter.mp ha).2
    have e : (F.filter fun i => label S i = label S a) =
        univ.filter fun t : Fin n => a.val + j ≤ t.val ∧ t.val < a.val + size S a := by
      ext p
      simp only [F,far,mem_filter,mem_univ,true_and,mem]
      constructor
      · rintro ⟨⟨_,jp,h⟩,lo,hi⟩
        refine ⟨?_,hi⟩
        by_contra! lt
        by_cases z : a.val = 0
        · omega
        · let u : Fin n := ⟨a.val-1,by omega⟩
          have eu : u.val = a.val-1 := rfl
          exact h u (by omega) (by omega) (start u (by omega))
      · rintro ⟨lo,hi⟩
        exact ⟨⟨by omega,by omega,fun u hu g => free u (by omega) (by omega)⟩,by omega,hi⟩
    rw [e,span_card _ _ top]
    change min j (size S a) + _ = size S a
    omega
  have total : ∑ z ∈ labels S, (univ.filter fun i => label S i = z).card = n := by
    have h := full_mass S
    rw [← by_runs] at h
    exact h
  have fibres : ∑ z ∈ labels S, (F.filter fun i => label S i = z).card = F.card :=
    (card_eq_sum_card_fiberwise (fun i _ => mem_image_of_mem _ (mem_univ i))).symm
  calc
    _ = ∑ z ∈ labels S, (min j (univ.filter fun i => label S i = z).card +
        (F.filter fun i => label S i = z).card) := by rw [sum_add_distrib,fibres]; rfl
    _ = _ := (sum_congr rfl each).trans total

lemma parts_count {Y : Finset (Fin n)} (hn : 0 < n) (hy : Y ⊆ board n) :
    conjugate Y 1 = Y.card+1 := by
  rw [conjugate_width,label_card _ hn,valid Y hy]

/-- Parts of length one: 2q − B₂ of them. -/
lemma single_range {Y : Finset (Fin n)} (hn : 0 < n) (hy : Y ⊆ board n) :
    Y.card+1 ≤ conjugate Y 2 ∧ conjugate Y 2 ≤ 2*(Y.card+1) := by
  have a := conjugate_mono Y (show 1 ≤ 2 by omega)
  have b := conjugate_concave Y 0
  have z : conjugate Y 0 = 0 := by simp [conjugate]
  rw [z] at b
  rw [parts_count hn hy] at a
  simp only [Nat.zero_add] at b
  rw [parts_count hn hy] at b
  omega

end JointDescents

/-! Failed comparisons that use at least two parts on either side. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- The dominance test for X against Y fails with exactly k parts of X. -/
def fails (X Y : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ U ⊆ labels X, U.card = k ∧ conjugate Y k < mass X U

lemma fails_pos {X Y : Finset (Fin n)} {k : ℕ} (h : fails X Y k) : 0 < k := by
  obtain ⟨U,_,rfl,lt⟩ := h
  by_contra! z
  have e : U = ∅ := card_eq_zero.mp (by omega)
  simp [e,mass] at lt

open scoped Classical in
noncomputable def two (Y : Finset (Fin n)) :=
  (board n).powerset.filter fun X => fails X Y 2

open scoped Classical in
noncomputable def many (Y : Finset (Fin n)) :=
  (board n).powerset.filter fun X => ∃ k, 3 ≤ k ∧ k ≤ Nat.sqrt n ∧ fails X Y k

/-- Among the sets A ∪ [c,d) of size at least N there is a least one. -/
lemma fill_exists (A : Finset (Fin n)) (hA : A ⊆ board n) (c : Fin n) (N : ℕ) :
    ∃ D ⊆ board n, ∀ d : Fin n, N ≤ (A ∪ Ico c d).card → D ⊆ A ∪ Ico c d ∧ N ≤ D.card := by
  classical
  let G := univ.filter fun d : Fin n => N ≤ (A ∪ Ico c d).card
  by_cases h : G.Nonempty
  · refine ⟨A ∪ Ico c (G.min' h),union_subset hA ?_,fun d hd => ⟨?_,?_⟩⟩
    · intro t ht
      have := (mem_Ico.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    · exact union_subset_union Subset.rfl
        (Ico_subset_Ico le_rfl (min'_le G d (mem_filter.mpr ⟨mem_univ _,hd⟩)))
    · exact (mem_filter.mp (min'_mem G h)).2
  · refine ⟨∅,empty_subset _,fun d hd => (h ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩).elim⟩

lemma ico_board (a b : Fin n) : Ico a b ⊆ board n := by
  intro t ht
  have := (mem_Ico.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

/-- Two starts and one end determine a shortest pair of strips of the required size. -/
lemma two_cover (N : ℕ) : ∃ D : Fin n × Fin n × Fin n → Finset (Fin n),
    (∀ t, D t ⊆ board n) ∧ ∀ p : Fin 2 → Fin n × Fin n, N ≤ (strips p).card →
      D ((p 0).1,(p 0).2,(p 1).1) ⊆ strips p ∧
      N ≤ (D ((p 0).1,(p 0).2,(p 1).1)).card := by
  have h (t : Fin n × Fin n × Fin n) :=
    fill_exists (Ico t.1 t.2.1) (ico_board _ _) t.2.2 N
  choose D sub best using h
  refine ⟨D,sub,fun p hp => ?_⟩
  have e : strips p = Ico (p 0).1 (p 0).2 ∪ Ico (p 1).1 (p 1).2 := by
    ext t
    simp [strips]
  rw [e] at hp ⊢
  exact best ((p 0).1,(p 0).2,(p 1).1) (p 1).2 hp

lemma half_power (Y : Finset (Fin n)) (j : ℕ) :
    (2:ℝ)^n * (1/2:ℝ)^(conjugate Y j) = 2^(far Y j (n-1)).card := by
  have h := capped Y j
  calc
    _ = (2:ℝ)^(conjugate Y j + (far Y j (n-1)).card) * (1/2:ℝ)^(conjugate Y j) := by rw [h]
    _ = _ := by
      rw [pow_add,mul_right_comm,← mul_pow]
      norm_num

/-- For more parts the crude list of all endpoints suffices. -/
lemma many_count (Y : Finset (Fin n)) (hn : 0 < n) :
    ((many Y).card:ℝ) ≤ ((n:ℝ)^2*2)^(Nat.sqrt n) * 2^(far Y 3 (n-1)).card := by
  classical
  let q := conjugate Y 3
  let r := Nat.sqrt n
  let I := Fin r → Fin n × Fin n
  let f (p : I) := avoid n (q-r) (strips p)
  have cover : many Y ⊆ univ.biUnion f := by
    intro X hX
    obtain ⟨hx,k,three,le,U,hU,size,lt⟩ := mem_filter.mp hX
    obtain ⟨p,dis,big⟩ := strips_of_mass X U hU
    obtain ⟨p',eq⟩ := pad p (show U.card ≤ r by omega) hn
    refine mem_biUnion.mpr ⟨p',mem_univ _,?_⟩
    have mono := conjugate_mono Y three
    have large : q - r ≤ (strips p').card := by
      rw [eq]
      change conjugate Y 3 - r ≤ _
      omega
    simp only [f,avoid,large,ite_true]
    exact mem_powerset.mpr fun u hu => mem_sdiff.mpr
      ⟨mem_powerset.mp hx hu,fun h => disjoint_left.mp dis (eq ▸ h) hu⟩
  have each (p) : ((f p).card:ℝ) ≤ 2^r * 2^(far Y 3 (n-1)).card := by
    refine (avoid_count q r (strips p) (strip_board p)).trans ?_
    have h := (half_power Y 3).le
    have le : (2:ℝ)^((board n).card) ≤ 2^n :=
      pow_le_pow_right₀ (by norm_num) (by rw [board_card]; omega)
    calc
      _ = 2^r * ((2:ℝ)^((board n).card) * (1/2:ℝ)^q) := by ring
      _ ≤ 2^r * ((2:ℝ)^n * (1/2:ℝ)^q) := by gcongr
      _ ≤ _ := by gcongr
  refine le_trans (Nat.cast_le.mpr (card_le_card cover)) ((counted_union f _ each).trans_eq ?_)
  simp only [I,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,
    mul_pow]
  ring

theorem many_total (n : ℕ) (hn : 0 < n) :
    ∑ Y ∈ (board n).powerset, ((many Y).card:ℝ) ≤
      ((n:ℝ)^2*2)^(Nat.sqrt n) * (5/2:ℝ)^(n-1) := by
  refine (sum_le_sum fun Y _ => many_count Y hn).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total_three n hn) (by positivity)

end JointDescents
