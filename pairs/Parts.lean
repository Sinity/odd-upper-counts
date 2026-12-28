import Weights
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Parts longer than the number of parts of the other mask. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- Number of parts strictly longer than q. The initial part has no preceding cut. -/
def singles (S : Finset (Fin n)) (q : ℕ) :=
  (started (board n) S q).card +
    if q < n ∧ S ⊆ board n \ firstGaps n q then 1 else 0

lemma first_size (q : ℕ) (h : q < n) :
    firstGaps n q ⊆ board n ∧ (firstGaps n q).card = q := by
  constructor
  · intro i hi
    have := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  induction q with
  | zero => simp [firstGaps]
  | succ q ih =>
    rw [advance q (by omega),card_insert_of_notMem (by simp [firstGaps]),ih (by omega)]

lemma initial_starts (q : ℕ) (h : q < n) :
    ∑ S ∈ (board n).powerset, singles S q =
      (n-1-q) * 2^(n-1-(q+1)) + 2^(n-1-q) := by
  simp only [singles,h,true_and,sum_add_distrib,all_starts]
  have e : ((board n).powerset.filter fun S => S ⊆ board n \ firstGaps n q) =
      (board n \ firstGaps n q).powerset := by
    ext S
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun a => ⟨a.trans sdiff_subset,a⟩⟩
  rw [← sum_filter,e,sum_const,smul_eq_mul,Nat.mul_one,card_powerset,
    card_sdiff_of_subset (first_size q h).1,board_card,(first_size q h).2]

lemma one_average (Y : Finset (Fin n)) (hy : Y ⊆ board n) (hn : 0 < n) :
    4 * (↑(∑ S ∈ (board n).powerset, singles S (Y.card+1)) : ℝ) +
      (if Y = board n then 1 else 0) =
      (2:ℝ)^(n-1) * ((n:ℝ) * tilt Y - Y.card * tilt Y) := by
  by_cases eq : Y = board n
  · subst Y
    rw [ite_eq_left rfl,board_card,Nat.sub_add_cancel hn]
    have z : ∑ S ∈ (board n).powerset, singles S n = 0 := by
      simp only [singles,lt_self_iff_false,false_and,ite_false,add_zero,all_starts]
      simp
    rw [z,tilt,board_card,Nat.cast_sub hn,Nat.cast_one,div_pow,one_pow]
    field_simp
    ring
  have sm := card_lt_card (show Y ⊂ board n from ⟨hy,fun h => eq (Subset.antisymm hy h)⟩)
  rw [board_card] at sm
  rw [ite_eq_right eq,add_zero,initial_starts _ (by omega)]
  by_cases last : n-1 = Y.card+1
  · rw [last,Nat.sub_self,zero_mul,zero_add,pow_zero,Nat.cast_one,pow_succ,tilt,div_pow,one_pow]
    have e : (n:ℝ) = Y.card+2 := by exact_mod_cast (show n = Y.card+2 by omega)
    rw [e]; field_simp; ring
  have factor : (2:ℝ)^(n-1) = 2^(n-1-(Y.card+1+1)) * 2^Y.card * 4 := by
    calc
      _ = (2:ℝ)^(n-1-(Y.card+1+1)+Y.card+2) := by congr 1; omega
      _ = _ := by rw [pow_add,pow_add]; ring
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sub (show Y.card+1 ≤ n-1 by omega),Nat.cast_add,Nat.cast_sub hn,Nat.cast_one,
    factor,tilt,div_pow,one_pow]
  have p : (2:ℝ)^(n-1-(Y.card+1)) = 2^(n-1-(Y.card+1+1)) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [p]; field_simp; ring

theorem single_mass (n : ℕ) (hn : 0 < n) :
    4 * (↑(∑ Y ∈ (board n).powerset, ∑ S ∈ (board n).powerset,
      singles S (Y.card+1)) : ℝ) + 1 = ((2*n:ℝ)+1)/3 * 3^(n-1) := by
  have h := sum_congr (s₁ := (board n).powerset) rfl
    (fun Y hY => one_average Y (mem_powerset.mp hY) hn)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum,
      (moments _).1,(moments _).2.1,board_card] at h
  have one : (∑ Y ∈ (board n).powerset, if Y = board n then (1:ℝ) else 0) = 1 := by simp
  rw [one,Nat.cast_sub hn,Nat.cast_one] at h
  rw [Nat.cast_sum,h]
  rw [show (3:ℝ)^(n-1) = 2^(n-1)*(3/2:ℝ)^(n-1) by rw [← mul_pow];norm_num]
  ring

end JointDescents

/-! Parts longer than a given length. The event that some part exceeds q is
compared with the number of such parts. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- First positions of the parts of size larger than q. -/
def heads (S : Finset (Fin n)) (q : ℕ) :=
  (starts S).filter fun a => a.val + q < n ∧ ∀ u ∈ S, a ≤ u → a.val + q ≤ u.val

/-- The count used in the first moment is the number of long parts. -/
lemma singles_heads (S : Finset (Fin n)) (hS : S ⊆ board n) (q : ℕ) (hn : 0 < n) :
    singles S q = (heads S q).card := by
  let z : Fin n := ⟨0,hn⟩
  have ez : z.val = 0 := rfl
  let next (i : Fin n) (hi : i ∈ started (board n) S q) : Fin n :=
    ⟨i.val+1,by have := (mem_filter.mp hi).2.2.1; omega⟩
  have later : (started (board n) S q).card = ((heads S q).erase z).card := by
    refine card_bij next ?_ ?_ ?_
    · intro i hi
      obtain ⟨_,cut,room,gap⟩ := mem_filter.mp hi
      have en : (next i hi).val = i.val+1 := rfl
      refine mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by omega,?_⟩⟩
      · intro j hj
        have : j = i := by omega
        exact this ▸ cut
      · intro u hu le
        have := gap u hu (by omega)
        omega
    · intro i hi j hj eq
      have h := congrArg Fin.val eq
      change i.val+1 = j.val+1 at h
      omega
    · intro a ha
      obtain ⟨ne,h⟩ := mem_erase.mp ha
      obtain ⟨st,room,gap⟩ := mem_filter.mp h
      have pos : 0 < a.val := by
        by_contra! g
        exact ne (Fin.ext (by omega))
      let i : Fin n := ⟨a.val-1,by omega⟩
      have ei : i.val = a.val-1 := rfl
      have cut : i ∈ S := (mem_filter.mp st).2 i (by omega)
      refine ⟨i,mem_filter.mpr ⟨hS cut,cut,by omega,fun u hu lt => ?_⟩,Fin.ext (by
        change a.val-1+1 = a.val; omega)⟩
      have := gap u hu (by omega)
      omega
  have first : (q < n ∧ S ⊆ board n \ firstGaps n q) ↔ z ∈ heads S q := by
    constructor
    · rintro ⟨lt,sub⟩
      refine mem_filter.mpr ⟨by simp [starts,z],by omega,fun u hu _ => ?_⟩
      by_contra! g
      exact (mem_sdiff.mp (sub hu)).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    · intro h
      obtain ⟨_,room,gap⟩ := mem_filter.mp h
      refine ⟨by omega,fun u hu => mem_sdiff.mpr ⟨hS hu,fun g => ?_⟩⟩
      have a := gap u hu (by omega)
      have b := (mem_filter.mp g).2
      omega
  unfold singles
  rw [later]
  by_cases h : z ∈ heads S q
  · rw [ite_eq_left (first.mpr h),card_erase_add_one h]
  · rw [ite_eq_right (fun g => h (first.mp g)),erase_eq_of_notMem h,Nat.add_zero]

/-- Gaps inside the first q+1 positions of a part starting at a. -/
def room (a : Fin n) (q : ℕ) := (board n).filter fun j => a ≤ j ∧ j.val < a.val+q

lemma room_card (a : Fin n) (q : ℕ) (h : a.val+q < n) : (room a q).card = q := by
  let b : Fin n := ⟨a.val+q,h⟩
  have e : room a q = Ico a b := by
    ext u
    simp only [room,board,mem_filter,mem_univ,true_and,mem_Ico]
    have : b.val = a.val+q := rfl
    omega
  rw [e,Fin.card_Ico]
  change a.val+q-a.val = q
  omega

lemma heads_free {S : Finset (Fin n)} {q : ℕ} {a : Fin n} (h : a ∈ heads S q) :
    Disjoint (room a q) S := by
  apply disjoint_left.mpr
  intro u hu hS
  obtain ⟨_,lo,hi⟩ := mem_filter.mp hu
  have := (mem_filter.mp h).2.2 u hS lo
  omega

/-- Different long parts use disjoint sets of gaps. -/
lemma heads_apart {S : Finset (Fin n)} {q : ℕ} {a b : Fin n} (ha : a ∈ heads S q)
    (hb : b ∈ heads S q) (lt : a < b) : Disjoint (room a q) (room b q) := by
  let i : Fin n := ⟨b.val-1,by omega⟩
  have ei : i.val = b.val-1 := rfl
  have cut : i ∈ S := (mem_filter.mp (mem_filter.mp hb).1).2 i (by omega)
  have far := (mem_filter.mp ha).2.2 i cut (by omega)
  apply disjoint_left.mpr
  intro u hu hv
  have x := (mem_filter.mp hu).2.2
  have y := (mem_filter.mp hv).2.1
  omega

/-- The excess of the number of long parts over the indicator that one exists. -/
lemma pair_moment (n q : ℕ) :
    (∑ S ∈ (board n).powerset, ((heads S q).card:ℝ)) ≤
      (((board n).powerset.filter fun S => (heads S q).Nonempty).card:ℝ) +
        (n:ℝ)^2 * 2^(n-1) * (1/4:ℝ)^q := by
  classical
  let P := (board n).powerset
  let K (t : Fin n × Fin n) := P.filter fun S => t.1 ∈ heads S q ∧ t.2 ∈ heads S q ∧ t.1 < t.2
  have one (S : Finset (Fin n)) : (heads S q).card ≤
      (if (heads S q).Nonempty then 1 else 0) +
        ∑ t : Fin n × Fin n, if t.1 ∈ heads S q ∧ t.2 ∈ heads S q ∧ t.1 < t.2 then 1 else 0 := by
    by_cases h : (heads S q).Nonempty
    · rw [ite_eq_left h,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
      let a := (heads S q).min' h
      have ha : a ∈ heads S q := min'_mem _ _
      have g : ((heads S q).erase a).card ≤ (univ.filter fun t : Fin n × Fin n =>
          t.1 ∈ heads S q ∧ t.2 ∈ heads S q ∧ t.1 < t.2).card := by
        apply card_le_card_of_injOn (fun b => (a,b))
        · intro b hb
          obtain ⟨ne,hb⟩ := mem_erase.mp hb
          exact mem_filter.mpr ⟨mem_univ _,ha,hb,lt_of_le_of_ne (min'_le _ _ hb) (Ne.symm ne)⟩
        · intro b _ c _ eq
          exact (Prod.mk.inj eq).2
      rw [card_erase_of_mem ha] at g
      omega
    · rw [not_nonempty_iff_eq_empty.mp h]; simp
  have pair (t : Fin n × Fin n) : ((K t).card:ℝ) ≤ 2^(n-1) * (1/4:ℝ)^q := by
    obtain ⟨a,b⟩ := t
    by_cases h : (K (a,b)).Nonempty
    · obtain ⟨S,hS⟩ := h
      obtain ⟨_,ha,hb,lt⟩ := mem_filter.mp hS
      let W := room a q ∪ room b q
      have size : W.card = q+q := by
        rw [card_union_of_disjoint (heads_apart ha hb lt),
          room_card _ _ (mem_filter.mp ha).2.1,room_card _ _ (mem_filter.mp hb).2.1]
      have inside : W ⊆ board n := union_subset (filter_subset _ _) (filter_subset _ _)
      have le : (K (a,b)).card ≤ (board n \ W).powerset.card := by
        apply card_le_card
        intro T hT
        obtain ⟨sub,ta,tb,_⟩ := mem_filter.mp hT
        refine mem_powerset.mpr fun u hu => mem_sdiff.mpr ⟨mem_powerset.mp sub hu,fun g => ?_⟩
        rcases mem_union.mp g with g|g
        · exact disjoint_left.mp (heads_free ta) g hu
        · exact disjoint_left.mp (heads_free tb) g hu
      have cap := card_le_card inside
      rw [card_powerset,card_sdiff_of_subset inside,board_card,size] at le
      rw [board_card,size] at cap
      have e : (2:ℝ)^(n-1-(q+q)) = 2^(n-1) * (1/4:ℝ)^q := by
        obtain ⟨m,hm⟩ : ∃ m, n-1 = m+(q+q) := ⟨n-1-(q+q),by omega⟩
        rw [hm,Nat.add_sub_cancel,pow_add,← two_mul,pow_mul,mul_assoc,← mul_pow]
        norm_num
      rw [← e]
      exact_mod_cast le
    · rw [not_nonempty_iff_eq_empty.mp h]; simp
  have all : ∑ S ∈ P, (heads S q).card ≤
      (P.filter fun S => (heads S q).Nonempty).card + ∑ t : Fin n × Fin n, (K t).card := by
    refine (sum_le_sum fun S _ => one S).trans (le_of_eq ?_)
    rw [sum_add_distrib,sum_comm,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
  have cast : (∑ S ∈ P, ((heads S q).card:ℝ)) ≤
      ((P.filter fun S => (heads S q).Nonempty).card:ℝ) + ∑ t : Fin n × Fin n, ((K t).card:ℝ) := by
    exact_mod_cast all
  refine cast.trans (add_le_add le_rfl ((sum_le_sum fun t _ => pair t).trans_eq ?_))
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

/-- A single list of labels whose mass is too large already breaks the comparison. -/
lemma fail_of {X Y : Finset (Fin n)} (U : Finset (Finset (Fin n)))
    (h : conjugate Y U.card < mass X U) : ¬ Dominates Yᶜ X := by
  intro d
  have := d U
  rw [compl_compl] at this
  exact (not_lt.mpr this) h

lemma size_ge {X : Finset (Fin n)} {i : Fin n} (hi : i ∈ starts X) {a : ℕ} (top : i.val+a ≤ n)
    (free : ∀ t : Fin n, i.val ≤ t.val → t.val+1 < i.val+a → t ∉ X) : a ≤ size X i := by
  obtain ⟨_,_,pos,_,closed⟩ := block hi
  by_contra! h
  let t : Fin n := ⟨i.val+size X i-1,by omega⟩
  have et : t.val = i.val+size X i-1 := rfl
  exact free t (by omega) (by omega) (closed t (by omega) (by omega))

lemma heads_size {X : Finset (Fin n)} {i : Fin n} (hi : i ∈ starts X) (q : ℕ) :
    i ∈ heads X q ↔ q < size X i := by
  obtain ⟨_,top,pos,free,_⟩ := block hi
  constructor
  · intro h
    obtain ⟨_,len,gap⟩ := mem_filter.mp h
    refine size_ge hi (by omega) fun t lo up ht => ?_
    have := gap t ht lo
    omega
  · intro h
    refine mem_filter.mpr ⟨hi,by omega,fun u hu lo => ?_⟩
    by_contra! g
    exact free u lo (by omega) hu

lemma mass_single {X : Finset (Fin n)} (i : Fin n) : mass X {label X i} = size X i := by
  simp only [mass,size,mem_singleton]

/-- A long part violates the comparison with one selected label. -/
lemma heads_fail {X Y : Finset (Fin n)} (hy : Y ⊆ board n) {a : Fin n}
    (h : a ∈ heads X (Y.card+1)) : ¬ Dominates Yᶜ X := by
  refine fail_of {label X a} ?_
  rw [card_singleton,parts_count a.pos hy,mass_single]
  exact (heads_size (mem_filter.mp h).1 _).mp h

/-- Conversely a failure with one label comes from a long part. -/
lemma fail_heads {X Y : Finset (Fin n)} (hy : Y ⊆ board n) (hn : 0 < n)
    {U : Finset (Finset (Fin n))} (hU : U ⊆ labels X) (one : U.card = 1)
    (lt : conjugate Y 1 < mass X U) : (heads X (Y.card+1)).Nonempty := by
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  obtain ⟨i,hi,rfl⟩ := label_start (hU (mem_singleton_self z))
  rw [mass_single,parts_count hn hy] at lt
  exact ⟨i,(heads_size hi _).mpr lt⟩

open scoped Classical in
/-- Sets X with a part longer than the number of parts of Y. -/
noncomputable def long (Y : Finset (Fin n)) :=
  (board n).powerset.filter fun X => (heads X (Y.card+1)).Nonempty

lemma long_size {X Y : Finset (Fin n)} (hx : X ⊆ board n) :
    X ∈ long Y ↔ ∃ i ∈ starts X, Y.card+1 < size X i := by
  constructor
  · intro h
    obtain ⟨_,i,hi⟩ := mem_filter.mp h
    have s := (mem_filter.mp hi).1
    exact ⟨i,s,(heads_size s _).mp hi⟩
  · rintro ⟨i,hi,h⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr hx,i,(heads_size hi _).mpr h⟩

/-- The long parts against the exact first moment. -/
theorem long_bounds (n : ℕ) (hn : 0 < n) :
    ((2*n:ℝ)+1)/3 * 3^(n-1) - 1 - (n:ℝ)^2 * (5/2:ℝ)^(n-1) ≤
        4 * ∑ Y ∈ (board n).powerset, ((long Y).card:ℝ) ∧
      4 * ∑ Y ∈ (board n).powerset, ((long Y).card:ℝ) ≤ ((2*n:ℝ)+1)/3 * 3^(n-1) - 1 := by
  classical
  let P := (board n).powerset
  have first : 4 * (∑ Y ∈ P, ∑ X ∈ P, ((heads X (Y.card+1)).card:ℝ)) + 1 =
      ((2*n:ℝ)+1)/3 * 3^(n-1) := by
    rw [← single_mass n hn]
    congr 2
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro Y _
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro X hX
    rw [singles_heads X (mem_powerset.mp hX) _ hn]
  have up (Y) (_ : Y ∈ P) : ((long Y).card:ℝ) ≤ ∑ X ∈ P, ((heads X (Y.card+1)).card:ℝ) := by
    unfold long
    rw [card_filter,Nat.cast_sum]
    apply sum_le_sum
    intro X _
    split_ifs with h
    · exact_mod_cast card_pos.mpr h
    · exact_mod_cast Nat.zero_le _
  have low : (∑ Y ∈ P, ∑ X ∈ P, ((heads X (Y.card+1)).card:ℝ)) ≤
      (∑ Y ∈ P, ((long Y).card:ℝ)) + (n:ℝ)^2 * (5/2:ℝ)^(n-1) / 4 := by
    calc
      _ ≤ ∑ Y ∈ P, (((long Y).card:ℝ) + (n:ℝ)^2 * 2^(n-1) * (1/4:ℝ)^(Y.card+1)) :=
        sum_le_sum fun Y _ => pair_moment n (Y.card+1)
      _ = _ := by
        have e := sum_pow_mul_eq_add_pow (1/4:ℝ) 1 (board n)
        simp only [one_pow,mul_one,board_card] at e
        rw [sum_add_distrib,← mul_sum]
        simp_rw [pow_succ]
        rw [← sum_mul,e,show (5/2:ℝ) = 2 * (1/4+1) by norm_num,mul_pow]
        ring
  have hi := sum_le_sum up
  constructor <;> linarith

end JointDescents

/-! Long parts on both sides at once. For fixed first positions of the two
parts the number of pairs is a double sum of binomial coefficients with a
Fibonacci recursion. -/
namespace JointDescents
open Finset
open scoped goldenRatio
variable {n : ℕ}

lemma heads_avoid {X : Finset (Fin n)} (hx : X ⊆ board n) {q : ℕ}
    (h : (heads X q).Nonempty) : ∃ i : Fin n, X ∈ avoid n q (room i q) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [avoid,room_card a q (mem_filter.mp ha).2.1]
  simp only [le_refl,ite_true]
  exact mem_powerset.mpr fun u hu => mem_sdiff.mpr
    ⟨hx hu,fun g => disjoint_left.mp (heads_free ha) g hu⟩

open scoped Classical in
/-- Pairs with a long part on both sides. -/
noncomputable def both (n : ℕ) := ∑ Y ∈ (board n).powerset,
  ((board n).powerset.filter fun X =>
    (heads X (Y.card+1)).Nonempty ∧ (heads Y (X.card+1)).Nonempty).card

/-- Choices of two sets of cuts that restrict each other. -/
def mesh (a b : ℕ) : ℕ := ∑ y ∈ range (a+1), ∑ x ∈ range (b+1), (a-y).choose x * (b-x).choose y

lemma mesh_swap (a b : ℕ) : mesh a b = mesh b a := by
  unfold mesh
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Nat.mul_comm _ _

lemma mesh_zero (b : ℕ) : mesh 0 b = 1 := by
  unfold mesh
  simp [sum_range_succ']

lemma mesh_step (a b : ℕ) :
    mesh (a+1) (b+1) = mesh a (b+1) + mesh a b + (b+1).choose (a+1) := by
  have last : ∑ x ∈ range (b+1+1), (a+1-(a+1)).choose x * (b+1-x).choose (a+1) =
      (b+1).choose (a+1) := by
    rw [sum_range_succ']
    simp
  have row (y : ℕ) (hy : y ∈ range (a+1)) :
      ∑ x ∈ range (b+1+1), (a+1-y).choose x * (b+1-x).choose y =
        ∑ x ∈ range (b+1+1), (a-y).choose x * (b+1-x).choose y +
          ∑ x ∈ range (b+1), (a-y).choose x * (b-x).choose y := by
    have := mem_range.mp hy
    rw [show a+1-y = (a-y)+1 by omega,sum_range_succ',sum_range_succ' (n := b+1)]
    simp only [Nat.choose_succ_succ,Nat.add_sub_add_right,Nat.choose_zero_right,Nat.add_mul,
      sum_add_distrib]
    ring
  conv_lhs => rw [mesh,sum_range_succ,last]
  rw [sum_congr rfl row,sum_add_distrib]
  rfl

/-- Growth of the double sum. -/
lemma mesh_bound (a b : ℕ) : (mesh a b:ℝ) + 1 ≤ φ^(a+b+2) := by
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have one := Real.one_lt_goldenRatio
  have base (b : ℕ) : (mesh 0 b:ℝ) + 1 ≤ φ^(0+b+2) := by
    rw [mesh_zero,Nat.zero_add,pow_add,sq]
    have := one_le_pow₀ one.le (n := b)
    push_cast
    nlinarith
  have step (a b : ℕ) (ba : b ≤ a) (h1 : (mesh a (b+1):ℝ) + 1 ≤ φ^(a+(b+1)+2))
      (h2 : (mesh a b:ℝ) + 1 ≤ φ^(a+b+2)) : (mesh (a+1) (b+1):ℝ) + 1 ≤ φ^(a+1+(b+1)+2) := by
    have c : (b+1).choose (a+1) ≤ 1 := by
      rcases ba.eq_or_lt with e|e
      · rw [e,Nat.choose_self]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
    have c' : (((b+1).choose (a+1) : ℕ):ℝ) ≤ 1 := by exact_mod_cast c
    have e : φ^(a+1+(b+1)+2) = φ^(a+(b+1)+2) + φ^(a+b+2) := by
      rw [show a+1+(b+1)+2 = a+b+2+2 by ring,show a+(b+1)+2 = a+b+2+1 by ring,pow_add _ _ 2,sq]
      ring
    rw [mesh_step,e]
    push_cast
    linarith
  have all : ∀ s a b : ℕ, a+b = s → (mesh a b:ℝ) + 1 ≤ φ^(a+b+2) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b h
      rcases a with _|a
      · exact base b
      rcases b with _|b
      · have g := base (a+1)
        rw [Nat.zero_add] at g
        rw [mesh_swap (a+1) 0,Nat.add_zero]
        exact g
      rcases Nat.le_total b a with le|le
      · exact step a b le (ih (a+(b+1)) (by omega) a (b+1) rfl) (ih (a+b) (by omega) a b rfl)
      · have g := step b a le (ih (b+(a+1)) (by omega) b (a+1) rfl) (ih (b+a) (by omega) b a rfl)
        rw [mesh_swap (a+1) (b+1),Nat.add_comm (a+1) (b+1)]
        exact g
  exact all (a+b) a b rfl

/-- One choice of the two starting positions. -/
lemma both_fixed (i j : Fin n) :
    (∑ Y ∈ (board n).powerset, ∑ X ∈ (board n).powerset,
      if X ∈ avoid n (Y.card+1) (room i (Y.card+1)) ∧ Y ∈ avoid n (X.card+1) (room j (X.card+1))
        then (1:ℝ) else 0) ≤ φ^(2*(n-1)) := by
  classical
  let P := (board n).powerset
  let Z := (P ×ˢ P).filter fun p => p.2 ∈ avoid n (p.1.card+1) (room i (p.1.card+1)) ∧
    p.1 ∈ avoid n (p.2.card+1) (room j (p.2.card+1))
  have e : (∑ Y ∈ P, ∑ X ∈ P,
      if X ∈ avoid n (Y.card+1) (room i (Y.card+1)) ∧ Y ∈ avoid n (X.card+1) (room j (X.card+1))
        then (1:ℝ) else 0) = Z.card := by
    rw [← sum_product',sum_boole]
  rw [e]
  have opened {X : Finset (Fin n)} {q : ℕ} {D : Finset (Fin n)} (h : X ∈ avoid n q D) :
      q ≤ D.card ∧ X ⊆ board n \ D := by
    unfold avoid at h
    split_ifs at h with g
    · exact ⟨g,mem_powerset.mp h⟩
    · simp at h
  have sub (a : Fin n) (q : ℕ) : room a q ⊆ board n := filter_subset _ _
  have cap (a : Fin n) (q : ℕ) : (room a q).card ≤ n-1 := by
    rw [← board_card n]; exact card_le_card (sub a q)
  rcases Nat.lt_or_ge n 2 with small|large
  · have : Z = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      have h := (opened (mem_filter.mp hp).2.1).1
      have := cap i (p.1.card+1)
      omega
    rw [this,card_empty,Nat.cast_zero]
    have := Real.goldenRatio_pos
    positivity
  obtain ⟨r,rfl⟩ : ∃ r, n = r+2 := ⟨n-2,by omega⟩
  have maps : ∀ p ∈ Z, (p.1.card,p.2.card) ∈ range (r+1) ×ˢ range (r+1) := by
    intro p hp
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
    have a := (opened h1).1
    have b := (opened h2).1
    have := cap i (p.1.card+1)
    have := cap j (p.2.card+1)
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega),mem_range.mpr (by dsimp only; omega)⟩
  have fibre (z : ℕ × ℕ) (hz : z ∈ range (r+1) ×ˢ range (r+1)) :
      (Z.filter fun p => (p.1.card,p.2.card) = z).card ≤
        (r-z.1).choose z.2 * (r-z.2).choose z.1 := by
    by_cases big : z.1+1 ≤ (room i (z.1+1)).card ∧ z.2+1 ≤ (room j (z.2+1)).card
    · have cover : (Z.filter fun p => (p.1.card,p.2.card) = z) ⊆
          powersetCard z.1 (board (r+2) \ room j (z.2+1)) ×ˢ
            powersetCard z.2 (board (r+2) \ room i (z.1+1)) := by
        intro p hp
        obtain ⟨hZ,rfl⟩ := mem_filter.mp hp
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hZ
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨(opened h2).2,rfl⟩,
          mem_powersetCard.mpr ⟨(opened h1).2,rfl⟩⟩
      refine (card_le_card cover).trans ?_
      rw [card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset (sub _ _),
        card_sdiff_of_subset (sub _ _),board_card,Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega))
    · have : (Z.filter fun p => (p.1.card,p.2.card) = z) = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨hZ,rfl⟩ := mem_filter.mp hp
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hZ
        exact big ⟨(opened h1).1,(opened h2).1⟩
      rw [this,card_empty]
      exact Nat.zero_le _
  have count : Z.card ≤ mesh r r := by
    rw [card_eq_sum_card_fiberwise maps]
    exact (sum_le_sum fibre).trans_eq (by rw [sum_product]; rfl)
  have b := mesh_bound r r
  rw [show r+r+2 = 2*(r+2-1) by omega] at b
  have : (Z.card:ℝ) ≤ mesh r r := by exact_mod_cast count
  linarith

theorem both_total (n : ℕ) : (both n:ℝ) ≤ (n:ℝ)^2 * φ^(2*(n-1)) := by
  classical
  let P := (board n).powerset
  let I (i j : Fin n) (Y X : Finset (Fin n)) : ℝ :=
    if X ∈ avoid n (Y.card+1) (room i (Y.card+1)) ∧ Y ∈ avoid n (X.card+1) (room j (X.card+1))
      then 1 else 0
  have one (Y) (hY : Y ∈ P) (X) (hX : X ∈ P) :
      (if (heads X (Y.card+1)).Nonempty ∧ (heads Y (X.card+1)).Nonempty then (1:ℝ) else 0) ≤
        ∑ i, ∑ j, I i j Y X := by
    have pos (i j) : 0 ≤ I i j Y X := by dsimp only [I]; split_ifs <;> norm_num
    split_ifs with h
    · obtain ⟨i,hi⟩ := heads_avoid (mem_powerset.mp hX) h.1
      obtain ⟨j,hj⟩ := heads_avoid (mem_powerset.mp hY) h.2
      calc
        (1:ℝ) = I i j Y X := by simp only [I,hi,hj,and_self,ite_true]
        _ ≤ ∑ j, I i j Y X := single_le_sum (fun j _ => pos i j) (mem_univ j)
        _ ≤ _ := single_le_sum (f := fun i => ∑ j, I i j Y X)
          (fun i _ => sum_nonneg fun j _ => pos i j) (mem_univ i)
    · exact sum_nonneg fun i _ => sum_nonneg fun j _ => pos i j
  have e : (both n:ℝ) = ∑ Y ∈ P, ∑ X ∈ P,
      if (heads X (Y.card+1)).Nonempty ∧ (heads Y (X.card+1)).Nonempty then (1:ℝ) else 0 := by
    unfold both
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro Y _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [e]
  calc
    _ ≤ ∑ Y ∈ P, ∑ X ∈ P, ∑ i, ∑ j, I i j Y X :=
      sum_le_sum fun Y hY => sum_le_sum fun X hX => one Y hY X hX
    _ = ∑ i, ∑ j, ∑ Y ∈ P, ∑ X ∈ P, I i j Y X := by
      simp_rw [sum_comm (s := P) (t := (univ : Finset (Fin n)))]
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, φ^(2*(n-1)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => both_fixed i j
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end JointDescents
