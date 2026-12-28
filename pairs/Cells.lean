import Parts
import Moments
import Mathlib.Data.Finset.Interval

/-! Failures with exactly two parts, counted by cells. A cell fixes the first
part completely, the start of the second one and a lower bound for its length. -/
namespace JointDescents
open Finset
variable {n : ℕ}

lemma size_eq {X : Finset (Fin n)} {i : Fin n} (hi : i ∈ starts X) {a : ℕ} (ha : 0 < a)
    (free : ∀ t : Fin n, i.val ≤ t.val → t.val+1 < i.val+a → t ∉ X)
    (cut : ∃ t ∈ X, t.val+1 = i.val+a) : size X i = a := by
  obtain ⟨_,top,pos,open',closed⟩ := block hi
  obtain ⟨c,hc,ec⟩ := cut
  rcases lt_trichotomy (size X i) a with h|h|h
  · let t : Fin n := ⟨i.val+size X i-1,by omega⟩
    have et : t.val = i.val+size X i-1 := rfl
    exact (free t (by omega) (by omega) (closed t (by omega) (by omega))).elim
  · exact h
  · exact (open' c (by omega) (by omega) hc).elim

lemma mass_pair {X : Finset (Fin n)} {i j : Fin n} (hi : i ∈ starts X) (hj : j ∈ starts X)
    (ne : i ≠ j) : mass X {label X i,label X j} = size X i + size X j := by
  rw [← by_runs,sum_pair fun e => ne (starts_injective X hi hj e)]
  rfl

lemma two_pair {X Y : Finset (Fin n)} (h : X ∈ two Y) : ∃ i ∈ starts X, ∃ j ∈ starts X,
    i < j ∧ conjugate Y 2 < size X i + size X j := by
  classical
  obtain ⟨_,U,hU,two,lt⟩ := mem_filter.mp h
  obtain ⟨y,z,ne,rfl⟩ := card_eq_two.mp two
  obtain ⟨i,hi,rfl⟩ := label_start (hU (mem_insert_self _ _))
  obtain ⟨j,hj,rfl⟩ := label_start (hU (mem_insert_of_mem (mem_singleton_self _)))
  have ij : i ≠ j := fun e => ne (e ▸ rfl)
  rw [mass_pair hi hj ij] at lt
  rcases lt_or_gt_of_ne ij with l|l
  · exact ⟨i,hi,j,hj,l,lt⟩
  · exact ⟨j,hj,i,hi,l,by omega⟩

lemma pair_two {X Y : Finset (Fin n)} (hx : X ⊆ board n) {i j : Fin n} (hi : i ∈ starts X)
    (hj : j ∈ starts X) (ne : i ≠ j) (h : conjugate Y 2 < size X i + size X j) : X ∈ two Y := by
  classical
  refine mem_filter.mpr ⟨mem_powerset.mpr hx,{label X i,label X j},?_,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_image_of_mem _ (mem_univ _)
    · rw [mem_singleton.mp hz]; exact mem_image_of_mem _ (mem_univ _)
  · exact card_pair fun e => ne (starts_injective X hi hj e)
  · rwa [mass_pair hi hj ne]

/-- Three parts of total length more than 2 B₂ − B₁ break a comparison. -/
lemma three_many {X Y : Finset (Fin n)} (hn : 9 ≤ n) (hx : X ⊆ board n) {i j k : Fin n}
    (hi : i ∈ starts X) (hj : j ∈ starts X) (hk : k ∈ starts X) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k)
    (h : 2 * conjugate Y 2 < conjugate Y 1 + size X i + size X j + size X k) : X ∈ many Y := by
  classical
  have dij : label X i ≠ label X j := fun e => ij (starts_injective X hi hj e)
  have dik : label X i ≠ label X k := fun e => ik (starts_injective X hi hk e)
  have djk : label X j ≠ label X k := fun e => jk (starts_injective X hj hk e)
  have c := conjugate_concave Y 1
  have out : label X i ∉ ({label X j,label X k} : Finset _) := by simp [dij,dik]
  have three : ({label X i,label X j,label X k} : Finset _).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,dij,dik,djk,rfl⟩
  refine mem_filter.mpr ⟨mem_powerset.mpr hx,3,le_rfl,Nat.le_sqrt.mpr (by omega),
    {label X i,label X j,label X k},?_,three,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)
  · rw [← by_runs,sum_insert out,sum_pair djk]
    change _ < size X i + (size X j + size X k)
    simp only [show 1+2 = 3 from rfl,show 1+1 = 2 from rfl] at c
    omega

/-- Gaps that a cell excludes: a−1 inside the first part and m−a inside the second. -/
def inner (n m s a t : ℕ) : Finset (Fin n) :=
  univ.filter fun g => (s ≤ g.val ∧ g.val+1 < s+a) ∨ (t+a ≤ g.val ∧ g.val < t+m)

/-- Gaps that an interior cell contains. -/
def walls (n s a t : ℕ) : Finset (Fin n) :=
  univ.filter fun g => g.val+1 = s ∨ g.val+1 = s+a ∨ g.val+1 = t+a

def loose (n m s a t : ℕ) : Finset (Finset (Fin n)) := (board n \ inner n m s a t).powerset

def cell (n m s a t : ℕ) : Finset (Finset (Fin n)) :=
  Finset.Icc (walls n s a t) (board n \ inner n m s a t)

lemma loose_card {m s a t : ℕ} (ha : 0 < a) (am : a ≤ m) (st : s ≤ t) (tn : t+m < n) :
    (board n \ inner n m s a t).card = n-m := by
  have sub : inner n m s a t ⊆ board n := by
    intro g hg
    have := (mem_filter.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have e : inner n m s a t = (univ.filter fun g : Fin n => s ≤ g.val ∧ g.val < s+a-1) ∪
      (univ.filter fun g : Fin n => t+a ≤ g.val ∧ g.val < t+m) := by
    ext g
    simp only [inner,mem_filter,mem_univ,true_and,mem_union]
    omega
  have dis : Disjoint (univ.filter fun g : Fin n => s ≤ g.val ∧ g.val < s+a-1)
      (univ.filter fun g : Fin n => t+a ≤ g.val ∧ g.val < t+m) :=
    disjoint_filter.mpr fun g _ h1 h2 => by omega
  rw [card_sdiff_of_subset sub,board_card,e,card_union_of_disjoint dis,
    span_card _ _ (by omega),span_card _ _ (by omega)]
  omega

lemma cell_card {m s a t : ℕ} (ha : 0 < a) (am : a ≤ m) (hs : 0 < s) (st : s < t)
    (tn : t+m < n) : 8 * (cell n m s a t).card = 2^(n-m) := by
  have sub : walls n s a t ⊆ board n \ inner n m s a t := by
    intro g hg
    have := (mem_filter.mp hg).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,fun h => ?_⟩
    have := (mem_filter.mp h).2
    omega
  have three : (walls n s a t).card = 3 := by
    let x : Fin n := ⟨s-1,by omega⟩
    let y : Fin n := ⟨s+a-1,by omega⟩
    let z : Fin n := ⟨t+a-1,by omega⟩
    have ex : x.val = s-1 := rfl
    have ey : y.val = s+a-1 := rfl
    have ez : z.val = t+a-1 := rfl
    refine card_eq_three.mpr ⟨x,y,z,fun e => ?_,fun e => ?_,fun e => ?_,?_⟩
    · have := congrArg Fin.val e; omega
    · have := congrArg Fin.val e; omega
    · have := congrArg Fin.val e; omega
    · ext g
      simp only [walls,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff]
      omega
  unfold cell
  rw [card_Icc_finset sub,loose_card ha am st.le tn,three]
  obtain ⟨r,hr⟩ : ∃ r, n-m = r+3 := ⟨n-m-3,by omega⟩
  rw [hr,Nat.add_sub_cancel,pow_add]
  ring

/-- What membership in an interior cell means. -/
lemma cell_parts {X : Finset (Fin n)} {m s a t : ℕ} (ha : 0 < a) (am : a ≤ m) (hs : 0 < s)
    (st : s < t) (tn : t+m < n) (h : X ∈ cell n m s a t) :
    X ⊆ board n ∧ ∃ i ∈ starts X, ∃ j ∈ starts X, i.val = s ∧ size X i = a ∧ j.val = t+a ∧
      m < a + size X j := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
  have free (g : Fin n) (hg : (s ≤ g.val ∧ g.val+1 < s+a) ∨ (t+a ≤ g.val ∧ g.val < t+m)) :
      g ∉ X := fun hX => (mem_sdiff.mp (hi hX)).2 (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have cut (g : Fin n) (hg : g.val+1 = s ∨ g.val+1 = s+a ∨ g.val+1 = t+a) : g ∈ X :=
    lo (mem_filter.mpr ⟨mem_univ _,hg⟩)
  let i : Fin n := ⟨s,by omega⟩
  let j : Fin n := ⟨t+a,by omega⟩
  let c : Fin n := ⟨s+a-1,by omega⟩
  have ei : i.val = s := rfl
  have ej : j.val = t+a := rfl
  have ec : c.val = s+a-1 := rfl
  have si : i ∈ starts X := mem_filter.mpr ⟨mem_univ _,fun g hg => cut g (by omega)⟩
  have sj : j ∈ starts X := mem_filter.mpr ⟨mem_univ _,fun g hg => cut g (by omega)⟩
  refine ⟨fun g hg => (mem_sdiff.mp (hi hg)).1,i,si,j,sj,rfl,?_,rfl,?_⟩
  · exact size_eq si ha (fun g x y => free g (by omega)) ⟨c,cut c (by omega),by omega⟩
  · have := size_ge sj (a := m-a+1) (by omega) fun g x y => free g (by omega)
    omega

lemma apart {X : Finset (Fin n)} {i j : Fin n} (hi : i ∈ starts X) (hj : j ∈ starts X)
    (ij : i < j) : i.val + size X i ≤ j.val := by
  by_contra! h
  exact ij.ne (starts_injective X hi hj (((block hi).1 j).mpr ⟨by omega,h⟩).symm)

lemma loose_mem {X : Finset (Fin n)} (hx : X ⊆ board n) {i j : Fin n} (hi : i ∈ starts X)
    (hj : j ∈ starts X) (ij : i < j) {m : ℕ} (h : m < size X i + size X j) :
    X ∈ loose n m i.val (size X i) (j.val - size X i) := by
  have g1 := (block hi).2.2.2.1
  have g2 := (block hj).2.2.2.1
  have ap := apart hi hj ij
  refine mem_powerset.mpr fun g hg => mem_sdiff.mpr ⟨hx hg,fun f => ?_⟩
  rcases (mem_filter.mp f).2 with ⟨x,y⟩|⟨x,y⟩
  · exact g1 g x y hg
  · exact g2 g (by omega) (by omega) hg

lemma cell_mem {X : Finset (Fin n)} (hx : X ⊆ board n) {i j : Fin n} (hi : i ∈ starts X)
    (hj : j ∈ starts X) (ij : i < j) {m : ℕ} (h : m < size X i + size X j) :
    X ∈ cell n m i.val (size X i) (j.val - size X i) := by
  have ap := apart hi hj ij
  refine Finset.mem_Icc.mpr ⟨fun g hg => ?_,mem_powerset.mp (loose_mem hx hi hj ij h)⟩
  rcases (mem_filter.mp hg).2 with e|e|e
  · exact (mem_filter.mp hi).2 g e
  · exact (block hi).2.2.2.2 g e (by omega)
  · exact (mem_filter.mp hj).2 g (by omega)

end JointDescents

/-! The number of masks X that fail against Y with two parts and with no
single part, up to an error of order n² 2^far. -/
namespace JointDescents
open Finset
variable {n : ℕ}

/-- Pairs of positions 0 < s < t < f. -/
def steps (f : ℕ) : Finset (ℕ × ℕ) :=
  (range f ×ˢ range f).filter fun p => 0 < p.1 ∧ p.1 < p.2

lemma steps_card (f : ℕ) (hf : 1 ≤ f) : 2 * (steps f).card + 3 * f = f^2 + 2 := by
  have e : (steps f).card = ∑ t ∈ range f, (t-1) := by
    unfold steps
    rw [card_filter,sum_product_right]
    refine sum_congr rfl fun t ht => ?_
    rw [← card_filter]
    have : (range f).filter (fun s => 0 < s ∧ s < t) = Finset.Ico 1 t := by
      ext s
      simp only [mem_filter,mem_range,Finset.mem_Ico]
      have := mem_range.mp ht
      omega
    rw [this,Nat.card_Ico]
  rw [e]
  clear e
  induction f, hf using Nat.le_induction with
  | base => simp
  | succ f hf ih =>
    rw [sum_range_succ]
    have : (f+1)^2 = f^2+2*f+1 := by ring
    omega

lemma steps_le (f : ℕ) : (steps f).card ≤ f*f :=
  (card_filter_le _ _).trans (by simp)

open scoped Classical in
/-- Failures with two parts that are no failures with one part. -/
noncomputable def rest (Y : Finset (Fin n)) := two Y \ long Y

theorem rest_upper (Y : Finset (Fin n)) (hn : 0 < n) (hy : Y ⊆ board n) (u f : ℕ)
    (hu : u + conjugate Y 2 = 2*(Y.card+1)) (hf : conjugate Y 2 + f = n) :
    8 * (rest Y).card ≤ (u * (steps f).card + 16*(u*f)) * 2^f := by
  classical
  obtain ⟨lo,_⟩ := single_range hn hy
  generalize hm : conjugate Y 2 = m at *
  generalize hp : Y.card+1 = p at *
  have em : n-m = f := by omega
  let I := range u ×ˢ steps f
  let K := range u ×ˢ range f
  let A (x : ℕ × ℕ × ℕ) := cell n m x.2.1 (m-p+1+x.1) x.2.2
  let B (x : ℕ × ℕ) := loose n m 0 (m-p+1+x.1) x.2
  let C (x : ℕ × ℕ) := loose n m x.2 (m-p+1+x.1) x.2
  have cover : rest Y ⊆ I.biUnion A ∪ (K.biUnion B ∪ K.biUnion C) := by
    intro X hX
    obtain ⟨ht,hl⟩ := mem_sdiff.mp hX
    have hx := mem_powerset.mp (mem_filter.mp ht).1
    obtain ⟨i,hi,j,hj,ij,big⟩ := two_pair ht
    rw [hm] at big
    have short (k) (hk : k ∈ starts X) : size X k ≤ p := by
      by_contra! g
      exact hl ((long_size hx).mpr ⟨k,hk,by omega⟩)
    have b1 := short i hi
    have b2 := short j hj
    have ap := apart hi hj ij
    have top := (block hj).2.1
    let e := size X i - (m-p+1)
    have ee : m-p+1+e = size X i := by simp only [e]; omega
    have eu : e < u := by omega
    have tf : j.val - size X i < f := by omega
    by_cases z : i.val = 0
    · refine mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
        ⟨(e,j.val-size X i),mem_product.mpr ⟨mem_range.mpr eu,mem_range.mpr tf⟩,?_⟩))
      have := loose_mem hx hi hj ij big
      simp only [B,ee]
      rwa [z] at this
    by_cases w : i.val = j.val - size X i
    · refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        ⟨(e,j.val-size X i),mem_product.mpr ⟨mem_range.mpr eu,mem_range.mpr tf⟩,?_⟩))
      have := loose_mem hx hi hj ij big
      simp only [C,ee]
      rwa [w] at this
    · refine mem_union_left _ (mem_biUnion.mpr ⟨(e,i.val,j.val-size X i),
        mem_product.mpr ⟨mem_range.mpr eu,mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr ?_,mem_range.mpr tf⟩,?_⟩⟩,?_⟩)
      · dsimp only; omega
      · dsimp only; omega
      · simp only [A,ee]
        exact cell_mem hx hi hj ij big
  have cA : ∑ x ∈ I, 8 * (A x).card = u * (steps f).card * 2^f := by
    rw [sum_congr rfl (g := fun _ => 2^f)]
    · simp [I]
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_product.mp hx
      obtain ⟨h3,h4,h5⟩ := mem_filter.mp h2
      have h6 := mem_range.mp (mem_product.mp h3).2
      have h7 := mem_range.mp h1
      rw [← em]
      exact cell_card (by omega) (by omega) h4 h5 (by omega)
  have cB : ∑ x ∈ K, (B x).card = u * f * 2^f := by
    rw [sum_congr rfl (g := fun _ => 2^f)]
    · simp [K]
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_product.mp hx
      have h6 := mem_range.mp h2
      have h7 := mem_range.mp h1
      rw [← em]
      simp only [B,loose]
      rw [card_powerset,loose_card (by omega) (by omega) (by omega) (by omega)]
  have cC : ∑ x ∈ K, (C x).card = u * f * 2^f := by
    rw [sum_congr rfl (g := fun _ => 2^f)]
    · simp [K]
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_product.mp hx
      have h6 := mem_range.mp h2
      have h7 := mem_range.mp h1
      rw [← em]
      simp only [C,loose]
      rw [card_powerset,loose_card (by omega) (by omega) (by omega) (by omega)]
  have total : (rest Y).card ≤ ∑ x ∈ I, (A x).card + (∑ x ∈ K, (B x).card + ∑ x ∈ K, (C x).card) :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))))
  calc
    _ ≤ 8 * (∑ x ∈ I, (A x).card + (∑ x ∈ K, (B x).card + ∑ x ∈ K, (C x).card)) :=
      Nat.mul_le_mul_left 8 total
    _ = ∑ x ∈ I, 8 * (A x).card + 8 * (∑ x ∈ K, (B x).card + ∑ x ∈ K, (C x).card) := by
      rw [Nat.mul_add,mul_sum]
    _ = _ := by rw [cA,cB,cC]; ring

theorem rest_lower (Y : Finset (Fin n)) (hn : 9 ≤ n) (hy : Y ⊆ board n) (u f : ℕ)
    (hu : u + conjugate Y 2 = 2*(Y.card+1)) (hf : conjugate Y 2 + f = n) :
    (u * (steps f).card * 2^f : ℝ) ≤
      8 * ((rest Y).card + n^3 * (many Y).card + (steps f).card * 2^f) := by
  classical
  obtain ⟨lo,_⟩ := single_range (by omega) hy
  have width := parts_count (by omega : 0 < n) hy
  have triple {X : Finset (Fin n)} (hx : X ⊆ board n) (nm : X ∉ many Y) {i j k : Fin n}
      (hi : i ∈ starts X) (hj : j ∈ starts X) (hk : k ∈ starts X) (ij : i ≠ j) (ik : i ≠ k)
      (jk : j ≠ k) (h : 2 * conjugate Y 2 < Y.card + 1 + size X i + size X j + size X k) :
      False :=
    nm (three_many hn hx hi hj hk ij ik jk (by rwa [width]))
  have wide_long {X : Finset (Fin n)} (hx : X ⊆ board n) :
      X ∈ long Y ↔ ∃ i ∈ starts X, Y.card+1 < size X i := long_size hx
  generalize hm : conjugate Y 2 = m at *
  generalize hp : Y.card+1 = p at *
  have em : n-m = f := by omega
  let I := range u ×ˢ steps f
  let A (x : ℕ × ℕ × ℕ) := cell n m x.2.1 (m-p+1+x.1) x.2.2
  let W (x : ℕ × ℕ × ℕ) : Finset (Finset (Fin n)) :=
    if x.2.2 + (m-p+1+x.1) + p < n then loose n (m-p+1+x.1+p) x.2.1 (m-p+1+x.1) x.2.2 else ∅
  let P := (board n).powerset
  have inside (x) (hx : x ∈ I) : x.1 < u ∧ 0 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 < f := by
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨h3,h4,h5⟩ := mem_filter.mp h2
    exact ⟨mem_range.mp h1,h4,h5,mem_range.mp (mem_product.mp h3).2⟩
  have parts (x) (hx : x ∈ I) (X) (h : X ∈ A x) := by
    obtain ⟨a,b,c,d⟩ := inside x hx
    exact cell_parts (n := n) (m := m) (s := x.2.1) (a := m-p+1+x.1) (t := x.2.2)
      (by omega) (by omega) b c (by omega) h
  have each (X) (_ : X ∈ P) : (∑ x ∈ I, if X ∈ A x then (1:ℝ) else 0) ≤
      (if X ∈ rest Y then 1 else 0) + n^3 * (if X ∈ many Y then 1 else 0) +
        ∑ x ∈ I, if X ∈ W x then (1:ℝ) else 0 := by
    have p1 : (0:ℝ) ≤ if X ∈ rest Y then 1 else 0 := by split_ifs <;> norm_num
    have p2 : (0:ℝ) ≤ n^3 * (if X ∈ many Y then 1 else 0) := by split_ifs <;> positivity
    have p3 : (0:ℝ) ≤ ∑ x ∈ I, if X ∈ W x then (1:ℝ) else 0 :=
      sum_nonneg fun x _ => by split_ifs <;> norm_num
    by_cases hM : X ∈ many Y
    · have le : (∑ x ∈ I, if X ∈ A x then (1:ℝ) else 0) ≤ n^3 := by
        refine (sum_le_card_nsmul I _ 1 fun x _ => by split_ifs <;> norm_num).trans ?_
        rw [nsmul_eq_mul,mul_one]
        have c : I.card ≤ n*(n*n) := by
          simp only [I,card_product,card_range]
          exact Nat.mul_le_mul (by omega) ((steps_le f).trans (Nat.mul_le_mul (by omega) (by omega)))
        calc
          (I.card:ℝ) ≤ ((n*(n*n):ℕ):ℝ) := by exact_mod_cast c
          _ = _ := by push_cast; ring
      simp only [hM,ite_true,mul_one] at p2 ⊢
      linarith
    by_cases hL : X ∈ long Y
    · have point (x) (hx : x ∈ I) : (if X ∈ A x then (1:ℝ) else 0) ≤
          if X ∈ W x then (1:ℝ) else 0 := by
        by_cases h : X ∈ A x
        · obtain ⟨a,b,c,d⟩ := inside x hx
          obtain ⟨hX,i,hi,j,hj,ei,si,ej,sj⟩ := parts x hx X h
          obtain ⟨k,hk,sk⟩ := (wide_long hX).mp hL
          have ij : i < j := by omega
          have ki : i ≠ k := by rintro rfl; omega
          have kj : k = j := by
            by_contra ne
            exact triple hX hM hi hj hk ij.ne ki (Ne.symm ne) (by omega)
          subst kj
          have top := (block hj).2.1
          have mem := loose_mem hX hi hj ij (m := m-p+1+x.1+p) (by omega)
          have t : k.val - size X i = x.2.2 := by omega
          rw [t,ei,si] at mem
          have : X ∈ W x := by
            simp only [W]
            rw [ite_eq_left (by omega)]
            exact mem
          simp only [h,this,ite_true,le_refl]
        · simp only [h,ite_false]
          split_ifs <;> norm_num
      have := sum_le_sum point
      linarith
    · have short (hX : X ⊆ board n) (k) (hk : k ∈ starts X) : size X k ≤ p := by
        by_contra! g
        exact hL ((wide_long hX).mpr ⟨k,hk,g⟩)
      have one : (I.filter fun x => X ∈ A x).card ≤ 1 := by
        refine card_le_one.mpr fun x hx y hy => ?_
        obtain ⟨hxI,hxA⟩ := mem_filter.mp hx
        obtain ⟨hyI,hyA⟩ := mem_filter.mp hy
        obtain ⟨a,b,c,d⟩ := inside x hxI
        obtain ⟨a',b',c',d'⟩ := inside y hyI
        obtain ⟨hX,i,hi,j,hj,ei,si,ej,sj⟩ := parts x hxI X hxA
        obtain ⟨_,i',hi',j',hj',ei',si',ej',sj'⟩ := parts y hyI X hyA
        have ij : i < j := by omega
        have ij' : i' < j' := by omega
        have b1 := short hX i hi
        have b2 := short hX j hj
        have b3 := short hX i' hi'
        have b4 := short hX j' hj'
        have same : i = i' := by
          by_contra ne
          by_cases e : i' = j
          · subst e
            exact triple hX hM hi hj hj' ij.ne (by omega) ij'.ne (by omega)
          · exact triple hX hM hi hj hi' ij.ne ne (Ne.symm e) (by omega)
        subst same
        have same : j = j' := by
          by_contra ne
          exact triple hX hM hi hj hj' ij.ne ij'.ne ne (by omega)
        subst same
        refine Prod.ext (by omega) (Prod.ext (by omega) (by omega))
      have le : (∑ x ∈ I, if X ∈ A x then (1:ℝ) else 0) ≤ if X ∈ rest Y then 1 else 0 := by
        rw [sum_boole]
        by_cases ne : (I.filter fun x => X ∈ A x).Nonempty
        · obtain ⟨x,hx⟩ := ne
          obtain ⟨hxI,hxA⟩ := mem_filter.mp hx
          obtain ⟨a,b,c,d⟩ := inside x hxI
          obtain ⟨hX,i,hi,j,hj,ei,si,ej,sj⟩ := parts x hxI X hxA
          have : X ∈ rest Y := mem_sdiff.mpr
            ⟨pair_two hX hi hj (by intro e; subst e; omega) (by omega),hL⟩
          simp only [this,ite_true]
          exact_mod_cast one
        · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
          exact p1
      linarith
  have sum := sum_le_sum each
  have count (g : Finset (Finset (Fin n))) (sub : g ⊆ P) :
      ∑ X ∈ P, (if X ∈ g then (1:ℝ) else 0) = g.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,mul_one]
  have sA (x) (hx : x ∈ I) : A x ⊆ P := fun X hX => mem_powerset.mpr (parts x hx X hX).1
  have sW (x) : W x ⊆ P := by
    simp only [W]
    split_ifs
    · exact powerset_mono.mpr sdiff_subset
    · exact empty_subset _
  rw [sum_comm,sum_congr rfl fun x hx => count (A x) (sA x hx)] at sum
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,
    count (rest Y) (sdiff_subset.trans (filter_subset _ _)),
    count (many Y) (filter_subset _ _)] at sum
  rw [sum_comm (s := P),sum_congr rfl fun x _ => count (W x) (sW x)] at sum
  have cA : ∑ x ∈ I, 8 * ((A x).card:ℝ) = u * (steps f).card * 2^f := by
    rw [sum_congr rfl (g := fun _ => (2:ℝ)^f)]
    · simp [I]
    · intro x hx
      obtain ⟨a,b,c,d⟩ := inside x hx
      rw [← em]
      have : 8 * (A x).card = 2^(n-m) := cell_card (by omega) (by omega) b c (by omega)
      exact_mod_cast this
  have cW (x) (hx : x ∈ I) : ((W x).card:ℝ) ≤ 2^f * ((1/2:ℝ)^x.1 * (1/2)) := by
    obtain ⟨a,b,c,d⟩ := inside x hx
    simp only [W]
    split_ifs with h
    · rw [loose,card_powerset,loose_card (by omega) (by omega) c.le (by omega)]
      obtain ⟨r,hr⟩ : ∃ r, f = r + (x.1 + 1) := ⟨f-(x.1+1),by omega⟩
      rw [show n-(m-p+1+x.1+p) = r by omega,hr,← pow_succ,pow_add,mul_assoc,← mul_pow]
      norm_num
    · rw [card_empty,Nat.cast_zero]; positivity
  have tW : ∑ x ∈ I, ((W x).card:ℝ) ≤ (steps f).card * 2^f := by
    refine (sum_le_sum cW).trans ?_
    rw [← mul_sum,← sum_mul]
    have : ∑ x ∈ I, (1/2:ℝ)^x.1 = (steps f).card * ∑ e ∈ range u, (1/2:ℝ)^e := by
      simp only [I]
      rw [sum_product,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      dsimp only
      rw [sum_const,nsmul_eq_mul]
    rw [this]
    have g := sum_geometric_two_le u
    have := mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ (steps f).card * 2^f by positivity)
    linarith
  rw [← cA,← mul_sum]
  linarith

/-- Both counts in one estimate. -/
theorem rest_count (Y : Finset (Fin n)) (hn : 9 ≤ n) (hy : Y ⊆ board n) :
    |((rest Y).card:ℝ) - 2^(far Y 2 (n-1)).card *
        ((2*(Y.card+1) - conjugate Y 2) * ((far Y 2 (n-1)).card:ℝ)^2) / 16| ≤
      3 * (n:ℝ)^2 * 2^(far Y 2 (n-1)).card + n^3 * (many Y).card := by
  have hf := capped Y 2
  obtain ⟨lo,hi⟩ := single_range (by omega) hy
  obtain ⟨u,hu⟩ : ∃ u, u + conjugate Y 2 = 2*(Y.card+1) := ⟨2*(Y.card+1)-conjugate Y 2,by omega⟩
  have up := rest_upper Y (by omega) hy u _ hu hf
  have low := rest_lower Y hn hy u _ hu hf
  have eu : (2*((Y.card:ℝ)+1) - conjugate Y 2) = u := by
    have : (u:ℝ) + conjugate Y 2 = 2*(Y.card+1) := by exact_mod_cast hu
    linarith
  rw [eu]
  have un : u ≤ n := by omega
  have fn : (far Y 2 (n-1)).card ≤ n := by omega
  generalize (far Y 2 (n-1)).card = f at *
  generalize (many Y).card = M at *
  have up' : 8 * ((rest Y).card:ℝ) ≤ (u * (steps f).card + 16*(u*f)) * 2^f := by exact_mod_cast up
  generalize ((rest Y).card:ℝ) = R at *
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have u0 : (0:ℝ) ≤ u := Nat.cast_nonneg _
  have f0 : (0:ℝ) ≤ f := Nat.cast_nonneg _
  have un' : (u:ℝ) ≤ n := by exact_mod_cast un
  have fn' : (f:ℝ) ≤ n := by exact_mod_cast fn
  have T : (0:ℝ) < 2^f := by positivity
  have uf : (u:ℝ)*f ≤ n^2 := by nlinarith
  have uf0 : (0:ℝ) ≤ u*f := mul_nonneg u0 f0
  have sq : ((steps f).card:ℝ) ≤ n^2 := by
    have : ((steps f).card:ℝ) ≤ f*f := by exact_mod_cast steps_le f
    nlinarith
  have gap : |(u:ℝ) * (steps f).card - u*f^2/2| ≤ (3/2:ℝ) * (u*f) := by
    rcases Nat.eq_zero_or_pos f with z|z
    · subst z; simp [steps]
    · have c := steps_card f z
      have c' : 2 * ((steps f).card:ℝ) + 3*f = f^2+2 := by exact_mod_cast c
      have f1 : (1:ℝ) ≤ f := by exact_mod_cast z
      have e : (u:ℝ) * (steps f).card - u*f^2/2 = u * (1 - 3/2*f) := by
        linear_combination (u:ℝ)/2 * c'
      rw [e,abs_mul,abs_of_nonneg u0]
      have : |1 - 3/2*(f:ℝ)| ≤ (3/2:ℝ)*f := abs_le.mpr ⟨by linarith,by linarith⟩
      calc
        _ ≤ (u:ℝ) * (3/2*f) := mul_le_mul_of_nonneg_left this u0
        _ = _ := by ring
  obtain ⟨g1,g2⟩ := abs_le.mp gap
  have g1' := mul_le_mul_of_nonneg_right g1 T.le
  have g2' := mul_le_mul_of_nonneg_right g2 T.le
  have s1 := mul_le_mul_of_nonneg_right uf T.le
  have s2 := mul_le_mul_of_nonneg_right sq T.le
  have m0 : (0:ℝ) ≤ n^3 * M := by positivity
  refine abs_le.mpr ⟨?_,?_⟩ <;> nlinarith

end JointDescents

/-! Failures with two parts of X against a mask Y that itself has a part longer
than half of |X|. They are exponentially rarer. -/
namespace JointDescents
open Finset
variable {n : ℕ}

open scoped Classical in
/-- Masks without cuts in I, with weight 1.9 per far position. -/
lemma held (I : Finset (Fin n)) (k : ℕ) (hk : k < n) :
    ∑ S ∈ (firstGaps n k).powerset, (19/10:ℝ)^(far S 2 k).card *
      (if Disjoint S I then (if quiet S k 1 then 31/20 else 1) else 0) ≤
        ∏ j ∈ firstGaps n k, if j ∈ I then (19/10:ℝ) else 51/20 := by
  induction k with
  | zero =>
    have e : firstGaps n 0 = ∅ := by simp [firstGaps]
    have f : (far (∅ : Finset (Fin n)) 2 0) = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro p _ ⟨a,b,_⟩
      omega
    have q : ¬ quiet (∅ : Finset (Fin n)) 0 1 := fun h => by simpa using h.1
    simp [e,f,q]
  | succ k ih =>
    have out : (⟨k,by omega⟩ : Fin n) ∉ firstGaps n k := by simp [firstGaps]
    rw [far_step _ 2 k (by omega) hk]
    conv_rhs => rw [advance k (by omega),prod_insert out]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by split_ifs <;> norm_num))
    rw [mul_sum]
    refine sum_le_sum fun S hS => ?_
    have s := mem_powerset.mp hS
    have h1 : quiet S (k+1) 1 := (quiet_skip S k 0 s).mpr (quiet_zero S k)
    have h2 := quiet_cut S k 0 (by omega)
    rw [Nat.zero_add] at h2
    have p : (0:ℝ) < (19/10:ℝ)^(far S 2 k).card := by positivity
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    simp only [show (2-1:ℕ) = 1 from rfl,h1,h2,disjoint_insert_left,ite_true,ite_false]
    by_cases a : (⟨k,by omega⟩ : Fin n) ∈ I <;> by_cases b : Disjoint S I <;>
      by_cases c : quiet S k 1 <;>
      simp only [a,b,c,ite_true,ite_false,not_true_eq_false,not_false_eq_true,and_true,and_false] <;>
      norm_num

lemma held_total (I : Finset (Fin n)) (hI : I ⊆ board n) (hn : 0 < n) :
    ∑ Y ∈ (board n).powerset, (if Disjoint Y I then (19/10:ℝ)^(far Y 2 (n-1)).card else 0) ≤
      (19/10:ℝ)^I.card * (51/20)^(n-1-I.card) := by
  classical
  have h := held I (n-1) (by omega)
  rw [← board_first] at h
  have e : (∏ j ∈ board n, if j ∈ I then (19/10:ℝ) else 51/20) =
      (19/10:ℝ)^I.card * (51/20)^(n-1-I.card) := by
    rw [prod_ite,prod_const,prod_const,filter_mem_eq_inter,inter_eq_right.mpr hI,filter_notMem_eq_sdiff,
      card_sdiff_of_subset hI,board_card]
  rw [e] at h
  refine le_trans (sum_le_sum fun Y _ => ?_) h
  have p : (0:ℝ) < (19/10:ℝ)^(far Y 2 (n-1)).card := by positivity
  split_ifs <;> nlinarith

/-- Subsets with at most 2l elements, by the tilt 9/10. -/
lemma few (Z : Finset (Fin n)) (l : ℕ) :
    ((Z.powerset.filter fun X => X.card ≤ 2*l).card:ℝ) ≤ (100/81:ℝ)^l * (19/10)^Z.card := by
  have e := sum_pow_mul_eq_add_pow (9/10:ℝ) 1 Z
  simp only [one_pow,mul_one] at e
  calc
    _ = ∑ X ∈ Z.powerset.filter (fun X => X.card ≤ 2*l), (1:ℝ) := by simp
    _ ≤ ∑ X ∈ Z.powerset.filter (fun X => X.card ≤ 2*l), (100/81:ℝ)^l * (9/10)^X.card := by
      refine sum_le_sum fun X hX => ?_
      have le := (mem_filter.mp hX).2
      have h : (9/10:ℝ)^(2*l) ≤ (9/10)^X.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) le
      have one : (100/81:ℝ)^l * (9/10)^(2*l) = 1 := by
        rw [pow_mul,← mul_pow]; norm_num
      rw [← one]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ∑ X ∈ Z.powerset, (100/81:ℝ)^l * (9/10)^X.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by rw [← mul_sum,e]; norm_num

open scoped Classical in
noncomputable def skew (Y : Finset (Fin n)) :=
  (two Y).filter fun X => ∃ i ∈ starts Y, X.card+2 ≤ 2 * size Y i

theorem skew_total (n : ℕ) (hn : 0 < n) :
    ∑ Y ∈ (board n).powerset, ((skew Y).card:ℝ) ≤ (n:ℝ)^5 * (51/20)^(n-1) := by
  classical
  choose D sub best using fun Y : Finset (Fin n) => two_cover (n := n) (conjugate Y 2 - 1)
  let T := (univ : Finset (Fin n × Fin n × Fin n)) ×ˢ ((univ : Finset (Fin n)) ×ˢ range n)
  let G (Y : Finset (Fin n)) (z : (Fin n × Fin n × Fin n) × Fin n × ℕ) : Finset (Finset (Fin n)) :=
    if Disjoint Y (room z.2.1 z.2.2) ∧ z.2.1.val + z.2.2 < n then
      (avoid n (conjugate Y 2 - 1) (D Y z.1)).filter fun X => X.card ≤ 2*z.2.2 else ∅
  have cover (Y : Finset (Fin n)) : skew Y ⊆ T.biUnion (G Y) := by
    intro X hX
    obtain ⟨h,i,hi,le⟩ := mem_filter.mp hX
    obtain ⟨hx,U,hU,two,lt⟩ := mem_filter.mp h
    have found := strips_of_mass X U hU
    rw [two] at found
    obtain ⟨p,dis,big⟩ := found
    obtain ⟨inside,large⟩ := best Y p (by omega)
    obtain ⟨_,top,pos,free,_⟩ := block hi
    refine mem_biUnion.mpr ⟨(((p 0).1,(p 0).2,(p 1).1),i,(X.card+1)/2),
      mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_range.mpr (by dsimp only; omega)⟩⟩,?_⟩
    have c1 : Disjoint Y (room i ((X.card+1)/2)) := by
      refine disjoint_right.mpr fun u hu => ?_
      obtain ⟨_,a,b⟩ := mem_filter.mp hu
      exact free u a (by omega)
    have c2 : i.val + (X.card+1)/2 < n := by omega
    simp only [G,c1,c2,and_self,ite_true]
    refine mem_filter.mpr ⟨?_,by omega⟩
    simp only [avoid,large,ite_true]
    exact mem_powerset.mpr fun u hu => mem_sdiff.mpr
      ⟨mem_powerset.mp hx hu,fun h => disjoint_left.mp dis (inside h) hu⟩
  have each (Y) (z) : ((G Y z).card:ℝ) ≤
      if z.2.1.val + z.2.2 < n then (100/81:ℝ)^z.2.2 *
        (if Disjoint Y (room z.2.1 z.2.2) then (19/10:ℝ)^(far Y 2 (n-1)).card else 0) else 0 := by
    by_cases c2 : z.2.1.val + z.2.2 < n
    swap
    · simp [G,c2]
    by_cases c1 : Disjoint Y (room z.2.1 z.2.2)
    swap
    · simp [G,c1]
    simp only [G,c1,c2,and_self,ite_true]
    unfold avoid
    split_ifs with g
    · refine (few _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply pow_le_pow_right₀ (by norm_num)
      have := capped Y 2
      rw [card_sdiff_of_subset (sub Y z.1),board_card]
      omega
    · simp only [filter_empty,card_empty,Nat.cast_zero]; positivity
  have single (Y) : ((skew Y).card:ℝ) ≤ ∑ z ∈ T, ((G Y z).card:ℝ) := by
    exact_mod_cast (card_le_card (cover Y)).trans card_biUnion_le
  calc
    _ ≤ ∑ Y ∈ (board n).powerset, ∑ z ∈ T, (if z.2.1.val + z.2.2 < n then (100/81:ℝ)^z.2.2 *
        (if Disjoint Y (room z.2.1 z.2.2) then (19/10:ℝ)^(far Y 2 (n-1)).card else 0) else 0) :=
      sum_le_sum fun Y _ => (single Y).trans (sum_le_sum fun z _ => each Y z)
    _ = ∑ z ∈ T, ∑ Y ∈ (board n).powerset, (if z.2.1.val + z.2.2 < n then (100/81:ℝ)^z.2.2 *
        (if Disjoint Y (room z.2.1 z.2.2) then (19/10:ℝ)^(far Y 2 (n-1)).card else 0) else 0) :=
      sum_comm
    _ ≤ ∑ _z ∈ T, (51/20:ℝ)^(n-1) := by
      refine sum_le_sum fun z _ => ?_
      by_cases c : z.2.1.val + z.2.2 < n
      · simp only [c,ite_true]
        rw [← mul_sum]
        have h := held_total (room z.2.1 z.2.2) (filter_subset _ _) hn
        rw [room_card _ _ c] at h
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
        rw [← mul_assoc,← mul_pow]
        have b : ((100/81:ℝ)*(19/10))^z.2.2 ≤ (51/20)^z.2.2 :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        refine (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq ?_
        rw [← pow_add]
        congr 1
        omega
      · simp only [c,ite_false,sum_const_zero]; positivity
    _ = _ := by
      simp only [T,sum_const,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,card_range,
        nsmul_eq_mul]
      push_cast
      ring

/-- Two failures in both directions leave such a trace. -/
lemma skew_of_long {X Y : Finset (Fin n)} (hx : X ⊆ board n) (h : X ∈ long Y) (g : Y ∈ two X) :
    Y ∈ skew X := by
  obtain ⟨i,hi,le⟩ := (long_size hx).mp h
  exact mem_filter.mpr ⟨g,i,hi,by omega⟩

lemma skew_of_two {X Y : Finset (Fin n)} (hn : 0 < n) (hx : X ⊆ board n) (h : X ∈ two Y)
    (g : Y ∈ two X) : X ∈ skew Y := by
  obtain ⟨i,hi,j,hj,_,le⟩ := two_pair g
  have := (single_range hn hx).1
  rcases Nat.le_total (size Y i) (size Y j) with s|s
  · exact mem_filter.mpr ⟨h,j,hj,by omega⟩
  · exact mem_filter.mpr ⟨h,i,hi,by omega⟩

end JointDescents
