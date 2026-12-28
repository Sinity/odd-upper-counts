import Cells
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! The number of missing pairs with its first two terms and an explicit
error, for every positive n. -/
namespace JointDescents
open Finset
open scoped goldenRatio
variable {n : ℕ}

/-- Failure is symmetric in the two sets, since inversion exchanges them. -/
lemma fail_swap {X Y : Finset (Fin n)} (h : ¬ Dominates Yᶜ X) : ¬ Dominates Xᶜ Y := by
  rcases smaller_failure X Y h with ⟨U,hU,_,lt⟩|⟨V,_,_,lt⟩
  · obtain ⟨V,_,e⟩ := (cut_cross X Y U).mp lt
    exact fail_of V ((cut_cross Y X V).mpr
      ⟨U,hU,by rwa [Nat.mul_comm,Nat.add_comm (mass Y V)]⟩)
  · exact fail_of V lt

lemma small_cases {X Y : Finset (Fin n)} (hn : 0 < n) (hx : X ⊆ board n) (hy : Y ⊆ board n)
    (h : small X Y) : X ∈ long Y ∨ X ∈ two Y ∨ X ∈ many Y := by
  classical
  obtain ⟨U,hU,k,lt⟩ := h
  have hX := mem_powerset.mpr hx
  have p : 0 < U.card := fails_pos ⟨U,hU,rfl,lt⟩
  rcases (show U.card = 1 ∨ U.card = 2 ∨ 3 ≤ U.card by omega) with one|one|one
  · exact Or.inl (mem_filter.mpr ⟨hX,fail_heads hy hn hU one (by rwa [one] at lt)⟩)
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hX,U,hU,one,by rwa [one] at lt⟩))
  · exact Or.inr (Or.inr (mem_filter.mpr ⟨hX,U.card,one,k,U,hU,rfl,lt⟩))

/-- Double counting of a relation on masks. -/
lemma exchange (f : Finset (Fin n) → Finset (Finset (Fin n))) :
    (∑ Y ∈ (board n).powerset, ∑ X ∈ (board n).powerset, if Y ∈ f X then (1:ℝ) else 0) =
      ∑ Y ∈ (board n).powerset, ∑ X ∈ (board n).powerset, if X ∈ f Y then (1:ℝ) else 0 :=
  sum_comm

lemma tally (f : Finset (Fin n) → Finset (Finset (Fin n))) (sub : ∀ Y, f Y ⊆ (board n).powerset) :
    (∑ Y ∈ (board n).powerset, ∑ X ∈ (board n).powerset, if X ∈ f Y then (1:ℝ) else 0) =
      ∑ Y ∈ (board n).powerset, ((f Y).card:ℝ) := by
  apply sum_congr rfl
  intro Y _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub Y),sum_const,nsmul_eq_mul,mul_one]

/-- The deficit up to pairs that are rare or exponentially rarer. -/
theorem deficit_split (n : ℕ) (hn : 0 < n) :
    (deficit n:ℝ) ≤ 2 * (∑ Y ∈ (board n).powerset, ((long Y).card:ℝ)) +
        2 * (∑ Y ∈ (board n).powerset, ((rest Y).card:ℝ)) +
        2 * (∑ Y ∈ (board n).powerset, ((many Y).card:ℝ)) ∧
      2 * (∑ Y ∈ (board n).powerset, ((long Y).card:ℝ)) +
        2 * (∑ Y ∈ (board n).powerset, ((rest Y).card:ℝ)) ≤
        deficit n + both n + 2 * (∑ Y ∈ (board n).powerset, ((skew Y).card:ℝ)) := by
  classical
  let P := (board n).powerset
  let I (f : Finset (Fin n) → Finset (Finset (Fin n))) (Y X : Finset (Fin n)) : ℝ :=
    if X ∈ f Y then 1 else 0
  let J (Y : Finset (Fin n)) := P.filter fun X =>
    (heads X (Y.card+1)).Nonempty ∧ (heads Y (X.card+1)).Nonempty
  have pos (f) (Y X) : 0 ≤ I f Y X := by dsimp only [I]; split_ifs <;> norm_num
  have one (f) (Y X) (h : X ∈ f Y) : I f Y X = 1 := by simp only [I,h,ite_true]
  have zero (f) (Y X) (h : X ∉ f Y) : I f Y X = 0 := by simp only [I,h,ite_false]
  have s (f) (sub : ∀ Y, f Y ⊆ P) : (∑ Y ∈ P, ∑ X ∈ P, I f Y X) = ∑ Y ∈ P, ((f Y).card:ℝ) ∧
      (∑ Y ∈ P, ∑ X ∈ P, I f X Y) = ∑ Y ∈ P, ((f Y).card:ℝ) :=
    ⟨tally f sub,(exchange f).trans (tally f sub)⟩
  have l := s long fun Y => filter_subset _ _
  have r := s rest fun Y => sdiff_subset.trans (filter_subset _ _)
  have m := s many fun Y => filter_subset _ _
  have k := s skew fun Y => (filter_subset _ _).trans (filter_subset _ _)
  have b : (∑ Y ∈ P, ∑ X ∈ P, I bad Y X) = deficit n :=
    (tally bad fun Y => filter_subset _ _).trans (Nat.cast_sum _ _).symm
  have j : (∑ Y ∈ P, ∑ X ∈ P, I J Y X) = both n :=
    (tally J fun Y => filter_subset _ _).trans (Nat.cast_sum _ _).symm
  constructor
  · have each (Y) (hY : Y ∈ P) (X) (hX : X ∈ P) : I bad Y X ≤
        (I long Y X + I long X Y) + (I rest Y X + I rest X Y) + (I many Y X + I many X Y) := by
      have a := pos long Y X
      have a' := pos long X Y
      have b := pos rest Y X
      have b' := pos rest X Y
      have c := pos many Y X
      have c' := pos many X Y
      by_cases h : X ∈ bad Y
      · rw [one bad Y X h]
        have split {X Y : Finset (Fin n)} (h : X ∈ long Y ∨ X ∈ two Y ∨ X ∈ many Y) :
            X ∈ long Y ∨ X ∈ rest Y ∨ X ∈ many Y := by
          by_cases g : X ∈ long Y
          · exact Or.inl g
          · rcases h with t|t|t
            · exact Or.inl t
            · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨t,g⟩))
            · exact Or.inr (Or.inr t)
        rcases smaller_failure X Y (mem_filter.mp h).2 with s|s
        · rcases split (small_cases hn (mem_powerset.mp hX) (mem_powerset.mp hY) s) with t|t|t
          · have := one _ _ _ t; linarith
          · have := one _ _ _ t; linarith
          · have := one _ _ _ t; linarith
        · rcases split (small_cases hn (mem_powerset.mp hY) (mem_powerset.mp hX) s) with t|t|t
          · have := one _ _ _ t; linarith
          · have := one _ _ _ t; linarith
          · have := one _ _ _ t; linarith
      · rw [zero bad Y X h]; linarith
    have sum := sum_le_sum fun Y hY => sum_le_sum fun X hX => each Y hY X hX
    simp only [sum_add_distrib] at sum
    rw [l.1,l.2,r.1,r.2,m.1,m.2,b] at sum
    linarith
  · have each (Y) (hY : Y ∈ P) (X) (hX : X ∈ P) :
        (I long Y X + I long X Y) + (I rest Y X + I rest X Y) ≤
          I bad Y X + I J Y X + (I skew Y X + I skew X Y) := by
      have x := mem_powerset.mp hX
      have y := mem_powerset.mp hY
      have p1 := pos bad Y X
      have p2 := pos J Y X
      have p3 := pos skew Y X
      have p4 := pos skew X Y
      have lone {X Y : Finset (Fin n)} (hy : Y ⊆ board n) (h : X ∈ long Y) : ¬ Dominates Yᶜ X := by
        obtain ⟨_,i,hi⟩ := mem_filter.mp h
        exact heads_fail hy hi
      have pair {X Y : Finset (Fin n)} (h : X ∈ rest Y) : ¬ Dominates Yᶜ X := by
        obtain ⟨_,U,_,two,lt⟩ := mem_filter.mp (mem_sdiff.mp h).1
        exact fail_of U (by rwa [two])
      have away {X Y : Finset (Fin n)} (h : X ∈ long Y) : X ∉ rest Y :=
        fun g => (mem_sdiff.mp g).2 h
      have single (h : Y ∈ long X ∨ Y ∈ rest X) : X ∈ bad Y :=
        mem_filter.mpr ⟨hX,fail_swap (h.elim (lone x) pair)⟩
      by_cases h1 : X ∈ long Y
      · rw [one _ _ _ h1,zero _ _ _ (away h1),one bad Y X (mem_filter.mpr ⟨hX,lone y h1⟩)]
        by_cases h2 : Y ∈ long X
        · rw [one _ _ _ h2,zero _ _ _ (away h2),
            one J Y X (mem_filter.mpr ⟨hX,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩)]
          linarith
        · by_cases h3 : Y ∈ rest X
          · rw [zero _ _ _ h2,one _ _ _ h3,
              one skew X Y (skew_of_long x h1 (mem_sdiff.mp h3).1)]
            linarith
          · rw [zero _ _ _ h2,zero _ _ _ h3]; linarith
      · by_cases h4 : X ∈ rest Y
        · have t := (mem_sdiff.mp h4).1
          rw [zero _ _ _ h1,one _ _ _ h4,one bad Y X (mem_filter.mpr ⟨hX,pair h4⟩)]
          by_cases h2 : Y ∈ long X
          · rw [one _ _ _ h2,zero _ _ _ (away h2),one skew Y X (skew_of_long y h2 t)]
            linarith
          · by_cases h3 : Y ∈ rest X
            · rw [zero _ _ _ h2,one _ _ _ h3,
                one skew Y X (skew_of_two hn x t (mem_sdiff.mp h3).1)]
              linarith
            · rw [zero _ _ _ h2,zero _ _ _ h3]; linarith
        · rw [zero _ _ _ h1,zero _ _ _ h4]
          by_cases h2 : Y ∈ long X
          · rw [one _ _ _ h2,zero _ _ _ (away h2),one bad Y X (single (Or.inl h2))]
            linarith
          · by_cases h3 : Y ∈ rest X
            · rw [zero _ _ _ h2,one _ _ _ h3,one bad Y X (single (Or.inr h3))]
              linarith
            · rw [zero _ _ _ h2,zero _ _ _ h3]; linarith
    have sum := sum_le_sum fun Y hY => sum_le_sum fun X hX => each Y hY X hX
    simp only [sum_add_distrib] at sum
    rw [l.1,l.2,r.1,r.2,k.1,k.2,b,j] at sum
    linarith

lemma cubic_small : 0 ≤ cubicRate ∧ cubicRate ≤ 1/12 := by
  obtain ⟨p,q⟩ := golden_bounds
  obtain ⟨r,s⟩ := density_bounds
  have a0 : 0 ≤ 4*density-1 := by linarith
  have a1 : 4*density-1 ≤ 0.11 := by linarith
  have b0 : 0 ≤ (2*density)^2 := sq_nonneg _
  have b1 : (2*density)^2 ≤ 0.31 := by nlinarith
  have c0 : 0 ≤ density*(φ+1) := by nlinarith
  have c1 : density*(φ+1) ≤ 0.73 := by nlinarith
  have d0 := mul_nonneg a0 b0
  have d1 := mul_le_mul a1 b1 b0 (by norm_num)
  refine ⟨mul_nonneg d0 c0,(mul_le_mul d1 c1 c0 (by norm_num)).trans (by norm_num)⟩

/-- All failures with two parts and with no single part. -/
theorem rest_total (n : ℕ) (hn : 9 ≤ n) :
    |4 * (∑ Y ∈ (board n).powerset, ((rest Y).card:ℝ)) -
        cubicRate/4 * (n:ℝ)^3 * φ^(2*(n-1))| ≤
      16 * (n:ℝ)^2 * φ^(2*(n-1)) + 4 * (n:ℝ)^3 *
        ∑ Y ∈ (board n).powerset, ((many Y).card:ℝ) := by
  have c := cubic n (by omega)
  have w := total_two n (by omega)
  have each : |(∑ Y ∈ (board n).powerset, ((rest Y).card:ℝ)) -
      (∑ Y ∈ (board n).powerset, (2:ℝ)^(far Y 2 (n-1)).card *
        ((2*(Y.card+1) - conjugate Y 2) * ((far Y 2 (n-1)).card:ℝ)^2)) / 16| ≤
      3 * (n:ℝ)^2 * φ^(2*(n-1)) + n^3 * ∑ Y ∈ (board n).powerset, ((many Y).card:ℝ) := by
    rw [sum_div,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun Y hY => rest_count Y hn (mem_powerset.mp hY)).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    gcongr
  generalize (∑ Y ∈ (board n).powerset, (2:ℝ)^(far Y 2 (n-1)).card *
    ((2*(Y.card+1) - conjugate Y 2) * ((far Y 2 (n-1)).card:ℝ)^2)) = W at *
  generalize (∑ Y ∈ (board n).powerset, ((rest Y).card:ℝ)) = R at *
  generalize (∑ Y ∈ (board n).powerset, ((many Y).card:ℝ)) = M at *
  have V : 0 < φ^(2*(n-1)) := by have := Real.goldenRatio_pos; positivity
  generalize φ^(2*(n-1)) = v at *
  obtain ⟨k0,k1⟩ := cubic_small
  generalize cubicRate = κ at *
  have n9 : (9:ℝ) ≤ n := by exact_mod_cast hn
  generalize (n:ℝ) = x at *
  have shift : |κ/4 * (x-1)^3 * v - κ/4 * x^3 * v| ≤ 1/12 * x^2 * v := by
    have e : κ/4 * (x-1)^3 * v - κ/4 * x^3 * v = -(κ * (3*x^2-3*x+1)/4 * v) := by ring
    have p : 0 ≤ 3*x^2-3*x+1 := by nlinarith
    have q : 3*x^2-3*x+1 ≤ 4*x^2 := by nlinarith
    rw [e,abs_neg,abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ V.le
    have := mul_le_mul k1 q p (by norm_num)
    linarith
  obtain ⟨c1,c2⟩ := abs_le.mp c
  obtain ⟨e1,e2⟩ := abs_le.mp each
  obtain ⟨s1,s2⟩ := abs_le.mp shift
  have z : 0 ≤ x^2 * v := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The number of missing pairs with its second term, for n ≥ 9. -/
lemma missing_large (n : ℕ) (hn : 9 ≤ n) :
    |(4:ℝ)^(n-1) - (realized n).card - (((2*n:ℝ)+1)/3 * 3^(n-1) - 1) -
        cubicRate/4 * (n:ℝ)^3 * φ^(2*(n-1))| ≤
      18 * (n:ℝ)^2 * φ^(2*(n-1)) +
        8 * (n:ℝ)^3 * (((n:ℝ)^2*2)^(Nat.sqrt n) * (5/2:ℝ)^(n-1)) +
        5 * (n:ℝ)^5 * (51/20:ℝ)^(n-1) := by
  have e : ((realized n).card:ℝ) + 2 * deficit n = 4^(n-1) := by
    exact_mod_cast enumeration n (by omega)
  obtain ⟨up,low⟩ := deficit_split n (by omega)
  obtain ⟨l1,l2⟩ := long_bounds n (by omega)
  obtain ⟨r1,r2⟩ := abs_le.mp (rest_total n hn)
  have m := many_total n (by omega)
  have b := both_total n
  have s := skew_total n (by omega)
  have m0 : (0:ℝ) ≤ ∑ Y ∈ (board n).powerset, ((many Y).card:ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  generalize (∑ Y ∈ (board n).powerset, ((rest Y).card:ℝ)) = R at *
  generalize (∑ Y ∈ (board n).powerset, ((many Y).card:ℝ)) = M at *
  generalize (∑ Y ∈ (board n).powerset, ((skew Y).card:ℝ)) = K at *
  generalize (∑ Y ∈ (board n).powerset, ((long Y).card:ℝ)) = L at *
  generalize ((n:ℝ)^2*2)^(Nat.sqrt n) * (5/2:ℝ)^(n-1) = Q at *
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have small : (n:ℝ)^2 * (5/2:ℝ)^(n-1) ≤ n^5 * (51/20)^(n-1) :=
    mul_le_mul (pow_le_pow_right₀ n1 (by norm_num))
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
  have cube : (1:ℝ) ≤ n^3 := one_le_pow₀ n1
  have g1 := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ n^3 by positivity)
  have g2 := mul_le_mul_of_nonneg_right cube m0
  have V : 0 ≤ (n:ℝ)^2 * φ^(2*(n-1)) := by have := Real.goldenRatio_pos; positivity
  have T : 0 ≤ (n:ℝ)^5 * (51/20:ℝ)^(n-1) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The number of missing pairs with its first two terms and an explicit error,
for every positive n. -/
theorem missing_bounds (n : ℕ) (hn : 0 < n) :
    |(4:ℝ)^(n-1) - (realized n).card - (((2*n:ℝ)+1)/3 * 3^(n-1) - 1) -
        cubicRate/4 * (n:ℝ)^3 * φ^(2*(n-1))| ≤
      18 * (n:ℝ)^2 * φ^(2*(n-1)) +
        8 * (n:ℝ)^3 * (((n:ℝ)^2*2)^(Nat.sqrt n) * (5/2:ℝ)^(n-1)) +
        5 * (n:ℝ)^5 * (51/20:ℝ)^(n-1) := by
  rcases Nat.lt_or_ge n 9 with small|large
  swap
  · exact missing_large n large
  have e : ((realized n).card:ℝ) + 2 * deficit n = 4^(n-1) := by
    exact_mod_cast enumeration n hn
  have r : (0:ℝ) ≤ (realized n).card := Nat.cast_nonneg _
  have d : (0:ℝ) ≤ deficit n := Nat.cast_nonneg _
  obtain ⟨k0,k1⟩ := cubic_small
  have V : 0 ≤ φ^(2*(n-1)) := by have := Real.goldenRatio_pos; positivity
  have Q : 0 ≤ 8 * (n:ℝ)^3 * (((n:ℝ)^2*2)^(Nat.sqrt n) * (5/2:ℝ)^(n-1)) := by positivity
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have eight : (n:ℝ) ≤ 8 := by exact_mod_cast (by omega : n ≤ 8)
  have c0 : 0 ≤ cubicRate/4 * (n:ℝ)^3 * φ^(2*(n-1)) := by positivity
  have c1 : cubicRate/4 * (n:ℝ)^3 * φ^(2*(n-1)) ≤ 18 * (n:ℝ)^2 * φ^(2*(n-1)) := by
    refine mul_le_mul_of_nonneg_right ?_ V
    have a : cubicRate/4 * (n:ℝ)^3 ≤ 1 * (n:ℝ)^3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have b : (n:ℝ)^3 ≤ 8 * (n:ℝ)^2 := by
      rw [pow_succ (n:ℝ) 2,mul_comm]
      exact mul_le_mul_of_nonneg_right eight (by positivity)
    nlinarith
  have big : (4:ℝ)^(n-1) + ((2*n:ℝ)+1)/3 * 3^(n-1) ≤ 5 * (n:ℝ)^5 * (51/20:ℝ)^(n-1) := by
    clear * - small hn
    interval_cases n <;> norm_num
  have three : 1 ≤ ((2*n:ℝ)+1)/3 * 3^(n-1) := by
    have : (1:ℝ) ≤ 3^(n-1) := one_le_pow₀ (by norm_num)
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end JointDescents

/-! The missing fraction, its expansion and the limit 8/9. -/
namespace JointDescents
open Finset Filter Topology Asymptotics
open scoped goldenRatio Asymptotics

/-- The fraction of pairs of subsets of {1,…,n−1} that no permutation realizes. -/
noncomputable def missing (n : ℕ) : ℝ := 1 - ((realized n).card:ℝ) / 4^(n-1)

/-- The rate of the error term. -/
noncomputable def rate : ℝ := (3+√5)/8

lemma rate_golden : φ^2 = 4 * rate := by
  rw [Real.goldenRatio_sq,Real.goldenRatio,rate]
  ring

lemma rate_lower : 13/20 < rate := by
  have : (11/5:ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold rate
  linarith

lemma rate_upper : rate < 3/4 := by
  have : √5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold rate
  linarith

/-- The choice of √n pairs of positions costs less than any exponential. -/
lemma encoding_any (c : ℝ) (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)^2 * 2)^(Nat.sqrt n) ≤ c^n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 4 hc).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num)))
  filter_upwards [eventually_ge_atTop (k*k+1)] with n hn
  let t := Nat.sqrt n
  have c0 : 0 < c := by linarith
  have pos : 1 ≤ t := Nat.sqrt_pos.mpr (by omega)
  have kt : k ≤ t := Nat.le_sqrt.mpr (by omega)
  have small : (t:ℝ)^4 / c^t < 1/32 := hk t kt
  have lt := (div_lt_iff₀ (by positivity)).mp small
  have grow : (n:ℝ) ≤ 4*(t:ℝ)^2 := by
    have e : n < (t+1)^2 := Nat.lt_succ_sqrt' n
    have p : (1:ℝ) ≤ t := by exact_mod_cast pos
    have r : (n:ℝ) < ((t:ℝ)+1)^2 := by exact_mod_cast e
    nlinarith
  have base : (n:ℝ)^2*2 ≤ c^t := by
    have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ n by positivity) grow 2
    linarith
  calc
    _ ≤ (c^t)^t := pow_le_pow_left₀ (by positivity) base _
    _ = _ := pow_mul c t t |>.symm
    _ ≤ _ := pow_le_pow_right₀ hc.le (Nat.sqrt_le n)

/-- The constant of n³γⁿ. -/
noncomputable def second : ℝ := (36-16*√5)/25

lemma root_five : √5^2 = 5 := Real.sq_sqrt (by norm_num)

lemma density_value : density = (5-√5)/10 := by
  have s := root_five
  have p := Real.goldenRatio_pos
  rw [density,div_eq_iff (by positivity),Real.goldenRatio]
  linear_combination (1/20:ℝ) * s

lemma cubic_value : cubicRate = φ^2 * second := by
  have s := root_five
  rw [cubicRate,Real.goldenRatio_sq,density_value,second]
  linear_combination (φ+1) * (2*√5^2 - 35*√5 + 235)/1250 * s

lemma second_golden : second = 4 / (25 * φ^6) := by
  have s := root_five
  have sq : φ^2 = φ+1 := Real.goldenRatio_sq
  have p := Real.goldenRatio_pos
  have e : φ^6 = 9+4*√5 := by
    have : φ^6 = 8*φ+5 := by
      linear_combination (φ^4+φ^3+2*φ^2+3*φ+5) * sq
    rw [this,Real.goldenRatio]
    ring
  rw [eq_div_iff (by positivity),e,second]
  linear_combination (-64:ℝ) * s

lemma second_positive : 0 < second := by
  rw [second_golden]
  have := Real.goldenRatio_pos
  positivity

/-- `missing_bounds` as a fraction of all pairs. -/
theorem missing_fraction (n : ℕ) (hn : 0 < n) :
    |missing n - (8*n+4)/9 * (3/4:ℝ)^n - second * ((n:ℝ)^3 * rate^n)| ≤
      19 * (n:ℝ)^2 * rate^(n-1) +
        8 * (n:ℝ)^3 * (((n:ℝ)^2*2)^(Nat.sqrt n) * (5/8:ℝ)^(n-1)) +
        5 * (n:ℝ)^5 * (51/80:ℝ)^(n-1) := by
  have h := missing_bounds n hn
  have r := rate_lower
  have p : (0:ℝ) < 4^(n-1) := by positivity
  have gold : φ^(2*(n-1)) = 4^(n-1) * rate^(n-1) := by
    rw [pow_mul,rate_golden,mul_pow]
  have last (x : ℝ) : x^n = x^(n-1) * x := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have main : ((2*n:ℝ)+1)/3 * 3^(n-1) = 4^(n-1) * ((8*n+4)/9 * (3/4:ℝ)^n) := by
    rw [last,div_pow]
    field_simp
    ring
  have half : (5/2:ℝ)^(n-1) = 4^(n-1) * (5/8:ℝ)^(n-1) := by
    rw [← mul_pow]; norm_num
  have rare : (51/20:ℝ)^(n-1) = 4^(n-1) * (51/80:ℝ)^(n-1) := by
    rw [← mul_pow]; norm_num
  have scale : (4:ℝ)^(n-1) - (realized n).card = 4^(n-1) * missing n := by
    unfold missing
    field_simp
  have cub : cubicRate/4 * (n:ℝ)^3 * (4^(n-1) * rate^(n-1)) =
      4^(n-1) * (second * ((n:ℝ)^3 * rate^n)) := by
    rw [cubic_value,rate_golden,last]
    ring
  have one : 1 ≤ (4:ℝ)^(n-1) * ((n:ℝ)^2 * rate^(n-1)) := by
    have a : 1 ≤ (4:ℝ)^(n-1) * rate^(n-1) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    have b : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    nlinarith
  rw [scale,gold,main,half,rare,cub] at h
  obtain ⟨lo,hi⟩ := abs_le.mp h
  refine abs_le.mpr ⟨?_,?_⟩ <;> apply le_of_mul_le_mul_left _ p <;> linarith

theorem missing_eventually : ∀ᶠ n : ℕ in atTop,
    |missing n - (8*n+4)/9 * (3/4:ℝ)^n - second * ((n:ℝ)^3 * rate^n)| ≤
      33 * ((n:ℝ)^2 * rate^n) := by
  have r := rate_lower
  have r0 : 0 < rate := by linarith
  have limit3 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (show |(51/52:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/10 by norm_num))
  have limit5 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 5
    (show |(51/52:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/10 by norm_num))
  filter_upwards [encoding_any (51/50) (by norm_num),limit3,limit5,eventually_ge_atTop 9]
    with n enc h3 h5 hn
  have h := missing_fraction n (by omega)
  have last (x : ℝ) : x^n = x^(n-1) * x := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have p : 0 < rate^(n-1) := by positivity
  have low : (52/80:ℝ)^(n-1) ≤ rate^(n-1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have thin (k : ℕ) (g : (n:ℝ)^k * (51/52:ℝ)^n < 1/10) :
      (n:ℝ)^k * (51/80:ℝ)^(n-1) ≤ 11/100 * rate^(n-1) := by
    have e : (n:ℝ)^k * (51/80:ℝ)^(n-1) =
        52/51 * ((n:ℝ)^k * (51/52:ℝ)^n) * (52/80)^(n-1) := by
      rw [last,show (51/80:ℝ) = 51/52 * (52/80) by norm_num,mul_pow]
      ring
    rw [e]
    refine mul_le_mul ?_ low (by positivity) (by norm_num)
    linarith
  have t3 := thin 3 h3
  have t5 := thin 5 h5
  have tail : ((n:ℝ)^2*2)^(Nat.sqrt n) * (5/8:ℝ)^(n-1) ≤ 51/50 * (51/80:ℝ)^(n-1) := by
    refine (mul_le_mul_of_nonneg_right enc (by positivity)).trans_eq ?_
    rw [last,show (51/80:ℝ) = 51/50 * (5/8) by norm_num,mul_pow]
    ring
  have t := mul_le_mul_of_nonneg_left tail (show (0:ℝ) ≤ 8*(n:ℝ)^3 by positivity)
  have n9 : (9:ℝ) ≤ n := by exact_mod_cast hn
  have sq : (81:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  refine h.trans ?_
  rw [last rate]
  have q := mul_le_mul_of_nonneg_right sq p.le
  have w : (n:ℝ)^2 * rate^(n-1) * (13/20) ≤ (n:ℝ)^2 * rate^(n-1) * rate :=
    mul_le_mul_of_nonneg_left r.le (by positivity)
  linarith

/-- 1 − F(n)/4^(n−1) = (8n+4)/9 (3/4)ⁿ + (36−16√5)/25 n³γⁿ + O(n²γⁿ). -/
theorem expansion :
    (fun n : ℕ => missing n - (8*n+4)/9 * (3/4:ℝ)^n -
      (36-16*√5)/25 * ((n:ℝ)^3 * ((3+√5)/8)^n)) =O[atTop]
      fun n : ℕ => (n:ℝ)^2 * ((3+√5)/8)^n := by
  refine IsBigO.of_bound 33 ?_
  filter_upwards [missing_eventually] with n h
  have g : 0 ≤ (n:ℝ)^2 * ((3+√5)/8)^n := by positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg g]
  exact h

/-- One constant serves every positive n. -/
theorem expansion_uniform : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    |missing n - (8*n+4)/9 * (3/4:ℝ)^n - (36-16*√5)/25 * ((n:ℝ)^3 * ((3+√5)/8)^n)| ≤
      C * ((n:ℝ)^2 * ((3+√5)/8)^n) := by
  obtain ⟨C,pos,h⟩ := bound_of_isBigO_nat_atTop expansion
  refine ⟨C,pos,fun n hn => ?_⟩
  have g : 0 < (n:ℝ)^2 * ((3+√5)/8)^n := by positivity
  have := h g.ne'
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos g] at this

/-- The error of the first term, divided by n³γⁿ, has a positive limit. -/
theorem second_limit :
    Tendsto (fun n : ℕ => (missing n - (8*n+4)/9 * (3/4:ℝ)^n) / ((n:ℝ)^3 * ((3+√5)/8)^n))
      atTop (𝓝 ((36-16*√5)/25)) := by
  have small : Tendsto (fun n : ℕ => 33 * (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 33
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ small)
  · exact Eventually.of_forall fun n => norm_nonneg _
  · filter_upwards [missing_eventually,eventually_ge_atTop 1] with n h hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    have g : 0 < (n:ℝ)^3 * ((3+√5)/8)^n := by positivity
    have e : (missing n - (8*n+4)/9 * (3/4:ℝ)^n) / ((n:ℝ)^3 * ((3+√5)/8)^n) - (36-16*√5)/25 =
        (missing n - (8*n+4)/9 * (3/4:ℝ)^n - (36-16*√5)/25 * ((n:ℝ)^3 * ((3+√5)/8)^n)) /
          ((n:ℝ)^3 * ((3+√5)/8)^n) := by
      field_simp
    rw [e,Real.norm_eq_abs,abs_div,abs_of_pos g,div_le_iff₀ g]
    refine h.trans_eq ?_
    simp only [rate]
    field_simp

/-- The error of the first term as an asymptotic equivalence. -/
theorem error_equivalent :
    (fun n : ℕ => missing n - (8*n+4)/9 * (3/4:ℝ)^n) ~[atTop]
      fun n : ℕ => (36-16*√5)/25 * ((n:ℝ)^3 * ((3+√5)/8)^n) := by
  have c : (0:ℝ) < (36-16*√5)/25 := second_positive
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    exact (mul_pos c (by positivity)).ne'
  · have h := second_limit.const_mul (((36-16*√5)/25)⁻¹)
    rw [inv_mul_cancel₀ c.ne'] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Pi.div_apply]
    rw [← div_eq_inv_mul,div_div,mul_comm ((n:ℝ)^3 * _)]

/-- The limit in Jandhyala's normalization. -/
theorem limit :
    Tendsto (fun n : ℕ => (1 - ((realized n).card:ℝ) / 4^(n-1)) / ((n:ℝ)*(3/4:ℝ)^n))
      atTop (𝓝 (8/9)) := by
  have r := rate_lower
  have s := rate_upper
  let q := rate * (4/3)
  have q0 : 0 ≤ q := by dsimp only [q]; linarith
  have q1 : q < 1 := by dsimp only [q]; linarith
  have small : Tendsto (fun n : ℕ => (n:ℝ)^2 * q^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (show |q| < 1 by rwa [abs_of_nonneg q0])
  have main : Tendsto (fun n : ℕ => (8/9:ℝ) + 4/9 * (1/(n:ℝ))) atTop (𝓝 (8/9)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4/9) |>.const_add (8/9)
  have sum := main.add (second_limit.mul small)
  rw [mul_zero,add_zero] at sum
  refine sum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have e : ((3+√5)/8)^n = q^n * (3/4:ℝ)^n := by
    rw [← mul_pow]
    congr 1
    dsimp only [q,rate]
    ring
  have qn : 0 < q^n := by
    have : 0 < q := by dsimp only [q]; linarith
    positivity
  rw [e]
  unfold missing
  field_simp
  ring

/-- The error with only its first term is at most of order n³γⁿ. -/
theorem expansion_first :
    (fun n : ℕ => missing n - (8*n+4)/9 * (3/4:ℝ)^n) =O[atTop]
      fun n : ℕ => (n:ℝ)^3 * ((3+√5)/8)^n :=
  error_equivalent.isBigO.trans (isBigO_const_mul_self _ _ _)

/-- Equation (1) of the first edition, which has n⁴ in place of n³. -/
theorem expansion_printed :
    (fun n : ℕ => (1 - ((realized n).card:ℝ) / 4^(n-1)) - (8*n+4)/9 * (3/4:ℝ)^n) =O[atTop]
      fun n : ℕ => (n:ℝ)^4 * ((3+√5)/8)^n := by
  refine expansion_first.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [one_mul,norm_mul,norm_mul,norm_pow,norm_pow (n:ℝ) 4,Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by norm_num)) (norm_nonneg _)

/-- The same limit as an asymptotic equivalence. -/
theorem equivalent :
    missing ~[atTop] fun n : ℕ => 8/9 * (n:ℝ) * (3/4:ℝ)^n := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  · have h := limit.const_mul (9/8:ℝ)
    rw [show (9/8:ℝ) * (8/9) = 1 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply,missing]
    field_simp

end JointDescents

/-! The small cases, and Conjecture 3.8 for every n where it can hold. -/
namespace JointDescents
open Finset Filter Topology
variable {n : ℕ}

/-- With no cuts X is a single part of size n, which exceeds the number of
parts of Y unless Y cuts everywhere. -/
lemma empty_bad (hn : 0 < n) (Y : Finset (Fin n)) (hy : Y ⊆ board n) (ne : Y ≠ board n) :
    ∅ ∈ bad Y := by
  classical
  have sm := card_lt_card (show Y ⊂ board n from ⟨hy,fun h => ne (Subset.antisymm hy h)⟩)
  rw [board_card] at sm
  refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    heads_fail (a := ⟨0,hn⟩) hy (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_,?_⟩)⟩
  · intro j hj
    simp only at hj
    omega
  · simp only
    omega
  · simp

lemma deficit_first (n : ℕ) (hn : 0 < n) : 2^(n-1) ≤ deficit n + 1 := by
  classical
  let P := (board n).powerset
  have mem : board n ∈ P := mem_powerset_self _
  have e : (P.erase (board n)).card = 2^(n-1) - 1 := by
    rw [card_erase_of_mem mem,card_powerset,board_card]
  have le : ∑ _Y ∈ P.erase (board n), 1 ≤ deficit n := by
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset (board n) P))
    refine sum_le_sum fun Y hY => ?_
    obtain ⟨ne,hY⟩ := mem_erase.mp hY
    exact card_pos.mpr ⟨∅,empty_bad hn Y (mem_powerset.mp hY) ne⟩
  rw [sum_const,smul_eq_mul,Nat.mul_one,e] at le
  omega

/-- The finite lower bound without a condition on the size. -/
theorem deficit_linear (n : ℕ) (hn : 2 ≤ n) : (n:ℝ)*3^(n-1) ≤ 36 * deficit n := by
  by_cases six : 6 ≤ n
  · exact lower_count n six
  have h := deficit_first n (by omega)
  have h' : (2:ℝ)^(n-1) ≤ deficit n + 1 := by exact_mod_cast h
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> norm_num at h' ⊢ <;> linarith

/-- No pair is missing at n = 1. -/
theorem missing_first : missing 1 = 0 := by
  have e := enumeration 1 (by norm_num)
  have h : (realized 1).card = 1 := by
    have : (realized 1).card + 2 * deficit 1 = 1 := by simpa using e
    omega
  simp [missing,h]

theorem ratio_lower (n : ℕ) (hn : 2 ≤ n) :
    2/27 ≤ (1 - ((realized n).card:ℝ) / 4^(n-1)) / ((n:ℝ)*(3/4:ℝ)^n) := by
  have lo := deficit_linear n hn
  have e : ((realized n).card:ℝ) + 2 * deficit n = 4^(n-1) := by
    exact_mod_cast enumeration n (by omega)
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a : (3/4:ℝ)^n = (3:ℝ)^(n-1) / 4^(n-1) * (3/4:ℝ) := by
    rw [← div_pow,← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [le_div_iff₀ (by positivity),a]
  field_simp
  linarith

/-- Some pair is missing for every n ≥ 2. -/
theorem missing_positive (n : ℕ) (hn : 2 ≤ n) : 0 < missing n := by
  have h := ratio_lower n hn
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have p : 0 < (n:ℝ)*(3/4:ℝ)^n := by positivity
  rw [le_div_iff₀ p] at h
  exact (by positivity : 0 < 2/27*((n:ℝ)*(3/4:ℝ)^n)).trans_le h

/-- Conjecture 3.8 with one pair of positive constants for every n ≥ 2.
The ratio is zero at n = 1, so no positive lower bound can include it. -/
theorem bounded : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    let ratio := (1 - ((realized n).card:ℝ) / 4^(n-1)) / ((n:ℝ)*(3/4:ℝ)^n)
    2/27 ≤ ratio ∧ ratio ≤ C := by
  obtain ⟨C,hC⟩ := limit.bddAbove_range
  exact ⟨C,fun n hn => ⟨ratio_lower n hn,hC ⟨n,rfl⟩⟩⟩

end JointDescents
