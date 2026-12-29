/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

Tables whose columns have any heights: when are even and odd numbers of descents equally frequent?

The heights are given by a list `hs = [h 1, …, h N]`, and zeros are allowed. A cell is a pair
(row, column) with both numbers counted from 0. A filling is written as in `Columns.lean`, as the
list of the cells by decreasing entry. A descent is an entry together with a smaller entry in the
next column.

Main statements, at the end of the file:
* `vanish`: the numbers of fillings with an even and with an odd number of descents are different
  exactly if `δ (N + 1) = 0` and `|δ j| ≤ h j` for `1 ≤ j ≤ N`.
* `sign`: their difference is `(-1) ^ signExp` times the number of fillings in which every entry
  exceeds an even number of the entries in the neighbouring columns.

Core Lean only.
-/
import Columns

namespace Heights

open Columns

/-! ### The sums δ -/

/-- `ε i` is 1 if the columns `i - 1` and `i` have heights of different parity, and 0 otherwise. -/
def eps (h : Nat → Nat) (i : Nat) : Int := if h (i - 1) % 2 = h i % 2 then 0 else 1

/-- `δ j` is the sum of `(-1) ^ i * ε i` over `1 ≤ i ≤ j`. -/
def delta (h : Nat → Nat) : Nat → Int
  | 0 => 0
  | j + 1 => delta h j + (-1) ^ (j + 1) * eps h (j + 1)

def sg (j : Nat) : Int := if j % 2 = 0 then 1 else -1

theorem sg_succ (j : Nat) : sg (j + 1) = - sg j := by
  unfold sg; split <;> split <;> omega

theorem sg_eq (j : Nat) : sg j = 1 ∨ sg j = -1 := by
  unfold sg; split <;> simp

theorem pow_sg (j : Nat) : (-1 : Int) ^ j = sg j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Int.pow_succ, ih, sg_succ]; omega

theorem delta_succ (h : Nat → Nat) (j : Nat) :
    delta h (j + 1) = delta h j + if h j % 2 = h (j + 1) % 2 then 0 else sg (j + 1) := by
  rw [delta, pow_sg, eps, Nat.add_sub_cancel]
  split <;> simp

/-- One cell of column `a` is removed. -/
def dec (h : Nat → Nat) (a i : Nat) : Nat := if i = a then h i - 1 else h i

theorem dec_self (h : Nat → Nat) (a : Nat) : dec h a a = h a - 1 := by
  unfold dec; rw [ite_eq_left rfl]

theorem dec_ne (h : Nat → Nat) {a i : Nat} (n : i ≠ a) : dec h a i = h i := by
  unfold dec; rw [ite_eq_right n]

/-- Removing a cell of a column whose two neighbours have heights with an even sum changes `δ` at
this column only, and there by 1. -/
theorem delta_dec (h : Nat → Nat) (b : Nat) (p : 0 < h (b + 1)) (e : (h b + h (b + 2)) % 2 = 0) :
    (∀ j, j ≠ b + 1 → delta (dec h (b + 1)) j = delta h j) ∧
      delta (dec h (b + 1)) (b + 1)
        = delta h (b + 1) + if h b % 2 = h (b + 1) % 2 then sg (b + 1) else - sg (b + 1) := by
  have low : ∀ j, j ≤ b → delta (dec h (b + 1)) j = delta h j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro l
      rw [delta_succ, delta_succ, ih (by omega), dec_ne h (by omega), dec_ne h (by omega)]
  have mid : delta (dec h (b + 1)) (b + 1)
      = delta h (b + 1) + if h b % 2 = h (b + 1) % 2 then sg (b + 1) else - sg (b + 1) := by
    rw [delta_succ, delta_succ, low b (Nat.le_refl b), dec_self, dec_ne h (by omega)]
    split <;> split <;> omega
  have top : delta (dec h (b + 1)) (b + 2) = delta h (b + 2) := by
    rw [delta_succ, delta_succ h, mid, sg_succ (b + 1), dec_self, dec_ne h (by omega)]
    show delta h (b + 1) + _ + (if (h (b + 1) - 1) % 2 = h (b + 2) % 2 then 0 else - sg (b + 1))
      = delta h (b + 1) + if h (b + 1) % 2 = h (b + 2) % 2 then 0 else - sg (b + 1)
    split <;> split <;> split <;> omega
  refine ⟨?_, mid⟩
  have high : ∀ i, delta (dec h (b + 1)) (b + 2 + i) = delta h (b + 2 + i) := by
    intro i
    induction i with
    | zero => exact top
    | succ i ih =>
      show delta (dec h (b + 1)) (b + 2 + i + 1) = delta h (b + 2 + i + 1)
      rw [delta_succ, delta_succ, ih, dec_ne h (by omega), dec_ne h (by omega)]
  intro j ne
  rcases Nat.lt_or_ge j (b + 1) with l | l
  · exact low j (by omega)
  · have := high (j - (b + 2))
    rwa [show b + 2 + (j - (b + 2)) = j by omega] at this

/-- The condition of the theorem, with height 0 outside the table. -/
def Good (h : Nat → Nat) : Prop := ∀ j, (delta h j).natAbs ≤ h j

/-- Adding back a cell keeps the condition. -/
theorem good_of_dec {h : Nat → Nat} {b : Nat} (p : 0 < h (b + 1)) (e : (h b + h (b + 2)) % 2 = 0)
    (g : Good (dec h (b + 1))) : Good h := by
  have ⟨x, y⟩ := delta_dec h b p e
  intro j
  have gj := g j
  by_cases c : j = b + 1
  · subst c
    rw [y, dec_self] at gj
    have := sg_eq (b + 1)
    split at gj <;> omega
  · rwa [x j c, dec_ne h c] at gj

/-- `δ j` has the parity of `h j`. -/
theorem delta_parity (h : Nat → Nat) (z : h 0 = 0) (j : Nat) :
    (delta h j).natAbs % 2 = h j % 2 := by
  induction j with
  | zero => simp [delta, z]
  | succ j ih =>
    rw [delta_succ]
    have := sg_eq (j + 1)
    split <;> omega

/-- The first place at which a function on `0, …, n` is largest. -/
theorem first_max (f : Nat → Nat) (n : Nat) :
    ∃ j, j ≤ n ∧ (∀ i, i ≤ n → f i ≤ f j) ∧ ∀ i, i < j → f i < f j := by
  induction n with
  | zero =>
    exact ⟨0, Nat.le_refl 0, fun i hi => by rw [Nat.le_zero.1 hi]; exact Nat.le_refl _,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨j, a, b, c⟩ := ih
    by_cases l : f j < f (n + 1)
    · refine ⟨n + 1, Nat.le_refl _, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_ge i (n + 1) with k | k
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (b i (by omega)) l)
        · rw [show i = n + 1 by omega]; exact Nat.le_refl _
      · intro i hi; exact Nat.lt_of_le_of_lt (b i (by omega)) l
    · refine ⟨j, by omega, ?_, c⟩
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with k | k
      · exact b i (by omega)
      · rw [show i = n + 1 by omega]; omega

/-- If the condition holds and some column is not empty, then a cell can be removed. -/
theorem exists_dec {h : Nat → Nat} {N : Nat} (z : h 0 = 0) (far : ∀ i, N < i → h i = 0)
    (g : Good h) (n : ∃ i, 0 < h i) :
    ∃ b, 0 < h (b + 1) ∧ (h b + h (b + 2)) % 2 = 0 ∧ Good (dec h (b + 1)) := by
  -- it is enough to look at the column itself
  have enough : ∀ b, 0 < h (b + 1) → (h b + h (b + 2)) % 2 = 0 →
      (delta h (b + 1) + if h b % 2 = h (b + 1) % 2 then sg (b + 1) else - sg (b + 1)).natAbs
        ≤ h (b + 1) - 1 →
      ∃ b, 0 < h (b + 1) ∧ (h b + h (b + 2)) % 2 = 0 ∧ Good (dec h (b + 1)) := by
    intro b p e l
    refine ⟨b, p, e, ?_⟩
    have ⟨x, y⟩ := delta_dec h b p e
    intro j
    by_cases c : j = b + 1
    · subst c
      rw [y, dec_self]; exact l
    · rw [x j c, dec_ne h c]; exact g j
  obtain ⟨j, _, big, first⟩ := first_max (fun i => (delta h i).natAbs) (N + 1)
  have big' : ∀ i, (delta h i).natAbs ≤ (delta h j).natAbs := by
    intro i
    rcases Nat.lt_or_ge N i with k | k
    · have := g i; rw [far i k] at this; omega
    · exact big i (by omega)
  by_cases m : delta h j = 0
  · -- all sums are zero, all heights are even
    have all : ∀ i, delta h i = 0 := fun i => by have := big' i; omega
    have even : ∀ i, h i % 2 = 0 := fun i => by
      have := delta_parity h z i; rw [all i] at this; simpa using this.symm
    obtain ⟨i, p⟩ := n
    cases i with
    | zero => omega
    | succ b =>
      apply enough b p
      · have := even b; have := even (b + 2); omega
      · rw [all]
        have := even (b + 1)
        have := sg_eq (b + 1)
        split <;> omega
  · cases j with
    | zero => exact (m rfl).elim
    | succ b =>
      have f : (delta h b).natAbs < (delta h (b + 1)).natAbs := first b (Nat.lt_succ_self b)
      have s₁ := delta_succ h b
      have s₂ := delta_succ h (b + 1)
      have s₃ := delta_succ h (b + 2)
      rw [sg_succ (b + 1)] at s₂
      rw [sg_succ (b + 2), sg_succ (b + 1)] at s₃
      have b₂ := big' (b + 2)
      have b₃ := big' (b + 3)
      have g₁ := g (b + 1)
      have g₂ := g (b + 2)
      have u := sg_eq (b + 1)
      simp only [Nat.add_assoc, Nat.reduceAdd] at s₂ s₃
      by_cases c : h (b + 1) % 2 = h (b + 2) % 2
      · -- remove a cell of the next column
        rw [ite_eq_left c] at s₂
        have c' : h (b + 2) % 2 = h (b + 3) % 2 := by
          apply Classical.byContradiction
          intro c'
          rw [ite_eq_right c'] at s₃
          split at s₁ <;> omega
        apply enough (b + 1)
        · show 0 < h (b + 2); omega
        · show (h (b + 1) + h (b + 3)) % 2 = 0; omega
        · show (delta h (b + 2) + if h (b + 1) % 2 = h (b + 2) % 2 then sg (b + 1 + 1)
            else - sg (b + 1 + 1)).natAbs ≤ h (b + 2) - 1
          rw [ite_eq_left c, sg_succ (b + 1)]
          split at s₁ <;> omega
      · -- remove a cell of this column
        split at s₁
        · omega
        · rename_i d
          apply enough b
          · omega
          · omega
          · rw [ite_eq_right d]; omega

/-! ### Unpaired fillings -/

/-- Number of cells of the list that lie in column `i`, in the numbering from 1. -/
def cnt (l : List Cell) (i : Nat) : Nat := l.countP fun x => x.2 + 1 == i

theorem cnt_zero (l : List Cell) : cnt l 0 = 0 := by
  rw [cnt, List.countP_eq_zero]; intro x _; simp

theorem cnt_cons (a : Cell) (t : List Cell) (i : Nat) :
    cnt (a :: t) i = cnt t i + if i = a.2 + 1 then 1 else 0 := by
  simp only [cnt, List.countP_cons, beq_iff_eq]
  split <;> split <;> omega

theorem count_near_cnt (a : Cell) (t : List Cell) :
    t.countP (near column a) = cnt t (a.2 + 2) + cnt t a.2 := by
  have x : t.countP (next column a) = cnt t (a.2 + 2) := by
    apply countP_congr'; intro b
    simp only [next, column, beq_iff_eq]; split <;> split <;> omega
  have y : t.countP (fun b => next column b a) = cnt t a.2 := by
    apply countP_congr'; intro b
    simp only [next, column, beq_iff_eq]; split <;> split <;> omega
  rw [count_split, x, y]

/-- In an unpaired filling the heights satisfy the condition. -/
theorem good_of_unpaired (l : List Cell) (u : ¬ Odd column l) : Good (cnt l) := by
  induction l with
  | nil =>
    have z : ∀ i, cnt [] i = 0 := fun _ => rfl
    have : ∀ j, delta (cnt []) j = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [delta_succ, ih, z, z]; rfl
    intro j; rw [this, z]; exact Nat.le_refl 0
  | cons a t ih =>
    have ⟨e, r⟩ := (not_odd_iff column a t).1 u
    rw [count_near_cnt] at e
    have d : dec (cnt (a :: t)) (a.2 + 1) = cnt t := by
      funext i
      by_cases c : i = a.2 + 1
      · subst c; rw [dec_self, cnt_cons, ite_eq_left rfl]; omega
      · rw [dec_ne _ c, cnt_cons, ite_eq_right c]; omega
    apply good_of_dec (b := a.2)
    · rw [cnt_cons, ite_eq_left rfl]; omega
    · rw [cnt_cons, cnt_cons, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [d]; exact ih r

/-- Total number of cells in the columns `0, …, n`. -/
def tot (h : Nat → Nat) : Nat → Nat
  | 0 => h 0
  | n + 1 => tot h n + h (n + 1)

theorem tot_dec (h : Nat → Nat) (a : Nat) (p : 0 < h a) (n : Nat) :
    tot h n = tot (dec h a) n + if a ≤ n then 1 else 0 := by
  induction n with
  | zero =>
    simp only [tot]
    by_cases c : a = 0
    · subst c; rw [dec_self, ite_eq_left (Nat.le_refl 0)]; omega
    · rw [dec_ne h (fun e => c e.symm), ite_eq_right (by omega)]; rfl
  | succ n ih =>
    simp only [tot, ih]
    by_cases c : a = n + 1
    · subst c; rw [dec_self, ite_eq_right (by omega), ite_eq_left (Nat.le_refl _)]; omega
    · rw [dec_ne h (fun e => c e.symm)]
      split <;> split <;> omega

theorem tot_pos {h : Nat → Nat} {i n : Nat} (p : 0 < h i) (l : i ≤ n) : 0 < tot h n := by
  have := tot_dec h i p n
  rw [ite_eq_left l] at this; omega

/-- If the heights satisfy the condition, then there is an unpaired filling. -/
theorem unpaired_of_good (N : Nat) : ∀ (n : Nat) (h : Nat → Nat), h 0 = 0 → (∀ i, N < i → h i = 0) →
    tot h N = n → Good h →
    ∃ l : List Cell, l.Nodup ∧ (∀ x, x ∈ l ↔ x.1 < h (x.2 + 1)) ∧ (∀ i, cnt l i = h i) ∧
      ¬ Odd column l := by
  intro n
  induction n with
  | zero =>
    intro h z far t _
    have all : ∀ i, h i = 0 := by
      intro i
      rcases Nat.lt_or_ge N i with k | k
      · exact far i k
      · apply Classical.byContradiction
        intro c
        have := tot_pos (h := h) (Nat.pos_of_ne_zero c) k
        omega
    refine ⟨[], List.nodup_nil, fun x => ?_, fun i => (all i).symm, id⟩
    rw [all]; simp
  | succ n ih =>
    intro h z far t g
    have ne : ∃ i, 0 < h i := by
      apply Classical.byContradiction
      intro c
      have all : ∀ i, h i = 0 := fun i => by
        apply Classical.byContradiction
        intro k; exact c ⟨i, Nat.pos_of_ne_zero k⟩
      have : ∀ m, tot h m = 0 := by
        intro m
        induction m with
        | zero => exact all 0
        | succ m im => rw [tot, im, all]
      have := this N; omega
    obtain ⟨b, p, e, g'⟩ := exists_dec z far g ne
    have small : b + 1 ≤ N := by
      apply Classical.byContradiction
      intro c; have := far (b + 1) (by omega); omega
    have t' := tot_dec h (b + 1) p N
    rw [ite_eq_left small] at t'
    obtain ⟨l, d, m, c, u⟩ := ih (dec h (b + 1)) (by rw [dec_ne h (by omega)]; exact z)
      (fun i k => by rw [dec_ne h (by omega)]; exact far i k) (by omega) g'
    refine ⟨(h (b + 1) - 1, b) :: l, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun k => ?_, d⟩
      have := (m _).1 k
      simp only [dec_self] at this
      omega
    · rintro ⟨r, c'⟩
      rw [List.mem_cons, m, Prod.mk.injEq]
      show r = h (b + 1) - 1 ∧ c' = b ∨ r < dec h (b + 1) (c' + 1) ↔ r < h (c' + 1)
      by_cases k : c' = b
      · subst k; rw [dec_self]; omega
      · rw [dec_ne h (by omega)]
        constructor
        · rintro (⟨_, k'⟩ | k')
          · exact (k k').elim
          · exact k'
        · exact .inr
    · intro i
      rw [cnt_cons, c]
      by_cases k : i = b + 1
      · subst k; rw [dec_self, ite_eq_left rfl]; omega
      · rw [dec_ne h k, ite_eq_right k]; rfl
    · rw [not_odd_iff, count_near_cnt, c, c]
      refine ⟨?_, u⟩
      show (dec h (b + 1) (b + 2) + dec h (b + 1) b) % 2 = 0
      rw [dec_ne h (by omega), dec_ne h (by omega)]; omega

/-! ### Tables -/

/-- The cells of the columns `0, …, N - 1`, where column `c` has `h (c + 1)` cells. -/
def cellsTo (h : Nat → Nat) (N : Nat) : List Cell :=
  (List.range N).flatMap fun c => (List.range (h (c + 1))).map fun r => (r, c)

theorem mem_cellsTo {h : Nat → Nat} {N : Nat} {x : Cell} :
    x ∈ cellsTo h N ↔ x.2 < N ∧ x.1 < h (x.2 + 1) := by
  obtain ⟨r, c⟩ := x
  simp only [cellsTo, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c', l, r', l', rfl, rfl⟩; exact ⟨l, l'⟩
  · rintro ⟨l, l'⟩; exact ⟨c, l, r, l', rfl, rfl⟩

theorem nodup_cellsTo (h : Nat → Nat) (N : Nat) : (cellsTo h N).Nodup := by
  rw [cellsTo, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro c _
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun h e => h (by simpa using e)
  · refine (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp ?_
    intro c c' ne x hx y hy e
    subst e
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨r', _, k⟩ := List.mem_map.1 hy
    simp only [Prod.mk.injEq] at k
    exact ne k.2.symm

theorem cnt_of_mem {l : List Cell} (d : l.Nodup) (f : Nat → Nat) (z : f 0 = 0)
    (m : ∀ x, x ∈ l ↔ x.1 < f (x.2 + 1)) (i : Nat) : cnt l i = f i := by
  cases i with
  | zero => rw [cnt_zero, z]
  | succ i =>
    have p : (l.filter fun x => x.2 + 1 == i + 1).Perm
        ((List.range (f (i + 1))).map fun r => ((r, i) : Cell)) := by
      rw [List.perm_ext_iff_of_nodup]
      · rintro ⟨r, c⟩
        simp only [List.mem_filter, m, beq_iff_eq, List.mem_map, List.mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨a, b⟩
          obtain rfl : c = i := by omega
          exact ⟨r, a, rfl, rfl⟩
        · rintro ⟨r', a, rfl, rfl⟩; exact ⟨a, rfl⟩
      · exact List.nodup_iff_pairwise_ne.2 ((List.nodup_iff_pairwise_ne.1 d).filter _)
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun h e => h (by simpa using e)
    rw [cnt, List.countP_eq_length_filter, p.length_eq]; simp

theorem cnt_cellsTo (h : Nat → Nat) (z : h 0 = 0) (N i : Nat) :
    cnt (cellsTo h N) i = if i ≤ N then h i else 0 := by
  apply cnt_of_mem (nodup_cellsTo h N) (fun i => if i ≤ N then h i else 0)
  · simp [z]
  · intro x
    rw [mem_cellsTo]
    split <;> omega

theorem cellsTo_succ (h : Nat → Nat) (N : Nat) :
    cellsTo h (N + 1) = cellsTo h N ++ (List.range (h (N + 1))).map fun r => (r, N) := by
  rw [cellsTo, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl

/-- The exponent of the sign: the sum of `h i * h (i + 1)` over the even `i` with `i < N`. -/
def expo (h : Nat → Nat) (N : Nat) : Nat :=
  ((List.range N).map fun i => if i % 2 = 0 then h i * h (i + 1) else 0).sum

theorem count_link_cellsTo (h : Nat → Nat) (z : h 0 = 0) (N : Nat) (a : Cell) (ha : a.2 = N) :
    (cellsTo h N).countP (link column a) = if N % 2 = 0 then h N else 0 := by
  rcases Nat.mod_two_eq_zero_or_one N with e | e
  · rw [countP_congr' _ (link_even column (a := a) (by simpa [column, ha] using e)),
      ite_eq_left e]
    have := cnt_cellsTo h z N N
    rw [ite_eq_left (Nat.le_refl N)] at this
    rw [← this]
    apply countP_congr'; intro b
    simp only [next, column, beq_iff_eq, ha]; split <;> split <;> omega
  · rw [countP_congr' _ (link_odd column (a := a) (by simpa [column, ha] using e)),
      ite_eq_right (by omega), List.countP_eq_zero]
    intro b hb
    have := (mem_cellsTo.1 hb).1
    simp only [next, column, beq_iff_eq, ha]; omega

theorem links_step (h : Nat → Nat) (z : h 0 = 0) (N k : Nat) :
    links column (cellsTo h N ++ (List.range k).map fun r => (r, N))
      = links column (cellsTo h N) + k * (if N % 2 = 0 then h N else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, links_append, ih,
      List.countP_append, count_link_cellsTo h z N (k, N) rfl, same_column _ link_same N k (k, N) rfl,
      Nat.succ_mul]
    omega

theorem links_cellsTo (h : Nat → Nat) (z : h 0 = 0) (N : Nat) :
    links column (cellsTo h N) = expo h N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [cellsTo_succ, links_step h z, ih, expo, expo, List.range_succ, List.map_append,
      List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split
    · rw [Nat.mul_comm]
    · rw [Nat.mul_zero]

/-! ### Counting -/

section Count

variable {L : List Cell} (hL : L.Nodup)
include hL

/-- The rule matches the paired fillings of the two parities. -/
theorem paired_le (r s : Nat) (hr : r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0) :
    (orders L).countP (fun l => descents column l % 2 == r && !alternating column l)
      ≤ (orders L).countP (fun l => descents column l % 2 == s && !alternating column l) := by
  apply count_le (orders_nodup hL) (flip column) (flip_flip column)
  intro l hl p
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at p ⊢
  have o : Odd column l := by
    apply Classical.byContradiction
    intro n; rw [← alternating_iff] at n; simp [n] at p
  refine ⟨mem_orders.2 ((flip_perm column l).trans (mem_orders.1 hl)), ?_, ?_⟩
  · have := flip_changes column o; omega
  · have := flip_odd column o
    cases e : alternating column (flip column l) with
    | false => rfl
    | true => exact ((alternating_iff column _).1 e this).elim

omit hL in
theorem unpaired_count (r : Nat) : (orders L).countP (fun l => descents column l % 2 == r &&
    alternating column l) = if links column L % 2 = r then (orders L).countP (alternating column)
      else 0 := by
  have key : ∀ l ∈ orders L, alternating column l = true →
      descents column l % 2 = links column L % 2 := by
    intro l hl a
    rw [descents_links column ((alternating_iff column l).1 a), links_perm column (mem_orders.1 hl)]
  split
  · rename_i e
    apply List.countP_congr
    intro l hl
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun x => x.2, fun x => ⟨(key l hl x).trans e, x⟩⟩
  · rename_i e
    rw [List.countP_eq_zero]
    intro l hl
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact fun x => e ((key l hl x.2).symm.trans x.1)

/-- The numbers of fillings with an even and with an odd number of descents differ by the number of
unpaired fillings. -/
theorem difference_orders :
    if links column L % 2 = 0 then
      (orders L).countP (fun l => descents column l % 2 == 0)
        = (orders L).countP (fun l => descents column l % 2 == 1)
          + (orders L).countP (alternating column)
    else
      (orders L).countP (fun l => descents column l % 2 == 1)
        = (orders L).countP (fun l => descents column l % 2 == 0)
          + (orders L).countP (alternating column) := by
  have a := paired_le hL 0 1 (.inl ⟨rfl, rfl⟩)
  have b := paired_le hL 1 0 (.inr ⟨rfl, rfl⟩)
  have c := countP_split (fun l => descents column l % 2 == 0) (alternating column) (orders L)
  have d := countP_split (fun l => descents column l % 2 == 1) (alternating column) (orders L)
  rw [unpaired_count] at c d
  split <;> rename_i e
  · rw [ite_eq_left e] at c; rw [ite_eq_right (by omega)] at d; omega
  · rw [ite_eq_right e] at c; rw [ite_eq_left (by omega)] at d; omega

end Count

/-! ### The theorem on columns of any heights -/

/-- The height of column `i` in the numbering `1, …, N`. The columns `0` and `N + 1` are empty. -/
def height (hs : List Nat) (i : Nat) : Nat := (0 :: hs).getD i 0

/-- The cells of a table in which the columns have the heights `hs`. A cell is a pair
(row, column), and both numbers start with 0. -/
def table (hs : List Nat) : List Cell :=
  (List.range hs.length).flatMap fun c => (List.range (hs.getD c 0)).map fun r => (r, c)

/-- All fillings of the table. A filling is written as the list of the cells by decreasing entry. -/
def fillings (hs : List Nat) : List (List Cell) := orders (table hs)

/-- Number of fillings with an even number of descents. -/
def evens (hs : List Nat) : Nat := (fillings hs).countP fun l => descents column l % 2 == 0

/-- Number of fillings with an odd number of descents. -/
def odds (hs : List Nat) : Nat := (fillings hs).countP fun l => descents column l % 2 == 1

/-- Number of fillings in which every entry exceeds an even number of the entries in the
neighbouring columns. -/
def alternatings (hs : List Nat) : Nat := (fillings hs).countP (alternating column)

/-- The exponent of the sign: the sum of `h i * h (i + 1)` over the even `i` with `1 ≤ i < N`. -/
def signExp (hs : List Nat) : Nat :=
  ((List.range hs.length).map fun i =>
    if i % 2 = 0 then height hs i * height hs (i + 1) else 0).sum

/-- The condition of the theorem. -/
def Condition (hs : List Nat) : Prop :=
  delta (height hs) (hs.length + 1) = 0 ∧
    ∀ j, 1 ≤ j → j ≤ hs.length → (delta (height hs) j).natAbs ≤ height hs j

theorem mem_table {hs : List Nat} {x : Cell} :
    x ∈ table hs ↔ x.2 < hs.length ∧ x.1 < hs.getD x.2 0 := mem_cellsTo (h := height hs)

theorem nodup_table (hs : List Nat) : (table hs).Nodup := nodup_cellsTo (height hs) hs.length

theorem mem_fillings {hs : List Nat} {l : List Cell} : l ∈ fillings hs ↔ l.Perm (table hs) :=
  mem_orders

theorem nodup_fillings (hs : List Nat) : (fillings hs).Nodup := orders_nodup (nodup_table hs)

theorem height_zero (hs : List Nat) : height hs 0 = 0 := rfl

theorem height_far (hs : List Nat) (i : Nat) (l : hs.length < i) : height hs i = 0 := by
  rw [height, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

theorem condition_iff (hs : List Nat) : Condition hs ↔ Good (height hs) := by
  constructor
  · rintro ⟨e, g⟩ j
    have far : ∀ i, delta (height hs) (hs.length + 1 + i) = 0 := by
      intro i
      induction i with
      | zero => exact e
      | succ i ih =>
        show delta (height hs) (hs.length + 1 + i + 1) = 0
        rw [delta_succ, ih, height_far hs _ (by omega), height_far hs _ (by omega)]; rfl
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      rcases Nat.lt_or_ge j hs.length with l | l
      · exact g _ (by omega) l
      · have := far (j - hs.length)
        rw [show hs.length + 1 + (j - hs.length) = j + 1 by omega] at this
        rw [this]; exact Nat.zero_le _
  · intro g
    refine ⟨?_, fun j _ _ => g j⟩
    have := g (hs.length + 1)
    rw [height_far hs _ (by omega)] at this; omega

/-- There is an unpaired filling exactly if the heights satisfy the condition. -/
theorem alternatings_pos (hs : List Nat) : 0 < alternatings hs ↔ Condition hs := by
  rw [condition_iff, alternatings, List.countP_pos_iff]
  have c : ∀ i, cnt (table hs) i = height hs i := by
    intro i
    have := cnt_cellsTo (height hs) rfl hs.length i
    rw [show table hs = cellsTo (height hs) hs.length from rfl, this]
    split
    · rfl
    · exact (height_far hs i (by omega)).symm
  constructor
  · rintro ⟨l, m, a⟩
    have g := good_of_unpaired l ((alternating_iff column l).1 a)
    have : cnt l = height hs := by
      funext i; rw [← c i]; exact (mem_fillings.1 m).countP_eq _
    rwa [this] at g
  · intro g
    obtain ⟨l, d, m, _, u⟩ := unpaired_of_good hs.length _ (height hs) rfl
      (fun i k => height_far hs i k) rfl g
    refine ⟨l, mem_fillings.2 ?_, (alternating_iff column l).2 u⟩
    rw [List.perm_ext_iff_of_nodup d (nodup_table hs)]
    intro x
    rw [m, show table hs = cellsTo (height hs) hs.length from rfl, mem_cellsTo]
    constructor
    · intro k
      refine ⟨?_, k⟩
      apply Classical.byContradiction
      intro n
      rw [height_far hs _ (by omega)] at k; omega
    · exact fun k => k.2

/-- **The sign.** The number of fillings with an even number of descents minus the number of those
with an odd number is `(-1) ^ s * T`, where `T` counts the fillings in which every entry exceeds an
even number of the entries in the neighbouring columns. -/
theorem sign (hs : List Nat) :
    (evens hs : Int) - odds hs = (-1) ^ signExp hs * alternatings hs := by
  have d := difference_orders (nodup_table hs)
  have e : links column (table hs) = signExp hs := links_cellsTo (height hs) rfl hs.length
  rw [e] at d
  rw [pow_sg, sg]
  simp only [evens, odds, alternatings, fillings]
  split at d <;> rename_i c
  · rw [ite_eq_left c]; omega
  · rw [ite_eq_right c]; omega

/-- **Columns of any heights.** The fillings with an even and with an odd number of descents are
equally frequent unless `δ (N + 1) = 0` and `|δ j| ≤ h j` for `1 ≤ j ≤ N`. -/
theorem vanish (hs : List Nat) : evens hs ≠ odds hs ↔ Condition hs := by
  rw [← alternatings_pos]
  have s := sign hs
  rw [pow_sg] at s
  rcases sg_eq (signExp hs) with e | e <;> rw [e] at s <;> omega

/-! For columns of equal heights these are the numbers in `Columns.lean`. -/

theorem cellsTo_const (f : Nat → Nat) (h N : Nat) (e : ∀ c, c < N → f (c + 1) = h) :
    cellsTo f N = cells h N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [cellsTo_succ, cells, ih fun c l => e c (by omega), e N (Nat.lt_succ_self N)]

theorem table_replicate (h N : Nat) : table (List.replicate N h) = cells h N := by
  have := cellsTo_const (height (List.replicate N h)) h N fun c l => by
    show (List.replicate N h).getD c 0 = h
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left l]; rfl
  rw [← this, show table (List.replicate N h) = cellsTo (height (List.replicate N h))
    (List.replicate N h).length from rfl, List.length_replicate]

theorem evens_replicate (h N : Nat) : evens (List.replicate N h) = Columns.evens h N := by
  rw [evens, fillings, table_replicate]; rfl

theorem odds_replicate (h N : Nat) : odds (List.replicate N h) = Columns.odds h N := by
  rw [odds, fillings, table_replicate]; rfl

instance (hs : List Nat) : Decidable (Condition hs) :=
  decidable_of_iff (delta (height hs) (hs.length + 1) = 0 ∧ ∀ j ∈ List.range' 1 hs.length,
    (delta (height hs) j).natAbs ≤ height hs j) (by
      unfold Condition
      constructor
      · rintro ⟨a, b⟩
        exact ⟨a, fun j p q => b j (List.mem_range'_1.2 (by omega))⟩
      · rintro ⟨a, b⟩
        exact ⟨a, fun j m => b j (by have := List.mem_range'_1.1 m; omega)
          (by have := List.mem_range'_1.1 m; omega)⟩)

/-! The examples of the paper. -/

example : evens [1, 1, 2, 2, 1, 1] = odds [1, 1, 2, 2, 1, 1] :=
  Classical.not_not.1 (mt (vanish _).1 (by decide))
example : evens [1, 1, 2, 2, 1, 2, 2, 1, 1] = odds [1, 1, 2, 2, 1, 2, 2, 1, 1] :=
  Classical.not_not.1 (mt (vanish _).1 (by decide))
example : evens [1, 1, 2, 2, 3, 2, 2, 1, 1] ≠ odds [1, 1, 2, 2, 3, 2, 2, 1, 1] :=
  (vanish _).2 (by decide)

/-! Direct counts for small tables: 2, 8 and 144 for two rows, -2 for one row and three columns. -/

example : (evens [2], odds [2]) = (2, 0) := by decide
example : (evens [2, 2], odds [2, 2]) = (16, 8) := by decide +kernel
example : (evens [2, 2, 2], odds [2, 2, 2]) = (432, 288) := by decide +kernel
example : (evens [1, 1, 1], odds [1, 1, 1]) = (2, 4) := by decide
example : (evens [1, 1, 2, 2], odds [1, 1, 2, 2]) = (360, 360) := by decide +kernel
example : ¬ Condition [1, 1, 2, 2] := by decide

end Heights

#print axioms Heights.vanish
#print axioms Heights.sign
#print axioms Heights.alternatings_pos
#print axioms Heights.evens_replicate
#print axioms Heights.odds_replicate
