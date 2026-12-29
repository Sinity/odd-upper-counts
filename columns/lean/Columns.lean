/-
Descents between neighbouring columns: pairing odd totals with even ones.

A filling is written as the list of cells that hold the largest entry, the second largest entry
and so on down to the entry 1. A cell is a pair (row, column).
Core Lean only.
-/

namespace Columns

section General

variable {α : Type} (col : α → Nat)

/-- `b` lies in the column directly after the column of `a`. -/
def next (a b : α) : Bool := col b == col a + 1

/-- `a` and `b` lie in neighbouring columns. -/
def near (a b : α) : Bool := next col a b || next col b a

/-- Number of descents: pairs with the larger entry `a` in one column and a smaller entry in the
next column. The head of the list is the largest entry. -/
def descents : List α → Nat
  | [] => 0
  | a :: t => t.countP (next col a) + descents t

/-- Number of compared pairs, that is pairs of cells in neighbouring columns. -/
def pairs : List α → Nat
  | [] => 0
  | a :: t => t.countP (near col a) + pairs t

/-- The rule. Find the largest `k` such that the cells with entries at most `k` contain an odd
number of compared pairs, and reverse the order of these entries. -/
def flip : List α → List α
  | [] => []
  | a :: t => if pairs col (a :: t) % 2 = 1 then (a :: t).reverse else a :: flip t

/-- Some `k` as in the rule exists. -/
def Odd : List α → Prop
  | [] => False
  | a :: t => pairs col (a :: t) % 2 = 1 ∨ Odd t

theorem flip_perm (l : List α) : (flip col l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a t ih =>
    unfold flip
    split
    · exact List.reverse_perm _
    · exact ih.cons a

theorem near_comm (a b : α) : near col a b = near col b a := by
  simp [near, Bool.or_comm]

theorem pairs_append (l : List α) (a : α) :
    pairs col (l ++ [a]) = pairs col l + l.countP (near col a) := by
  induction l with
  | nil => simp [pairs]
  | cons b t ih =>
    simp only [List.cons_append, pairs, ih, List.countP_append, List.countP_cons, List.countP_nil,
      near_comm col a b]
    omega

theorem pairs_perm {l m : List α} (h : l.Perm m) : pairs col l = pairs col m := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [pairs, ih, h.countP_eq]
  | swap a b l =>
    simp only [pairs, List.countP_cons, near_comm col a b]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem flip_flip (l : List α) : flip col (flip col l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : pairs col (a :: t) % 2 = 1
    · have e : flip col (a :: t) = (a :: t).reverse := by simp [flip, h]
      have p : pairs col (a :: t).reverse % 2 = 1 := by
        rw [pairs_perm col (List.reverse_perm (a :: t))]; exact h
      rw [e]
      cases hr : (a :: t).reverse with
      | nil => simp at hr
      | cons b s =>
        rw [hr] at p
        have : flip col (b :: s) = (b :: s).reverse := by simp [flip, p]
        rw [this, ← hr, List.reverse_reverse]
    · have e : flip col (a :: t) = a :: flip col t := by simp [flip, h]
      have p : ¬ pairs col (a :: flip col t) % 2 = 1 := by
        rw [pairs_perm col ((flip_perm col t).cons a)]; exact h
      rw [e]
      have : flip col (a :: flip col t) = a :: flip col (flip col t) := by simp [flip, p]
      rw [this, ih]

theorem next_or (a b : α) : (if near col a b then 1 else 0 : Nat)
    = (if next col a b then 1 else 0) + (if next col b a then 1 else 0) := by
  simp only [near, next, Bool.or_eq_true, beq_iff_eq]
  split <;> split <;> split <;> omega

theorem count_split (a : α) (t : List α) : t.countP (near col a)
    = t.countP (next col a) + t.countP (fun b => next col b a) := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    have := next_or col a b
    simp only [List.countP_cons, ih]
    omega

theorem descents_append (l : List α) (a : α) :
    descents col (l ++ [a]) = descents col l + l.countP (fun b => next col b a) := by
  induction l with
  | nil => simp [descents]
  | cons b t ih =>
    simp only [List.cons_append, descents, ih, List.countP_append, List.countP_cons, List.countP_nil]
    omega

/-- Reversal turns each compared pair with a descent into one without and conversely. -/
theorem descents_reverse (l : List α) :
    descents col l.reverse + descents col l = pairs col l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have c := count_split col a t
    have r : t.reverse.countP (fun b => next col b a) = t.countP (fun b => next col b a) :=
      (List.reverse_perm t).countP_eq _
    simp only [List.reverse_cons, descents_append, descents, pairs, r]
    omega

/-- The rule changes the parity of the number of descents. -/
theorem flip_changes {l : List α} (h : Odd col l) :
    descents col (flip col l) % 2 ≠ descents col l % 2 := by
  induction l with
  | nil => exact h.elim
  | cons a t ih =>
    by_cases p : pairs col (a :: t) % 2 = 1
    · have e : flip col (a :: t) = (a :: t).reverse := by simp [flip, p]
      have := descents_reverse col (a :: t)
      rw [e]; omega
    · have e : flip col (a :: t) = a :: flip col t := by simp [flip, p]
      have q := ih (h.resolve_left p)
      have c := (flip_perm col t).countP_eq (next col a)
      rw [e]; simp only [descents, c]; omega

/-- If no `k` exists the rule does nothing. -/
theorem flip_fixed {l : List α} (h : ¬ Odd col l) : flip col l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [Odd, not_or] at h
    simp [flip, h.1, ih h.2]

theorem flip_odd {l : List α} (h : Odd col l) : Odd col (flip col l) := by
  apply Classical.byContradiction
  intro n
  have e := flip_fixed col n
  rw [flip_flip] at e
  exact flip_changes col h (by rw [← e])

/-- No `k` exists precisely when each entry exceeds an even number of the entries in the
neighbouring columns. -/
theorem not_odd_iff (a : α) (t : List α) :
    ¬ Odd col (a :: t) ↔ t.countP (near col a) % 2 = 0 ∧ ¬ Odd col t := by
  have key : ∀ t : List α, ¬ Odd col t → pairs col t % 2 = 0 := by
    intro t ht
    cases t with
    | nil => rfl
    | cons b s => simp only [Odd, not_or] at ht; omega
  simp only [Odd, not_or, pairs]
  constructor
  · rintro ⟨h₁, h₂⟩; have := key t h₂; exact ⟨by omega, h₂⟩
  · rintro ⟨h₁, h₂⟩; have := key t h₂; exact ⟨by omega, h₂⟩

end General

/-! ### The sign of the unpaired fillings -/

section Sign

variable {α : Type} (col : α → Nat)

/-- `a` and `b` lie in neighbouring columns and the left one has an odd number. Columns are numbered
from 0. -/
def link (a b : α) : Bool :=
  (next col a b && col a % 2 == 1) || (next col b a && col b % 2 == 1)

def links : List α → Nat
  | [] => 0
  | a :: t => t.countP (link col a) + links t

theorem link_comm (a b : α) : link col a b = link col b a := by
  simp [link, Bool.or_comm]

theorem links_perm {l m : List α} (h : l.Perm m) : links col l = links col m := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [links, ih, h.countP_eq]
  | swap a b l =>
    simp only [links, List.countP_cons, link_comm col a b]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem link_even {a : α} (h : col a % 2 = 0) (b : α) :
    (if link col a b then 1 else 0 : Nat) = (if next col b a then 1 else 0) := by
  simp only [link, next, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  split <;> split <;> omega

theorem link_odd {a : α} (h : col a % 2 = 1) (b : α) :
    (if link col a b then 1 else 0 : Nat) = (if next col a b then 1 else 0) := by
  simp only [link, next, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  split <;> split <;> omega

theorem countP_congr' {p q : α → Bool} (t : List α)
    (h : ∀ b, (if p b then 1 else 0 : Nat) = if q b then 1 else 0) : t.countP p = t.countP q := by
  induction t with
  | nil => rfl
  | cons b t ih => simp only [List.countP_cons, ih, h b]

/-- In an unpaired filling the number of descents has the parity of the number of links. -/
theorem descents_links {l : List α} (h : ¬ Odd col l) :
    descents col l % 2 = links col l % 2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ⟨e, r⟩ := (not_odd_iff col a t).1 h
    have i := ih r
    have c := count_split col a t
    simp only [descents, links]
    rcases Nat.mod_two_eq_zero_or_one (col a) with z | z
    · rw [countP_congr' t (link_even col z)]; omega
    · rw [countP_congr' t (link_odd col z)]; omega

theorem not_odd_append {l m : List α} (h : ¬ Odd col l) (k : ¬ Odd col m)
    (e : ∀ a ∈ l, m.countP (near col a) % 2 = 0) : ¬ Odd col (l ++ m) := by
  induction l with
  | nil => exact k
  | cons a t ih =>
    have ⟨p, q⟩ := (not_odd_iff col a t).1 h
    rw [List.cons_append, not_odd_iff, List.countP_append]
    have := e a (List.mem_cons_self ..)
    exact ⟨by omega, ih q fun b hb => e b (List.mem_cons_of_mem _ hb)⟩

theorem not_odd_of_far {l : List α} (h : ∀ a ∈ l, ∀ b ∈ l, near col a b = false) :
    ¬ Odd col l := by
  induction l with
  | nil => exact id
  | cons a t ih =>
    rw [not_odd_iff]
    refine ⟨?_, ih fun b hb c hc => h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)⟩
    have : t.countP (near col a) = 0 := by
      rw [List.countP_eq_zero]
      intro b hb
      simp [h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb)]
    omega

end Sign

/-! ### Rectangular tables -/

/-- A cell is a pair (row, column), numbered from 0. -/
abbrev Cell := Nat × Nat

abbrev column : Cell → Nat := Prod.snd

/-- The cells of `h` rows and `N` columns, one column after another. -/
def cells (h : Nat) : Nat → List Cell
  | 0 => []
  | N + 1 => cells h N ++ (List.range h).map (fun r => (r, N))

/-- `l` lists the cells of the table by decreasing entry. -/
def Filling (h N : Nat) (l : List Cell) : Prop := l.Perm (cells h N)

theorem mem_cells {h N : Nat} {x : Cell} : x ∈ cells h N ↔ x.1 < h ∧ x.2 < N := by
  induction N with
  | zero => simp [cells]
  | succ N ih =>
    obtain ⟨r, c⟩ := x
    simp only [cells, List.mem_append, ih, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨a, h, rfl, rfl⟩)
      · exact ⟨h.1, by omega⟩
      · exact ⟨h, by omega⟩
    · rintro ⟨h₁, h₂⟩
      by_cases e : c < N
      · exact .inl ⟨h₁, e⟩
      · exact .inr ⟨r, h₁, rfl, by omega⟩

theorem cells_nodup (h N : Nat) : (cells h N).Nodup := by
  induction N with
  | zero => simp [cells]
  | succ N ih =>
    rw [cells, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun h e => h (by simpa using e)
    · intro a ha b hb e
      subst e
      have := (mem_cells.1 ha).2
      simp only [List.mem_map] at hb
      obtain ⟨r, _, rfl⟩ := hb
      simp at this

/-- Column `c` holds `h` cells. -/
theorem count_column (h N : Nat) (p : Cell → Bool) (c : Nat) (hp : ∀ x, p x = (x.2 == c)) :
    (cells h N).countP p = if c < N then h else 0 := by
  induction N with
  | zero => simp [cells]
  | succ N ih =>
    rw [cells, List.countP_append, ih]
    have : ((List.range h).map (fun r => (r, N))).countP p = if c = N then h else 0 := by
      split
      · rename_i e
        have : ((List.range h).map (fun r => (r, N))).countP p
            = ((List.range h).map (fun r => (r, N))).length := by
          rw [List.countP_eq_length]
          intro x hx
          obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
          simp [hp, e]
        rw [this]; simp
      · rename_i e
        rw [List.countP_eq_zero]
        intro x hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
        simp only [hp, beq_iff_eq]
        exact fun k => e k.symm
    rw [this]
    split <;> split <;> split <;> omega

theorem count_next (h N : Nat) (a : Cell) :
    (cells h N).countP (next column a) = if a.2 + 1 < N then h else 0 :=
  count_column h N _ _ fun _ => rfl

theorem count_prev (h N : Nat) (a : Cell) :
    (cells h N).countP (fun b => next column b a) = if 1 ≤ a.2 ∧ a.2 ≤ N then h else 0 := by
  by_cases z : 1 ≤ a.2
  · rw [count_column h N _ (a.2 - 1) fun x => ?_]
    · split <;> split <;> omega
    · simp only [next, column, Bool.beq_eq_decide_eq, decide_eq_decide]; omega
  · have : (cells h N).countP (fun b => next column b a) = 0 := by
      rw [List.countP_eq_zero]; intro b _; simp only [next, column, beq_iff_eq]; omega
    rw [this]; split <;> omega

theorem count_near (h N : Nat) (a : Cell) : (cells h N).countP (near column a)
    = (if a.2 + 1 < N then h else 0) + (if 1 ≤ a.2 ∧ a.2 ≤ N then h else 0) := by
  rw [count_split, count_next, count_prev]

theorem links_append {α : Type} (col : α → Nat) (l : List α) (a : α) :
    links col (l ++ [a]) = links col l + l.countP (link col a) := by
  induction l with
  | nil => simp [links]
  | cons b t ih =>
    simp only [List.cons_append, links, ih, List.countP_append, List.countP_cons, List.countP_nil,
      link_comm col a b]
    omega

/-- Cells of one column form no pairs. -/
theorem same_column (f : Cell → Cell → Bool) (hf : ∀ a b, a.2 = b.2 → f a b = false) (N k : Nat)
    (a : Cell) (ha : a.2 = N) : ((List.range k).map fun r => (r, N)).countP (f a) = 0 := by
  rw [List.countP_eq_zero]
  intro x hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
  simp [hf a (r, N) ha]

theorem near_same (a b : Cell) (h : a.2 = b.2) : near column a b = false := by
  simp only [near, next, column, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega

theorem link_same (a b : Cell) (h : a.2 = b.2) : link column a b = false := by
  simp only [link, next, column, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    ne_eq]; omega

theorem count_link (h N : Nat) (a : Cell) (ha : a.2 = N) :
    (cells h N).countP (link column a) = if N % 2 = 0 ∧ 1 ≤ N then h else 0 := by
  rcases Nat.mod_two_eq_zero_or_one N with z | z
  · rw [countP_congr' (cells h N) (link_even column (a := a) (by simpa [column, ha] using z)),
      count_prev]
    split <;> split <;> omega
  · rw [countP_congr' (cells h N) (link_odd column (a := a) (by simpa [column, ha] using z)),
      count_next]
    split <;> split <;> omega

theorem pairs_partial (h N k : Nat) :
    pairs column (cells h N ++ (List.range k).map fun r => (r, N))
      = pairs column (cells h N) + k * (if 1 ≤ N then h else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, pairs_append, ih,
      List.countP_append, count_near, same_column _ near_same N k (k, N) rfl, Nat.succ_mul]
    simp only []
    split <;> split <;> split <;> omega

theorem links_partial (h N k : Nat) :
    links column (cells h N ++ (List.range k).map fun r => (r, N))
      = links column (cells h N) + k * (if N % 2 = 0 ∧ 1 ≤ N then h else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc, links_append, ih,
      List.countP_append, count_link h N (k, N) rfl, same_column _ link_same N k (k, N) rfl,
      Nat.succ_mul]
    omega

/-- The number of compared pairs is `(N - 1) h ^ 2`. -/
theorem pairs_cells (h N : Nat) : pairs column (cells h N) = (N - 1) * (h * h) := by
  induction N with
  | zero => simp [cells, pairs]
  | succ N ih =>
    rw [cells, pairs_partial, ih]
    cases N with
    | zero => simp
    | succ N => simp [Nat.succ_mul]

theorem links_cells (h N : Nat) : links column (cells h N) = (N - 1) / 2 * (h * h) := by
  induction N with
  | zero => simp [cells, links]
  | succ N ih =>
    rw [cells, links_partial, ih]
    split
    · rename_i e
      have : (N + 1 - 1) / 2 = (N - 1) / 2 + 1 := by omega
      rw [this, Nat.succ_mul]
    · rename_i e
      have : (N + 1 - 1) / 2 = (N - 1) / 2 := by omega
      rw [this]; simp

/-- The odd-numbered columns hold the largest entries. -/
def witness (h N : Nat) : List Cell :=
  (cells h N).filter (fun a => a.2 % 2 == 1) ++ (cells h N).filter (fun a => !(a.2 % 2 == 1))

theorem witness_filling (h N : Nat) : Filling h N (witness h N) :=
  List.filter_append_perm _ _

theorem witness_unpaired (h N : Nat) (e : h % 2 = 0 ∨ N % 2 = 1) :
    ¬ Odd column (witness h N) := by
  apply not_odd_append
  · apply not_odd_of_far
    intro a ha b hb
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    simp only [near, next, column, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
  · apply not_odd_of_far
    intro a ha b hb
    simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at ha hb
    simp only [near, next, column, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
  · intro a ha
    simp only [List.mem_filter, beq_iff_eq] at ha
    have m := (mem_cells.1 ha.1).2
    have : ((cells h N).filter (fun a => !(a.2 % 2 == 1))).countP (near column a)
        = (cells h N).countP (near column a) := by
      rw [List.countP_filter]
      apply countP_congr'
      intro b
      simp only [near, next, column, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      split <;> split <;> omega
    rw [this, count_near]
    split <;> split <;> omega

/-! ### All orders of a list -/

def insertions {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: t => (a :: b :: t) :: (insertions a t).map (b :: ·)

def orders {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t => (orders t).flatMap (insertions a)

theorem mem_insertions {α : Type} {a : α} {t l : List α} :
    l ∈ insertions a t ↔ ∃ u v, t = u ++ v ∧ l = u ++ a :: v := by
  induction t generalizing l with
  | nil =>
    simp only [insertions, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨u, v, h, rfl⟩
      have := List.append_eq_nil_iff.1 h.symm
      simp [this.1, this.2]
  | cons b t ih =>
    simp only [insertions, List.mem_cons, List.mem_map, ih]
    constructor
    · rintro (rfl | ⟨m, ⟨u, v, rfl, rfl⟩, rfl⟩)
      · exact ⟨[], b :: t, rfl, rfl⟩
      · exact ⟨b :: u, v, rfl, rfl⟩
    · rintro ⟨u, v, h, rfl⟩
      cases u with
      | nil => left; simp at h; simp [h]
      | cons c u =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨_, ⟨u, v, rfl, rfl⟩, rfl⟩

theorem mem_orders {α : Type} {l m : List α} : m ∈ orders l ↔ m.Perm l := by
  induction l generalizing m with
  | nil => simp [orders]
  | cons a t ih =>
    simp only [orders, List.mem_flatMap, ih, mem_insertions]
    constructor
    · rintro ⟨s, hs, u, v, rfl, rfl⟩
      exact List.perm_middle.trans (hs.cons a)
    · intro h
      have : a ∈ m := h.mem_iff.2 (List.mem_cons_self ..)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem this
      exact ⟨u ++ v, (List.perm_middle.symm.trans h).cons_inv, u, v, rfl, rfl⟩

theorem insertions_nodup {α : Type} {a : α} {t : List α} (h : a ∉ t) : (insertions a t).Nodup := by
  induction t with
  | nil => simp [insertions]
  | cons b t ih =>
    simp only [List.mem_cons, not_or] at h
    rw [insertions, List.nodup_cons]
    constructor
    · intro m
      obtain ⟨x, _, e⟩ := List.mem_map.1 m
      simp only [List.cons.injEq] at e
      exact h.1 e.1.symm
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.1 (ih h.2)).imp fun h e => h (by simpa using e)

theorem split_unique {α : Type} {a : α} : ∀ {u v x y : List α}, a ∉ u ++ v → a ∉ x ++ y →
    u ++ a :: v = x ++ a :: y → u ++ v = x ++ y
  | [], v, [], y, _, _, h => by simpa using h
  | [], v, b :: x, y, _, k, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact (k (by simp [h.1])).elim
  | b :: u, v, [], y, k, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact (k (by simp [h.1])).elim
  | b :: u, v, c :: x, y, k, l, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.cons_append, List.mem_cons, not_or] at k l
    simp only [List.cons_append, List.cons.injEq]
    exact ⟨h.1, split_unique k.2 l.2 h.2⟩

theorem orders_nodup {α : Type} {l : List α} (h : l.Nodup) : (orders l).Nodup := by
  induction l with
  | nil => simp [orders]
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [orders, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun s hs => List.nodup_iff_pairwise_ne.1 (insertions_nodup fun m =>
      h.1 ((mem_orders.1 hs).mem_iff.1 m)), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 (ih h.2))
    intro s r hs hr ne x hx y hy e
    subst e
    obtain ⟨u, v, rfl, rfl⟩ := mem_insertions.1 hx
    obtain ⟨p, q, rfl, k⟩ := mem_insertions.1 hy
    exact ne (split_unique (fun m => h.1 ((mem_orders.1 hs).mem_iff.1 m))
      (fun m => h.1 ((mem_orders.1 hr).mem_iff.1 m)) k)

/-! ### Counting -/

theorem length_le {α : Type} [DecidableEq α] : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, m, h, s => by
    rw [List.nodup_cons] at h
    have ha : a ∈ m := s a (List.mem_cons_self ..)
    have := length_le (l := t) (m := m.erase a) h.2 fun x hx =>
      (List.mem_erase_of_ne fun e => h.1 (by rwa [← e])).2 (s x (List.mem_cons_of_mem _ hx))
    have e := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem count_le {α : Type} [DecidableEq α] {L : List α} (hL : L.Nodup) (f : α → α)
    (ff : ∀ x, f (f x) = x) (p q : α → Bool) (h : ∀ x ∈ L, p x = true → f x ∈ L ∧ q (f x) = true) :
    L.countP p ≤ L.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, ← List.length_map (f := f)]
  apply length_le
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact ((List.nodup_iff_pairwise_ne.1 hL).filter _).imp fun h e => h (by
      have := congrArg f e; rwa [ff, ff] at this)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_filter] at hx ⊢
    exact h x hx.1 hx.2

/-- Every entry exceeds an even number of the entries in the neighbouring columns. -/
def alternating {α : Type} (col : α → Nat) : List α → Bool
  | [] => true
  | a :: t => t.countP (near col a) % 2 == 0 && alternating col t

theorem alternating_iff {α : Type} (col : α → Nat) (l : List α) :
    alternating col l = true ↔ ¬ Odd col l := by
  induction l with
  | nil => simp [alternating, Odd]
  | cons a t ih => rw [not_odd_iff, ← ih]; simp [alternating]

/-- All fillings of the table with `h` rows and `N` columns, by decreasing entry. -/
def fillings (h N : Nat) : List (List Cell) := orders (cells h N)

theorem mem_fillings {h N : Nat} {l : List Cell} : l ∈ fillings h N ↔ l.Perm (cells h N) :=
  mem_orders

theorem fillings_nodup (h N : Nat) : (fillings h N).Nodup := orders_nodup (cells_nodup h N)

/-- Number of fillings with an even number of descents. -/
def evens (h N : Nat) : Nat := (fillings h N).countP fun l => descents column l % 2 == 0

/-- Number of fillings with an odd number of descents. -/
def odds (h N : Nat) : Nat := (fillings h N).countP fun l => descents column l % 2 == 1

/-- Number of fillings in which every entry exceeds an even number of the entries in the
neighbouring columns. -/
def alternatings (h N : Nat) : Nat := (fillings h N).countP (alternating column)

theorem countP_split {α : Type} (p q : α → Bool) (l : List α) :
    l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, ih]
    cases p a <;> cases q a <;> simp <;> omega

/-- The rule matches the paired fillings of the two parities. -/
theorem paired (h N : Nat) (r s : Nat) (hr : r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0) :
    (fillings h N).countP (fun l => descents column l % 2 == r && !alternating column l)
      ≤ (fillings h N).countP (fun l => descents column l % 2 == s && !alternating column l) := by
  apply count_le (fillings_nodup h N) (flip column) (flip_flip column)
  intro l hl p
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at p ⊢
  have o : Odd column l := by
    apply Classical.byContradiction
    intro n; rw [← alternating_iff] at n; simp [n] at p
  refine ⟨mem_fillings.2 ((flip_perm column l).trans (mem_fillings.1 hl)), ?_, ?_⟩
  · have := flip_changes column o; omega
  · have := flip_odd column o
    cases e : alternating column (flip column l) with
    | false => rfl
    | true => exact ((alternating_iff column _).1 e this).elim

theorem unpaired (h N r : Nat) : (fillings h N).countP (fun l => descents column l % 2 == r &&
    alternating column l) = if (N - 1) / 2 * (h * h) % 2 = r then alternatings h N else 0 := by
  have key : ∀ l ∈ fillings h N, alternating column l = true →
      descents column l % 2 = (N - 1) / 2 * (h * h) % 2 := by
    intro l hl a
    rw [descents_links column ((alternating_iff column l).1 a), links_perm column (mem_fillings.1 hl),
      links_cells]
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

/-- The two numbers differ by the number of alternating fillings. -/
theorem difference (h N : Nat) :
    if (N - 1) / 2 * (h * h) % 2 = 0 then evens h N = odds h N + alternatings h N
    else odds h N = evens h N + alternatings h N := by
  have a := paired h N 0 1 (.inl ⟨rfl, rfl⟩)
  have b := paired h N 1 0 (.inr ⟨rfl, rfl⟩)
  have c := countP_split (fun l => descents column l % 2 == 0) (alternating column) (fillings h N)
  have d := countP_split (fun l => descents column l % 2 == 1) (alternating column) (fillings h N)
  rw [unpaired] at c d
  simp only [evens, odds]
  split <;> rename_i e
  · rw [ite_eq_left e] at c; rw [ite_eq_right (by omega)] at d; omega
  · rw [ite_eq_right e] at c; rw [ite_eq_left (by omega)] at d; omega

theorem alternatings_pos (h N : Nat) (e : h % 2 = 0 ∨ N % 2 = 1) : 0 < alternatings h N := by
  rw [alternatings, List.countP_pos_iff]
  exact ⟨witness h N, mem_fillings.2 (witness_filling h N),
    (alternating_iff column _).2 (witness_unpaired h N e)⟩

theorem alternatings_zero (h N : Nat) (o : h % 2 = 1) (e : N % 2 = 0) (n : 0 < N) :
    alternatings h N = 0 := by
  rw [alternatings, List.countP_eq_zero]
  intro l hl a
  have u := (alternating_iff column l).1 a
  have p := pairs_perm column (mem_fillings.1 hl)
  rw [pairs_cells] at p
  have q : (N - 1) * (h * h) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod h h, o, show (N - 1) % 2 = 1 by omega]
  cases l with
  | nil => simp [pairs] at p; omega
  | cons a t => exact u (.inl (by rw [p]; exact q))

/-- An even number of rows: even totals win. -/
theorem even_rows (h N : Nat) (e : h % 2 = 0) : odds h N < evens h N := by
  have d := difference h N
  have p := alternatings_pos h N (.inl e)
  rw [ite_eq_left (by rw [Nat.mul_mod, Nat.mul_mod h h, e]; simp)] at d
  omega

/-- An odd number of rows and an even number of columns: a tie. -/
theorem odd_rows_even_columns (h N : Nat) (o : h % 2 = 1) (e : N % 2 = 0) (n : 0 < N) :
    evens h N = odds h N := by
  have d := difference h N
  rw [alternatings_zero h N o e n] at d
  split at d <;> omega

/-- An odd number of rows and `4 k + 1` columns: even totals win. -/
theorem odd_rows_one (h N : Nat) (o : h % 2 = 1) (e : N % 4 = 1) : odds h N < evens h N := by
  have d := difference h N
  have p := alternatings_pos h N (.inr (by omega))
  rw [ite_eq_left (by rw [Nat.mul_mod, Nat.mul_mod h h, o, show (N - 1) / 2 % 2 = 0 by omega])] at d
  omega

/-- An odd number of rows and `4 k + 3` columns: odd totals win. -/
theorem odd_rows_three (h N : Nat) (o : h % 2 = 1) (e : N % 4 = 3) : evens h N < odds h N := by
  have d := difference h N
  have p := alternatings_pos h N (.inr (by omega))
  rw [ite_eq_right (by rw [Nat.mul_mod, Nat.mul_mod h h, o, show (N - 1) / 2 % 2 = 1 by omega]; decide)] at d
  omega

/-- The rule sends each filling with an odd number of descents to one with an even number, and
different fillings to different ones, when the number of rows is even. -/
theorem pairing (h N : Nat) (e : h % 2 = 0) (l : List Cell) (hl : Filling h N l)
    (o : descents column l % 2 = 1) :
    Filling h N (flip column l) ∧ descents column (flip column l) % 2 = 0
      ∧ flip column (flip column l) = l := by
  refine ⟨(flip_perm column l).trans hl, ?_, flip_flip column l⟩
  have : Odd column l := by
    apply Classical.byContradiction
    intro n
    have := descents_links column n
    rw [links_perm column hl, links_cells, Nat.mul_mod, Nat.mul_mod h h, e] at this
    simp at this; omega
  have := flip_changes column this
  omega

/-! Values from the question: 2, 8, 144 for two rows and one, two, three columns. -/
example : (evens 2 1, odds 2 1) = (2, 0) := by decide
example : (evens 2 2, odds 2 2) = (16, 8) := by decide +kernel
example : (evens 2 3, odds 2 3) = (432, 288) := by decide +kernel

end Columns

#print axioms Columns.pairing
#print axioms Columns.even_rows
#print axioms Columns.odd_rows_even_columns
#print axioms Columns.odd_rows_one
#print axioms Columns.odd_rows_three
#print axioms Columns.difference
