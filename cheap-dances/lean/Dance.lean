/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

Dancers stand in a row and are rearranged step by step. A step costs the sum of the distances by which the dancers move.
How cheaply can every two of them stand next to each other at some time?

* `Dance.least_cost`: the least cost is `(n-1)(n-2)` if no step reverses the order of three dancers.
* `Dance.fewest_exchanges`: `(n-1)(n-2)/2` exchanges of neighbours are necessary and sufficient.
* `Dance.any_lower`: with arbitrary steps the cost is at least `2(n-1)(n-2)/3`.
* `Dance.question`, `Dance.thirty_four`: two dances of eight dancers, with cost 42 and 34.

Lean 4 core library only.
-/

namespace Dance

/-! ### Exchanges of neighbours in terms of places

`P s` is the place of the dancer `s`. The exchange `(a, b)` turns `a b` into `b a`. The dancers are the members of a list `D`.
The statements about rows as lists follow below. -/

abbrev Mv := Nat × Nat

/-- The places after the exchange `m`. -/
def mv (P : Nat → Int) (m : Mv) : Nat → Int :=
  fun s => if s = m.1 then P m.2 else if s = m.2 then P m.1 else P s

/-- In each exchange `(a, b)` of the list, `a` stands directly on the left of `b`. -/
def Run (D : List Nat) : (Nat → Int) → List Mv → Prop
  | _, [] => True
  | P, m :: ms => (m.1 ∈ D ∧ m.2 ∈ D ∧ P m.2 = P m.1 + 1) ∧ Run D (mv P m) ms

/-- The places after all exchanges. -/
def fin : (Nat → Int) → List Mv → (Nat → Int)
  | P, [] => P
  | P, m :: ms => fin (mv P m) ms

/-- `s` stands directly on the left of `t` at some time. -/
def Met : (Nat → Int) → List Mv → Nat → Nat → Prop
  | P, [], s, t => P t = P s + 1
  | P, m :: ms, s, t => P t = P s + 1 ∨ Met (mv P m) ms s t

/-- Different dancers have different places. -/
def Inj (D : List Nat) (P : Nat → Int) : Prop := ∀ s ∈ D, ∀ t ∈ D, P s = P t → s = t

/-- Every two dancers meet. -/
def Complete (D : List Nat) (P : Nat → Int) (ms : List Mv) : Prop :=
  ∀ s ∈ D, ∀ t ∈ D, s ≠ t → Met P ms s t ∨ Met P ms t s

variable {D : List Nat} {P Q : Nat → Int} {u v ms : List Mv} {m : Mv} {s t : Nat}

theorem run_append : Run D P (u ++ v) ↔ Run D P u ∧ Run D (fin P u) v := by
  induction u generalizing P with
  | nil => simp [Run, fin]
  | cons m u ih => simp only [List.cons_append, Run, fin, ih, and_assoc]

theorem fin_append : fin P (u ++ v) = fin (fin P u) v := by
  induction u generalizing P with
  | nil => rfl
  | cons m u ih => simp only [List.cons_append, fin, ih]

theorem met_start (h : P t = P s + 1) : Met P ms s t := by
  cases ms with
  | nil => exact h
  | cons m ms => exact Or.inl h

theorem met_append : Met P (u ++ v) s t ↔ Met P u s t ∨ Met (fin P u) v s t := by
  induction u generalizing P with
  | nil => exact ⟨fun h => Or.inr h, fun h => h.elim met_start id⟩
  | cons m u ih => simp only [List.cons_append, Met, fin, ih, or_assoc]

theorem inj_mv (h : Inj D P) (h1 : m.1 ∈ D) (h2 : m.2 ∈ D) : Inj D (mv P m) := by
  intro s hs t ht e
  unfold mv at e
  have a1 := h s hs t ht; have a2 := h s hs m.1 h1; have a3 := h s hs m.2 h2
  have a4 := h m.1 h1 t ht; have a5 := h m.2 h2 t ht; have a6 := h m.1 h1 m.2 h2
  have a7 := h m.2 h2 m.1 h1
  grind

theorem inj_fin (h : Inj D P) (hr : Run D P u) : Inj D (fin P u) := by
  induction u generalizing P with
  | nil => exact h
  | cons m u ih => exact ih (inj_mv h hr.1.1 hr.1.2.1) hr.2

/-- An exchange of `a` and `b` is a meeting of `a` and `b`. -/
theorem met_of_mem (hr : Run D P ms) (h : (s, t) ∈ ms) : Met P ms s t := by
  induction ms generalizing P with
  | nil => cases h
  | cons m ms ih =>
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Or.inl hr.1.2.2
    · exact Or.inr (ih hr.2 h)

theorem mem_of_run (hr : Run D P ms) (h : (s, t) ∈ ms) : s ∈ D ∧ t ∈ D := by
  induction ms generalizing P with
  | nil => cases h
  | cons m ms ih =>
    rcases List.mem_cons.1 h with h | h
    · subst h; exact ⟨hr.1.1, hr.1.2.1⟩
    · exact ih hr.2 h

/-- Two dancers keep their order unless they change places. -/
theorem lt_mv (hi : Inj D P) (hm : m.1 ∈ D ∧ m.2 ∈ D ∧ P m.2 = P m.1 + 1) (hs : s ∈ D) (ht : t ∈ D)
    (h : P s < P t) (hne : (s, t) ≠ m) : mv P m s < mv P m t := by
  obtain ⟨a, b⟩ := m
  have a2 := hi s hs a hm.1; have a3 := hi s hs b hm.2.1
  have a4 := hi t ht a hm.1; have a5 := hi t ht b hm.2.1
  have hne' : ¬ (s = a ∧ t = b) := fun e => hne (by rw [e.1, e.2])
  have := hm.2.2
  simp only [mv] at *
  grind

theorem lt_fin (hi : Inj D P) (hr : Run D P ms) (hs : s ∈ D) (ht : t ∈ D)
    (h : P s < P t) (hne : (s, t) ∉ ms) : fin P ms s < fin P ms t := by
  induction ms generalizing P with
  | nil => exact h
  | cons m ms ih =>
    simp only [List.mem_cons, not_or] at hne
    exact ih (inj_mv hi hr.1.1 hr.1.2.1) hr.2 (lt_mv hi hr.1 hs ht h hne.1) hne.2

theorem not_met_of_lt (hi : Inj D P) (hr : Run D P ms) (hs : s ∈ D) (ht : t ∈ D)
    (h : P s < P t) (hne : (s, t) ∉ ms) : ¬ Met P ms t s := by
  induction ms generalizing P with
  | nil => intro e; simp only [Met] at e; omega
  | cons m ms ih =>
    simp only [List.mem_cons, not_or] at hne
    intro e
    rcases e with e | e
    · omega
    · exact ih (inj_mv hi hr.1.1 hr.1.2.1) hr.2 (lt_mv hi hr.1 hs ht h hne.1) hne.2 e

/-- Somebody who is always between `s` and `r` keeps them apart. -/
theorem not_met_of_between {r : Nat} (hi : Inj D P) (hr : Run D P ms) (hs : s ∈ D) (ht : t ∈ D) (hq : r ∈ D)
    (h1 : P s < P t) (h2 : P t < P r) (n1 : (s, t) ∉ ms) (n2 : (t, r) ∉ ms) : ¬ Met P ms s r := by
  induction ms generalizing P with
  | nil => intro e; simp only [Met] at e; omega
  | cons m ms ih =>
    simp only [List.mem_cons, not_or] at n1 n2
    intro e
    rcases e with e | e
    · omega
    · exact ih (inj_mv hi hr.1.1 hr.1.2.1) hr.2 (lt_mv hi hr.1 hs ht h1 n1.1) (lt_mv hi hr.1 ht hq h2 n2.1) n1.2 n2.2 e


/-! ### Leaving out a dancer -/

def del (z : Nat) (ms : List Mv) : List Mv := ms.filter (fun m => !(m.1 == z || m.2 == z))

def cnt (z : Nat) (ms : List Mv) : Nat := ms.countP (fun m => m.1 == z || m.2 == z)

theorem del_length (z : Nat) (ms : List Mv) : (del z ms).length + cnt z ms = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold del cnt at *
    rw [List.countP_cons, List.filter_cons, List.length_cons]
    by_cases h : (m.1 == z || m.2 == z) = true
    · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]; omega
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega

/-- `P'` arises from `P` when `z` leaves and the row closes up. -/
def Gone (D : List Nat) (z : Nat) (P P' : Nat → Int) : Prop :=
  ∀ s ∈ D, s ≠ z → P' s = if P z < P s then P s - 1 else P s

theorem gone_mv {z : Nat} {P' : Nat → Int} (hi : Inj D P) (hg : Gone D z P P')
    (hm : m.1 ∈ D ∧ m.2 ∈ D ∧ P m.2 = P m.1 + 1) (h : m.1 = z ∨ m.2 = z) : Gone D z (mv P m) P' := by
  obtain ⟨a, b⟩ := m
  intro s hs hne
  have g := hg s hs hne
  have i1 := hi s hs a hm.1; have i2 := hi s hs b hm.2.1; have i3 := hm.2.2
  simp only [mv] at *
  grind

theorem gone_mv' {z : Nat} {P' : Nat → Int} (hi : Inj D P) (hz : z ∈ D) (hg : Gone D z P P')
    (hm : m.1 ∈ D ∧ m.2 ∈ D ∧ P m.2 = P m.1 + 1) (h1 : m.1 ≠ z) (h2 : m.2 ≠ z) :
    P' m.2 = P' m.1 + 1 ∧ Gone D z (mv P m) (mv P' m) := by
  obtain ⟨a, b⟩ := m
  have g1 := hg a hm.1 h1; have g2 := hg b hm.2.1 h2; have i3 := hm.2.2
  have i4 := hi z hz a hm.1; have i5 := hi z hz b hm.2.1
  simp only at *
  constructor
  · grind
  · intro s hs hne
    have g := hg s hs hne
    have z1 : z ≠ a := fun e => h1 e.symm
    have z2 : z ≠ b := fun e => h2 e.symm
    simp only [mv, z1, z2, ite_false]
    by_cases e1 : s = a
    · subst e1; simp only [ite_true]; exact g2
    · by_cases e2 : s = b
      · subst e2; simp only [e1, ite_true, ite_false]; exact g1
      · simp only [e1, e2, ite_false]; exact g

theorem gone_run {z : Nat} {P' : Nat → Int} {D' : List Nat} (hi : Inj D P) (hz : z ∈ D) (hg : Gone D z P P')
    (hD : ∀ s ∈ D, s ≠ z → s ∈ D') (hr : Run D P ms) : Run D' P' (del z ms) := by
  induction ms generalizing P P' with
  | nil => trivial
  | cons m ms ih =>
    have hi' := inj_mv hi hr.1.1 hr.1.2.1
    by_cases h : m.1 = z ∨ m.2 = z
    · have : del z (m :: ms) = del z ms := by
        unfold del; exact List.filter_cons_of_neg (by rcases h with h | h <;> simp [h])
      rw [this]; exact ih hi' (gone_mv hi hg hr.1 h) hr.2
    · have h' := not_or.1 h
      have : del z (m :: ms) = m :: del z ms := by
        unfold del; exact List.filter_cons_of_pos (by simpa using h')
      rw [this]
      have g := gone_mv' hi hz hg hr.1 h'.1 h'.2
      exact ⟨⟨hD _ hr.1.1 h'.1, hD _ hr.1.2.1 h'.2, g.1⟩, ih hi' g.2 hr.2⟩

theorem gone_met {z : Nat} {P' : Nat → Int} (hi : Inj D P) (hz : z ∈ D) (hg : Gone D z P P')
    (hr : Run D P ms) (hs : s ∈ D) (ht : t ∈ D) (h1 : s ≠ z) (h2 : t ≠ z) (h : Met P ms s t) :
    Met P' (del z ms) s t := by
  have key : ∀ {P P' : Nat → Int}, Inj D P → Gone D z P P' → P t = P s + 1 → P' t = P' s + 1 := by
    intro P P' hi hg e
    have g1 := hg s hs h1; have g2 := hg t ht h2
    have i1 := hi z hz s hs; have i2 := hi z hz t ht
    grind
  induction ms generalizing P P' with
  | nil => exact key hi hg h
  | cons m ms ih =>
    have hi' := inj_mv hi hr.1.1 hr.1.2.1
    rcases h with h | h
    · exact met_start (key hi hg h)
    by_cases h' : m.1 = z ∨ m.2 = z
    · have : del z (m :: ms) = del z ms := by
        unfold del; exact List.filter_cons_of_neg (by rcases h' with h | h <;> simp [h])
      rw [this]; exact ih hi' (gone_mv hi hg hr.1 h') hr.2 h
    · have h' := not_or.1 h'
      have : del z (m :: ms) = m :: del z ms := by
        unfold del; exact List.filter_cons_of_pos (by simpa using h')
      rw [this]
      exact Or.inr (ih hi' (gone_mv' hi hz hg hr.1 h'.1 h'.2).2 hr.2 h)

/-- The row without `z`. -/
def drop (z : Nat) (P : Nat → Int) : Nat → Int := fun s => if P z < P s then P s - 1 else P s

theorem gone_drop (z : Nat) : Gone D z P (drop z P) := fun _ _ _ => rfl

theorem inj_drop {z : Nat} {D' : List Nat} (hi : Inj D P) (hz : z ∈ D) (hD : ∀ s ∈ D', s ∈ D ∧ s ≠ z) :
    Inj D' (drop z P) := by
  intro s hs t ht e
  have i1 := hi z hz s (hD s hs).1; have i2 := hi z hz t (hD t ht).1; have i3 := hi s (hD s hs).1 t (hD t ht).1
  have n1 := (hD s hs).2; have n2 := (hD t ht).2
  simp only [drop] at e
  grind

/-! ### Counting -/

theorem sum_add (D : List Nat) (f g : Nat → Nat) : (D.map (fun z => f z + g z)).sum = (D.map f).sum + (D.map g).sum := by
  induction D with
  | nil => rfl
  | cons a D ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_zero (D : List Nat) (a : Nat) (h : a ∉ D) : (D.map (fun z => if a = z then 1 else 0)).sum = 0 := by
  induction D with
  | nil => rfl
  | cons b D ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, ite_eq_right h.1]

theorem sum_one {D : List Nat} {a : Nat} (hn : D.Nodup) (h : a ∈ D) :
    (D.map (fun z => if a = z then 1 else 0)).sum = 1 := by
  induction D with
  | nil => cases h
  | cons b D ih =>
    simp only [List.nodup_cons] at hn
    by_cases e : a = b
    · subst e; simp only [List.map_cons, List.sum_cons, sum_zero D a hn.1, ite_true]
    · have : a ∈ D := (List.mem_cons.1 h).resolve_left e
      simp only [List.map_cons, List.sum_cons, ih hn.2 this, ite_eq_right e]

theorem sum_cnt (hn : D.Nodup) (hr : Run D P ms) : (D.map (fun z => cnt z ms)).sum = 2 * ms.length := by
  induction ms generalizing P with
  | nil =>
    have : (fun z => cnt z []) = fun _ => 0 := by funext z; rfl
    rw [this]
    clear hr hn
    induction D with
    | nil => rfl
    | cons a D ih => simp only [List.map_cons, List.sum_cons, ih, List.length_nil]
  | cons m ms ih =>
    have hne : m.1 ≠ m.2 := by intro e; have := hr.1.2.2; rw [e] at this; omega
    have : (fun z => cnt z (m :: ms)) = fun z => (cnt z ms + (if m.1 = z then 1 else 0)) + (if m.2 = z then 1 else 0) := by
      funext z
      unfold cnt
      rw [List.countP_cons]
      by_cases h1 : m.1 = z
      · have h2 : m.2 ≠ z := fun e => hne (h1.trans e.symm)
        simp [h1, h2]
      · by_cases h2 : m.2 = z <;> simp [h1, h2]
    rw [this, sum_add, sum_add, ih hr.2, sum_one hn hr.1.1, sum_one hn hr.1.2.1, List.length_cons]; omega

theorem sum_le {D : List Nat} {f : Nat → Nat} {c : Nat} (h : ∀ z ∈ D, f z ≤ c) : (D.map f).sum ≤ D.length * c := by
  induction D with
  | nil => simp
  | cons a D ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

theorem sum_tight {D : List Nat} {f : Nat → Nat} {c : Nat} (h : ∀ z ∈ D, f z ≤ c) (e : D.length * c ≤ (D.map f).sum) :
    ∀ z ∈ D, f z = c := by
  induction D with
  | nil => intro z hz; cases hz
  | cons a D ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := sum_le (fun z hz => h z (List.mem_cons_of_mem a hz))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at e
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · omega
    · exact ih (fun z hz => h z (List.mem_cons_of_mem a hz)) (by omega) z hz

/-- The claim for rows of `n` dancers. -/
def Bound (n : Nat) : Prop :=
  ∀ (D : List Nat) (P : Nat → Int) (ms : List Mv), D.Nodup → D.length = n → Inj D P → Run D P ms →
    Complete D P ms → (n - 1) * (n - 2) ≤ 2 * ms.length

/-- A complete schedule that is too short, for `k + 3` dancers. -/
structure Short (D : List Nat) (k : Nat) (P : Nat → Int) (ms : List Mv) : Prop where
  inj : Inj D P
  run : Run D P ms
  com : Complete D P ms
  len : 2 * ms.length < (k + 2) * (k + 1)

theorem drop_bound {k z : Nat} (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3) (hi : Inj D P)
    (hr : Run D P ms) (hz : z ∈ D)
    (hc : ∀ s ∈ D, ∀ t ∈ D, s ≠ z → t ≠ z → s ≠ t → Met P ms s t ∨ Met P ms t s) :
    (k + 1) * k + 2 * cnt z ms ≤ 2 * ms.length := by
  have hD : ∀ s, s ∈ D.erase z ↔ s ≠ z ∧ s ∈ D := fun s => hn.mem_erase_iff
  have hr' := gone_run (D' := D.erase z) hi hz (gone_drop z) (fun s hs h => (hD s).2 ⟨h, hs⟩) hr
  have := hB (D.erase z) (drop z P) (del z ms) (hn.erase z) (by rw [List.length_erase_of_mem hz, hl]; rfl)
    (inj_drop hi hz (fun s hs => ⟨((hD s).1 hs).2, ((hD s).1 hs).1⟩)) hr'
    (fun s hs t ht h => by
      have hs' := (hD s).1 hs; have ht' := (hD t).1 ht
      rcases hc s hs'.2 t ht'.2 hs'.1 ht'.1 h with h | h
      · exact Or.inl (gone_met hi hz (gone_drop z) hr hs'.2 ht'.2 hs'.1 ht'.1 h)
      · exact Or.inr (gone_met hi hz (gone_drop z) hr ht'.2 hs'.2 ht'.1 hs'.1 h))
  have e := del_length z ms
  have e1 : k + 2 - 1 = k + 1 := rfl
  have e2 : k + 2 - 2 = k := rfl
  rw [e1, e2] at this
  omega

theorem Short.tight {k : Nat} (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3) (h : Short D k P ms) :
    2 * ms.length = (k + 3) * k ∧ ∀ z ∈ D, cnt z ms = k := by
  have hb : ∀ z ∈ D, (k + 1) * k + 2 * cnt z ms ≤ 2 * ms.length := fun z hz =>
    drop_bound hB hn hl h.inj h.run hz (fun s hs t ht _ _ e => h.com s hs t ht e)
  have hs := sum_cnt hn h.run
  have hlen := h.len
  -- even numbers
  obtain ⟨q, hq⟩ : ∃ q, (k + 1) * k = 2 * q := by
    clear hb hlen hl hB h
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have a1 : (k + 1 + 1) * (k + 1) = k * (k + 1) + 2 * (k + 1) := Nat.add_mul k 2 (k + 1)
      have a2 := Nat.mul_comm k (k + 1)
      exact ⟨q + k + 1, by omega⟩
  have e1 : (k + 2) * (k + 1) = 2 * q + 2 * (k + 1) := by
    rw [← hq, Nat.mul_comm (k + 1) k, ← Nat.add_mul]
  have e2 : (k + 3) * k = 2 * q + 2 * k := by rw [← hq, ← Nat.add_mul]
  rw [e1] at hlen
  rw [e2]
  obtain ⟨r, hr⟩ : ∃ r, ms.length = q + r := by
    rcases D with _ | ⟨a, D⟩
    · simp at hl
    · have := hb a (List.mem_cons_self ..); exact ⟨ms.length - q, by omega⟩
  have hle : ∀ z ∈ D, cnt z ms ≤ r := fun z hz => by have := hb z hz; omega
  have h1 := sum_le hle
  rw [hs, hl] at h1
  have e3 : (k + 3) * r = (k + 1) * r + 2 * r := by rw [← Nat.add_mul]
  have e4 : (k + 1) * k ≤ (k + 1) * r := by omega
  have hge := Nat.le_of_mul_le_mul_left e4 (Nat.succ_pos k)
  refine ⟨by omega, sum_tight (fun z hz => by have := hle z hz; omega) ?_⟩
  rw [hs, hl, e2]; omega


/-! ### The first exchange of a schedule that is too short -/

theorem cnt_skip {b c z : Nat} (h1 : b ≠ z) (h2 : c ≠ z) : cnt z ((b, c) :: ms) = cnt z ms := by
  unfold cnt
  rw [List.countP_cons]
  simp [h1, h2]

theorem first_left {k b c : Nat} (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3)
    (h : Short D k P ((b, c) :: ms)) :
    ∃ a ∈ D, P b = P a + 1 ∧ ¬ Met (mv P (b, c)) ms a b ∧ ¬ Met (mv P (b, c)) ms b a := by
  refine Classical.byContradiction fun H => ?_
  have hb : b ∈ D := h.run.1.1
  have hc : c ∈ D := h.run.1.2.1
  have hbc : P c = P b + 1 := h.run.1.2.2
  have hi1 : Inj D (mv P (b, c)) := inj_mv h.inj hb hc
  have key : ∀ s ∈ D, ∀ t ∈ D, P t = P s + 1 →
      s = c ∨ Met (mv P (b, c)) ms s t ∨ Met (mv P (b, c)) ms t s := by
    intro s hs t ht e
    by_cases h1 : s = c
    · exact Or.inl h1
    by_cases h2 : t = b
    · subst h2
      refine Or.inr (Classical.byContradiction fun h3 => H ⟨s, hs, e, ?_⟩)
      exact not_or.1 h3
    by_cases h3 : s = b
    · subst h3
      have : t = c := h.inj t ht c hc (by omega)
      subst this
      refine Or.inr (Or.inr (met_start ?_))
      have hne : t ≠ s := h2
      simp only [mv, ite_true, hne, ite_false]; exact e
    · have h4 : t ≠ c := fun e' => h3 (h.inj s hs b hb (by subst e'; omega))
      refine Or.inr (Or.inl (met_start ?_))
      simp only [mv, h1, h2, h3, h4, ite_false]; exact e
  have t0 := h.tight hB hn hl
  have hlen : ((b, c) :: ms).length = ms.length + 1 := rfl
  rw [hlen] at t0
  by_cases hd : ∃ d ∈ D, P d = P c + 1
  · obtain ⟨d, hd, hcd⟩ := hd
    have hall : ∀ s ∈ D, ∀ t ∈ D, s ≠ d → t ≠ d → s ≠ t →
        Met (mv P (b, c)) ms s t ∨ Met (mv P (b, c)) ms t s := by
      intro s hs t ht n1 n2 hne
      rcases h.com s hs t ht hne with (e | e) | (e | e)
      · rcases key s hs t ht e with e' | e'
        · exact absurd (h.inj t ht d hd (by rw [e, e', hcd])) n2
        · exact e'
      · exact Or.inl e
      · rcases key t ht s hs e with e' | e'
        · exact absurd (h.inj s hs d hd (by rw [e, e', hcd])) n1
        · exact e'.symm
      · exact Or.inr e
    have b1 := drop_bound hB hn hl hi1 h.run.2 hd hall
    have b2 := t0.2 d hd
    rw [cnt_skip (by intro e; subst e; omega) (by intro e; subst e; omega)] at b2
    have e2 : (k + 3) * k = (k + 1) * k + 2 * k := by rw [← Nat.add_mul]
    omega
  · have hs : Short D k (mv P (b, c)) ms := by
      refine ⟨hi1, h.run.2, ?_, by have := h.len; rw [hlen] at this; omega⟩
      intro s hs t ht hne
      rcases h.com s hs t ht hne with (e | e) | (e | e)
      · rcases key s hs t ht e with e' | e'
        · exact absurd ⟨t, ht, by rw [e, e']⟩ hd
        · exact e'
      · exact Or.inl e
      · rcases key t ht s hs e with e' | e'
        · exact absurd ⟨s, hs, by rw [e, e']⟩ hd
        · exact e'.symm
      · exact Or.inr e
    have := (hs.tight hB hn hl).1
    omega

/-! ### Mirror image -/

def rev (P : Nat → Int) : Nat → Int := fun s => - P s

def flip (ms : List Mv) : List Mv := ms.map (fun m => (m.2, m.1))

theorem mv_rev (P : Nat → Int) (m : Mv) : mv (rev P) (m.2, m.1) = rev (mv P m) := by
  funext s
  obtain ⟨a, b⟩ := m
  simp only [mv, rev]
  grind

theorem run_rev (hr : Run D P ms) : Run D (rev P) (flip ms) := by
  induction ms generalizing P with
  | nil => trivial
  | cons m ms ih =>
    refine ⟨⟨hr.1.2.1, hr.1.1, ?_⟩, ?_⟩
    · have := hr.1.2.2; simp only [rev]; omega
    · show Run D (mv (rev P) (m.2, m.1)) (flip ms)
      rw [mv_rev]; exact ih hr.2

theorem met_rev : Met (rev P) (flip ms) t s ↔ Met P ms s t := by
  induction ms generalizing P with
  | nil => simp only [flip, List.map_nil, Met, rev]; omega
  | cons m ms ih =>
    show (rev P s = rev P t + 1 ∨ Met (mv (rev P) (m.2, m.1)) (flip ms) t s) ↔ _
    rw [mv_rev, ih]
    simp only [Met, rev]
    constructor <;> rintro (h | h)
    · left; omega
    · right; exact h
    · left; omega
    · right; exact h

theorem mem_flip {a b : Nat} : (a, b) ∈ flip ms ↔ (b, a) ∈ ms := by
  unfold flip
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨c, d⟩, h, e⟩; cases e; exact h
  · intro h; exact ⟨(b, a), h, rfl⟩

theorem inj_rev (h : Inj D P) : Inj D (rev P) := fun s hs t ht e => h s hs t ht (by simp only [rev] at e; omega)

theorem short_rev {k : Nat} (h : Short D k P ms) : Short D k (rev P) (flip ms) :=
  ⟨inj_rev h.inj, run_rev h.run,
   fun s hs t ht hne => (h.com s hs t ht hne).elim (fun e => Or.inr (met_rev.2 e)) (fun e => Or.inl (met_rev.2 e)),
   by unfold flip; rw [List.length_map]; exact h.len⟩

theorem first_right {k b c : Nat} (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3)
    (h : Short D k P ((b, c) :: ms)) :
    ∃ d ∈ D, P d = P c + 1 ∧ ¬ Met (mv P (b, c)) ms c d ∧ ¬ Met (mv P (b, c)) ms d c := by
  obtain ⟨d, hd, e, h1, h2⟩ := first_left hB hn hl (b := c) (c := b) (ms := flip ms) (P := rev P) (short_rev h)
  have e' : mv (rev P) (c, b) = rev (mv P (b, c)) := mv_rev P (b, c)
  rw [e'] at h1 h2
  exact ⟨d, hd, by simp only [rev] at e; omega, fun x => h1 (met_rev.2 x), fun x => h2 (met_rev.2 x)⟩

/-! ### Two types of dancers -/

/-- `s` is on the left of `t` and they never change places: then `s` has type `L` and `t` does not. -/
def Typed (D : List Nat) (L : Nat → Prop) (P : Nat → Int) (ms : List Mv) : Prop :=
  ∀ s ∈ D, ∀ t ∈ D, P s < P t → (s, t) ∉ ms → L s ∧ ¬ L t

theorem typed_exists (hi : Inj D P) (hr : Run D P ms) (hc : Complete D P ms) : ∃ L, Typed D L P ms := by
  refine ⟨fun s => ∃ t ∈ D, P s < P t ∧ (s, t) ∉ ms, fun s hs t ht h hne => ⟨⟨t, ht, h, hne⟩, ?_⟩⟩
  rintro ⟨r, hr', h', hne'⟩
  have n1 := not_met_of_between hi hr hs ht hr' h h' hne hne'
  have n2 := not_met_of_lt hi hr hs hr' (by omega) (fun e => n1 (met_of_mem hr e))
  rcases hc s hs r hr' (by intro e; subst e; omega) with e | e
  · exact n1 e
  · exact n2 e

structure Ok (D : List Nat) (k : Nat) (L : Nat → Prop) (P : Nat → Int) (ms : List Mv) : Prop where
  sh : Short D k P ms
  typ : Typed D L P ms

/-- An exchange `R L → L R`. -/
def Good (L : Nat → Prop) (m : Mv) : Prop := ¬ L m.1 ∧ L m.2

theorem first_good {k b c : Nat} {L : Nat → Prop} (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3)
    (h : Ok D k L P ((b, c) :: ms)) :
    ¬ L b ∧ L c ∧ ∃ a ∈ D, P b = P a + 1 ∧ L a ∧ ¬ Met (mv P (b, c)) ms a b := by
  obtain ⟨a, ha, e, h1, _⟩ := first_left hB hn hl h.sh
  obtain ⟨d, hd, e', h2, _⟩ := first_right hB hn hl h.sh
  have hbc := h.sh.run.1.2.2
  have r := h.sh.run.2
  have t1 := h.typ a ha b h.sh.run.1.1 (by omega) (by
    intro x
    rcases List.mem_cons.1 x with x | x
    · cases x; omega
    · exact h1 (met_of_mem r x))
  have t2 := h.typ c h.sh.run.1.2.1 d hd (by omega) (by
    intro x
    rcases List.mem_cons.1 x with x | x
    · cases x; simp only at hbc; omega
    · exact h2 (met_of_mem r x))
  exact ⟨t1.2, t2.1, a, ha, e, t1.1, h1⟩

/-- Good exchanges bring no new pair `L R` together. -/
theorem good_step {L : Nat → Prop} (hi : Inj D P) (hm : m.1 ∈ D ∧ m.2 ∈ D ∧ P m.2 = P m.1 + 1) (hg : Good L m)
    (hs : s ∈ D) (ht : t ∈ D) (h1 : L s) (h2 : ¬ L t) (hlt : P s < P t) (h : mv P m t = mv P m s + 1) :
    P t = P s + 1 := by
  obtain ⟨y, x⟩ := m
  have n1 : s ≠ y := fun e => hg.1 (e ▸ h1)
  have n2 : t ≠ x := fun e => h2 (e ▸ hg.2)
  have i1 := hi t ht x hm.2.1
  have i2 := hi s hs y hm.1
  have := hm.2.2
  simp only [mv, n1, n2, ite_false] at *
  by_cases e1 : s = x
  · subst e1
    by_cases e2 : t = y
    · subst e2; omega
    · simp only [e2, ite_true, ite_false] at h
      exact absurd (i1 (by omega)) id
  · by_cases e2 : t = y
    · subst e2
      simp only [e1, ite_true, ite_false] at h
      exact absurd (i2 (by omega)) id
    · simp only [e1, e2, ite_false] at h; exact h

theorem met_good {L : Nat → Prop} (hi : Inj D P) (hr : Run D P u) (hg : ∀ g ∈ u, Good L g)
    (hs : s ∈ D) (ht : t ∈ D) (h1 : L s) (h2 : ¬ L t) (hlt : P s < P t) (h : Met P u s t) : P t = P s + 1 := by
  induction u generalizing P with
  | nil => exact h
  | cons m u ih =>
    rcases h with h | h
    · exact h
    have g := hg m (List.mem_cons_self ..)
    refine good_step hi hr.1 g hs ht h1 h2 hlt ?_
    refine ih (inj_mv hi hr.1.1 hr.1.2.1) hr.2 (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (lt_mv hi hr.1 hs ht hlt ?_) h
    intro e; rw [← e] at g; exact g.1 h1

theorem met_end (h : fin P u t = fin P u s + 1) : Met P u s t := by
  induction u generalizing P with
  | nil => exact h
  | cons m u ih => exact Or.inr (ih h)

/-- A stretch of the schedule may be replaced by another one. -/
theorem Ok.replace {k : Nat} {L : Nat → Prop} {p w : List Mv} (h : Ok D k L P (p ++ (u ++ v)))
    (hw : Run D (fin P p) w) (hf : fin (fin P p) w = fin (fin P p) u) (hlen : w.length = u.length)
    (hmem : ∀ x, x ∈ u → x ∈ w)
    (hneed : ∀ s ∈ D, ∀ t ∈ D, L s → ¬ L t → fin P p s < fin P p t → (s, t) ∉ w →
      Met (fin P p) u s t → Met (fin P p) w s t) :
    Ok D k L P (p ++ (w ++ v)) := by
  have r := h.sh.run
  rw [run_append, run_append] at r
  have r' : Run D P (p ++ (w ++ v)) := by
    rw [run_append, run_append, hf]; exact ⟨r.1, hw, r.2.2⟩
  have sub : ∀ x, x ∈ p ++ (u ++ v) → x ∈ p ++ (w ++ v) := by
    intro x hx
    simp only [List.mem_append] at *
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (hmem x hx))
    · exact Or.inr (Or.inr hx)
  have main : ∀ s ∈ D, ∀ t ∈ D, P s < P t → Met P (p ++ (w ++ v)) s t := by
    intro s hs t ht hlt
    by_cases hx : (s, t) ∈ p ++ (w ++ v)
    · exact met_of_mem r' hx
    have hx' : (s, t) ∉ p ++ (u ++ v) := fun e => hx (sub _ e)
    have ty := h.typ s hs t ht hlt hx'
    have n := not_met_of_lt h.sh.inj h.sh.run hs ht hlt hx'
    have e := (h.sh.com s hs t ht (by intro e; subst e; omega)).resolve_right n
    simp only [List.mem_append, not_or] at hx
    rw [met_append, met_append] at e ⊢
    rcases e with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (hneed s hs t ht ty.1 ty.2 (lt_fin h.sh.inj r.1 hs ht hlt hx.1) hx.2.1 e))
    · rw [hf]; exact Or.inr (Or.inr e)
  refine ⟨⟨h.sh.inj, r', ?_, ?_⟩, fun s hs t ht hlt hx => h.typ s hs t ht hlt (fun e => hx (sub _ e))⟩
  · intro s hs t ht hne
    have := h.sh.inj s hs t ht
    rcases Int.lt_trichotomy (P s) (P t) with e | e | e
    · exact Or.inl (main s hs t ht e)
    · exact absurd (this e) hne
    · exact Or.inr (main t ht s hs e)
  · have := h.sh.len
    simp only [List.length_append] at *
    omega


/-! ### Exchanges can be reordered -/

/-- No exchange is undone. -/
def NB (ms : List Mv) : Prop := ∀ a b, (a, b) ∈ ms → (b, a) ∉ ms

theorem lt_after {a b : Nat} (hi : Inj D P) (hr : Run D P ms) (h : (a, b) ∈ ms) (hn : (b, a) ∉ ms) :
    fin P ms b < fin P ms a := by
  induction ms generalizing P with
  | nil => cases h
  | cons m ms ih =>
    have hi' := inj_mv hi hr.1.1 hr.1.2.1
    have hn' : (b, a) ∉ ms := fun e => hn (List.mem_cons_of_mem _ e)
    rcases List.mem_cons.1 h with h | h
    · subst h
      show fin (mv P (a, b)) ms b < fin (mv P (a, b)) ms a
      refine lt_fin hi' hr.2 hr.1.2.1 hr.1.1 ?_ hn'
      have e := hr.1.2.2
      have hne : b ≠ a := by intro x; subst x; simp only at e; omega
      simp only at e
      simp only [mv, hne, ite_true, ite_false]; omega
    · exact ih hi' hr.2 h hn'

theorem mem_of_inv (hi : Inj D P) (hr : Run D P ms) (hs : s ∈ D) (ht : t ∈ D) (h1 : P s < P t)
    (h2 : fin P ms t < fin P ms s) : (s, t) ∈ ms :=
  Classical.byContradiction fun h => by have := lt_fin hi hr hs ht h1 h; omega

theorem lt_before {a b : Nat} (hi : Inj D P) (hr : Run D P ms) (h : (a, b) ∈ ms) (hn : (b, a) ∉ ms) : P a < P b := by
  have hD := mem_of_run hr h
  have := hi a hD.1 b hD.2
  rcases Int.lt_trichotomy (P a) (P b) with e | e | e
  · exact e
  · rw [this e] at h hn; exact absurd h hn
  · exact absurd (met_of_mem hr h) (not_met_of_lt hi hr hD.2 hD.1 e hn)

theorem swap_comm {a b c d : Nat} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    mv (mv P (a, b)) (c, d) = mv (mv P (c, d)) (a, b) := by
  funext s; simp only [mv]; grind

/-- `a b d`: both ways to reverse three neighbours give the same row. -/
theorem braid {a b d : Nat} (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d) :
    mv (mv (mv P (a, b)) (a, d)) (b, d) = mv (mv (mv P (b, d)) (a, d)) (a, b) := by
  funext s; simp only [mv]; grind

/-- If the neighbours `a b` stand the other way round at the end, the schedule can begin with their exchange. -/
theorem exch (N : Nat) : ∀ {P : Nat → Int} {ms : List Mv} {a b : Nat}, ms.length ≤ N → Inj D P → Run D P ms → NB ms →
    a ∈ D → b ∈ D → P b = P a + 1 → fin P ms b < fin P ms a →
    ∃ w, w.length + 1 = ms.length ∧ Run D P ((a, b) :: w) ∧ fin P ((a, b) :: w) = fin P ms ∧
      ∀ x, x ∈ (a, b) :: w ↔ x ∈ ms := by
  induction N with
  | zero =>
    intro P ms a b hN _ _ _ _ _ e1 e2
    have : ms = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp only [fin] at e2; omega
  | succ N IH =>
    intro P ms a b hN hi hr hnb ha hb e1 e2
    rcases ms with _ | ⟨⟨c, d⟩, r⟩
    · simp only [fin] at e2; omega
    have hc : c ∈ D := hr.1.1
    have hd : d ∈ D := hr.1.2.1
    have hcd : P d = P c + 1 := hr.1.2.2
    have hrr : Run D (mv P (c, d)) r := hr.2
    have hi1 : Inj D (mv P (c, d)) := inj_mv hi hc hd
    have hlen : r.length ≤ N := by simp only [List.length_cons] at hN; omega
    have hnb' : NB r := fun x y h h' => hnb x y (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ h')
    have ab : a ≠ b := by intro e; subst e; omega
    have cd : c ≠ d := by intro e; subst e; omega
    have hcdinv : fin P ((c, d) :: r) d < fin P ((c, d) :: r) c :=
      lt_after hi hr (List.mem_cons_self ..) (hnb c d (List.mem_cons_self ..))
    by_cases h1 : a = c
    · subst h1
      have : b = d := hi b hb d hd (by omega)
      subst this
      exact ⟨r, rfl, hr, rfl, fun x => Iff.rfl⟩
    have h1' : b ≠ d := fun e => h1 (hi a ha c hc (by subst e; omega))
    by_cases h2 : b = c
    · -- a b d
      subst h2
      have ad : a ≠ d := by intro e; subst e; omega
      obtain ⟨r1, l1, q1, f1, m1⟩ := IH (a := a) (b := d) hlen hi1 hrr hnb' ha hd
        (by simp only [mv]; grind)
        (by simp only [fin] at hcdinv e2; omega)
      have hnb1 : NB r1 := fun x y h h' => hnb' x y ((m1 _).1 (List.mem_cons_of_mem _ h)) ((m1 _).1 (List.mem_cons_of_mem _ h'))
      obtain ⟨r2, l2, q2, f2, m2⟩ := IH (P := mv (mv P (b, d)) (a, d)) (ms := r1) (a := a) (b := b) (by omega)
        (inj_mv hi1 ha hd) q1.2 hnb1 ha hb
        (by simp only [mv]; grind)
        (by have := congrFun f1 a; have := congrFun f1 b; simp only [fin] at *; omega)
      refine ⟨(a, d) :: (b, d) :: r2, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · refine ⟨⟨ha, hb, e1⟩, ⟨ha, hd, ?_⟩, ⟨hb, hd, ?_⟩, ?_⟩
        · simp only [mv]; grind
        · simp only [mv]; grind
        · rw [braid ab ad cd]; exact q2.2
      · show fin (mv (mv (mv P (a, b)) (a, d)) (b, d)) r2 = _
        rw [braid ab ad cd]
        have f1' : fin (mv (mv P (b, d)) (a, d)) r1 = fin (mv P (b, d)) r := f1
        have f2' : fin (mv (mv (mv P (b, d)) (a, d)) (a, b)) r2 = fin (mv (mv P (b, d)) (a, d)) r1 := f2
        rw [f2', f1']; rfl
      · intro x
        have i1 := m1 x; have i2 := m2 x
        simp only [List.mem_cons] at *
        rw [← i1, ← i2]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
    by_cases h3 : a = d
    · -- c a b
      subst h3
      have cb : c ≠ b := fun e => h2 e.symm
      obtain ⟨r1, l1, q1, f1, m1⟩ := IH (a := c) (b := b) hlen hi1 hrr hnb' hc hb
        (by simp only [mv]; grind)
        (by simp only [fin] at hcdinv e2; omega)
      have hnb1 : NB r1 := fun x y h h' => hnb' x y ((m1 _).1 (List.mem_cons_of_mem _ h)) ((m1 _).1 (List.mem_cons_of_mem _ h'))
      obtain ⟨r2, l2, q2, f2, m2⟩ := IH (P := mv (mv P (c, a)) (c, b)) (ms := r1) (a := a) (b := b) (by omega)
        (inj_mv hi1 hc hb) q1.2 hnb1 ha hb
        (by simp only [mv]; grind)
        (by have := congrFun f1 a; have := congrFun f1 b; simp only [fin] at *; omega)
      have br : mv (mv (mv P (a, b)) (c, b)) (c, a) = mv (mv (mv P (c, a)) (c, b)) (a, b) := (braid cd cb ab).symm
      refine ⟨(c, b) :: (c, a) :: r2, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · refine ⟨⟨ha, hb, e1⟩, ⟨hc, hb, ?_⟩, ⟨hc, ha, ?_⟩, ?_⟩
        · simp only [mv]; grind
        · simp only [mv]; grind
        · rw [br]; exact q2.2
      · show fin (mv (mv (mv P (a, b)) (c, b)) (c, a)) r2 = _
        rw [br]
        have f1' : fin (mv (mv P (c, a)) (c, b)) r1 = fin (mv P (c, a)) r := f1
        have f2' : fin (mv (mv (mv P (c, a)) (c, b)) (a, b)) r2 = fin (mv (mv P (c, a)) (c, b)) r1 := f2
        rw [f2', f1']; rfl
      · intro x
        have i1 := m1 x; have i2 := m2 x
        simp only [List.mem_cons] at *
        rw [← i1, ← i2]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
    -- disjoint
    obtain ⟨r1, l1, q1, f1, m1⟩ := IH (a := a) (b := b) hlen hi1 hrr hnb' ha hb
      (by simp only [mv, h1, h2, h3, h1', ite_false]; exact e1) e2
    have sc := swap_comm (P := P) h1 h3 h2 h1'
    refine ⟨(c, d) :: r1, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · refine ⟨⟨ha, hb, e1⟩, ⟨hc, hd, ?_⟩, ?_⟩
      · simp only [mv, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h1', ite_false]; exact hcd
      · rw [sc]; exact q1.2
    · show fin (mv (mv P (a, b)) (c, d)) r1 = _
      rw [sc]; exact f1
    · intro x
      have i1 := m1 x
      simp only [List.mem_cons] at *
      rw [← i1]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

/-- There are no gaps between two dancers who change places. -/
theorem fill (hi : Inj D P) (hr : Run D P ms) (hs : s ∈ D) (ht : t ∈ D) (h1 : P s < P t)
    (h2 : fin P ms t < fin P ms s) (i : Int) (l1 : P s ≤ i) (l2 : i < P t) : ∃ r ∈ D, P r = i := by
  induction ms generalizing P with
  | nil => simp only [fin] at h2; omega
  | cons m ms ih =>
    obtain ⟨c, d⟩ := m
    have hc : c ∈ D := hr.1.1
    have hd : d ∈ D := hr.1.2.1
    have hcd : P d = P c + 1 := hr.1.2.2
    have cd : c ≠ d := by intro e; subst e; omega
    by_cases hst : s = c ∧ t = d
    · obtain ⟨rfl, rfl⟩ := hst
      exact ⟨s, hs, by omega⟩
    have hlt := lt_mv hi hr.1 hs ht h1 (by intro e; cases e; exact hst ⟨rfl, rfl⟩)
    have key := ih (inj_mv hi hc hd) hr.2 hlt h2
    by_cases g : mv P (c, d) s ≤ i ∧ i < mv P (c, d) t
    · obtain ⟨r, hr', e⟩ := key g.1 g.2
      simp only [mv] at e
      by_cases x1 : r = c
      · subst x1; simp only [ite_true] at e; exact ⟨d, hd, e⟩
      · by_cases x2 : r = d
        · subst x2; simp only [x1, ite_true, ite_false] at e; exact ⟨c, hc, e⟩
        · simp only [x1, x2, ite_false] at e; exact ⟨r, hr', e⟩
    · by_cases x1 : P s = i
      · exact ⟨s, hs, x1⟩
      by_cases x2 : P c = i
      · exact ⟨c, hc, x2⟩
      exfalso
      apply g
      have j1 := hi s hs c hc; have j2 := hi s hs d hd; have j3 := hi t ht c hc; have j4 := hi t ht d hd
      simp only [mv]
      grind


/-! ### The first exchange that is not good -/

theorem undo {b c : Nat} (h : b ≠ c) : mv (mv P (b, c)) (c, b) = P := by
  funext s; simp only [mv]; grind

section
variable {k : Nat} {L : Nat → Prop}

theorem Short.eq_len (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3) (h1 : Short D k P u)
    (h2 : Short D k P v) : u.length = v.length := by
  have := (h1.tight hB hn hl).1; have := (h2.tight hB hn hl).1; omega

/-- It does not exchange an `L` with an `R` on its right. -/
theorem noLR (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3) {x y : Nat} (hx : L x) (hy : ¬ L y) (N : Nat) :
    ∀ (u v : List Mv), u.length = N → Ok D k L P (u ++ (x, y) :: v) → (∀ g ∈ u, Good L g) → False := by
  induction N with
  | zero =>
    intro u v e h _
    have : u = [] := List.length_eq_zero_iff.1 e
    subst this
    exact (first_good hB hn hl h).1 hx
  | succ N IH =>
    intro u v e h hg
    rcases List.eq_nil_or_concat u with rfl | ⟨p, ⟨b, c⟩, rfl⟩
    · simp at e
    rw [List.concat_eq_append] at *
    have hgb : Good L (b, c) := hg _ (by simp)
    have hgp : ∀ g ∈ p, Good L g := fun g hg' => hg g (by simp [hg'])
    have hN : p.length = N := by simp only [List.length_append, List.length_cons, List.length_nil] at e; omega
    have e0 : p ++ [(b, c)] ++ (x, y) :: v = p ++ ([(b, c), (x, y)] ++ v) := by simp
    rw [e0] at h
    have r := h.sh.run
    rw [run_append] at r
    have hi := h.sh.inj
    have hiQ : Inj D (fin P p) := inj_fin hi r.1
    obtain ⟨⟨hb', hc', hbc⟩, ⟨hxD', hyD', hxy⟩, rv⟩ := r.2
    have hb : b ∈ D := hb'
    have hc : c ∈ D := hc'
    have hxD : x ∈ D := hxD'
    have hyD : y ∈ D := hyD'
    have hi1 : Inj D (mv (fin P p) (b, c)) := inj_mv hiQ hb hc
    have bc : b ≠ c := by intro e; subst e; simp only at hbc; omega
    have xb : x ≠ b := fun e => hgb.1 (e ▸ hx)
    have yc : y ≠ c := fun e => hy (e ▸ hgb.2)
    simp only at hbc hxy
    by_cases xc : x = c
    · -- undone at once
      subst xc
      have yb : y = b := hi1 y hyD b hb (by rw [hxy]; simp only [mv, bc.symm, ite_true, ite_false]; omega)
      subst yb
      have hs : Short D k P (p ++ v) := by
        have rv' : Run D (fin P p) v := by have := rv; simp only [undo bc] at this; exact this
        have r' : Run D P (p ++ v) := by rw [run_append]; exact ⟨r.1, rv'⟩
        have main : ∀ s ∈ D, ∀ t ∈ D, P s < P t → Met P (p ++ v) s t ∨ Met P (p ++ v) t s := by
          intro s hs t ht hlt
          by_cases hm : (s, t) ∈ p ++ v
          · exact Or.inl (met_of_mem r' hm)
          have adj : Met P (p ++ v) y x := by rw [met_append]; exact Or.inr (met_start hbc)
          by_cases q1 : (s, t) = (y, x)
          · cases q1; exact Or.inl adj
          by_cases q2 : (s, t) = (x, y)
          · cases q2; exact Or.inr adj
          simp only [List.mem_append, not_or] at hm
          have hx' : (s, t) ∉ p ++ ([(y, x), (x, y)] ++ v) := by
            simp only [List.mem_append, List.mem_cons, not_or]
            exact ⟨hm.1, ⟨q1, q2, by simp⟩, hm.2⟩
          have ty := h.typ s hs t ht hlt hx'
          have n := not_met_of_lt hi h.sh.run hs ht hlt hx'
          have e := (h.sh.com s hs t ht (by intro e; subst e; omega)).resolve_right n
          rw [met_append] at e ⊢
          rcases e with e | e
          · exact Or.inl (Or.inl e)
          rcases e with e | e | e
          · exact Or.inl (Or.inr (met_start e))
          · exact Or.inl (Or.inr (met_start (good_step hiQ ⟨hb, hc, hbc⟩ hgb hs ht ty.1 ty.2 (lt_fin hi r.1 hs ht hlt hm.1) e)))
          · simp only [undo bc] at e; exact Or.inl (Or.inr e)
        refine ⟨hi, r', ?_, ?_⟩
        · intro s hs t ht hne
          have := hi s hs t ht
          rcases Int.lt_trichotomy (P s) (P t) with e | e | e
          · exact main s hs t ht e
          · exact absurd (this e) hne
          · exact (main t ht s hs e).symm
        · have := h.sh.len
          simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
      have := Short.eq_len hB hn hl h.sh hs
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    · have yb : y ≠ b := by
        intro e; subst e
        apply xc
        refine hi1 x hxD c hc ?_
        simp only [mv, xb, xc, bc.symm, ite_true, ite_false] at hxy ⊢; omega
      -- the two exchanges can be performed in the other order
      have sc := swap_comm (P := fin P p) (a := x) (b := y) (c := b) (d := c) xb xc yb yc
      have h' : Ok D k L P (p ++ ([(x, y), (b, c)] ++ v)) := by
        refine h.replace ⟨⟨hxD, hyD, ?_⟩, ⟨hb, hc, ?_⟩, trivial⟩ ?_ rfl ?_ ?_
        · simp only [mv, xb, xc, yb, yc, ite_false] at hxy; exact hxy
        · simp only [mv, Ne.symm xb, Ne.symm xc, Ne.symm yb, Ne.symm yc, ite_false]; exact hbc
        · simp only [fin]; exact sc
        · intro z hz; simp only [List.mem_cons] at *; rcases hz with hz | hz | hz <;> simp [hz]
        · intro s hs t ht h1 h2 hlt _ e
          rcases e with e | e | e
          · exact Or.inl e
          · exact Or.inl (good_step hiQ ⟨hb, hc, hbc⟩ hgb hs ht h1 h2 hlt e)
          · right; right
            show mv (mv (fin P p) (x, y)) (b, c) t = mv (mv (fin P p) (x, y)) (b, c) s + 1
            rw [sc]; exact e
      exact IH p ((b, c) :: v) hN h' hgp

/-- It does not exchange two of type `L`. -/
theorem noLL (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3) {x z : Nat} (hx : L x) (hz : L z)
    {u v : List Mv} (h : Ok D k L P (u ++ ([(x, z)] ++ v))) (hg : ∀ g ∈ u, Good L g) : False := by
  have hi := h.sh.inj
  have r := h.sh.run
  rw [run_append, run_append] at r
  obtain ⟨ru, ⟨⟨hxD', hzD', hxz⟩, _⟩, rv⟩ := r
  have hxD : x ∈ D := hxD'
  have hzD : z ∈ D := hzD'
  clear hxD' hzD'
  simp only at hxz
  have xz : x ≠ z := by intro e; subst e; omega
  -- `w0` leads from the start to the row after the exchange of `x` and `z`
  have h0 : Ok D k L P ([] ++ ((u ++ [(x, z)]) ++ v)) := by simpa using h
  have rw0 : Run D P (u ++ [(x, z)]) := by rw [run_append]; exact ⟨ru, ⟨hxD, hzD, hxz⟩, trivial⟩
  have hnb : NB (u ++ [(x, z)]) := by
    intro a b h1 h2
    simp only [List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hg _ h2).1 (hg _ h1).2
    · cases h2; exact (hg _ h1).1 hz
    · cases h1; exact (hg _ h2).1 hz
    · cases h1; cases h2; exact xz rfl
  -- pairs that change places before that
  have mem0 : ∀ a b, (a, b) ∈ u ++ [(x, z)] → ¬ L a ∨ (a = x ∧ b = z) := by
    intro a b h1
    simp only [List.mem_append, List.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact Or.inl (hg _ h1).1
    · cases h1; exact Or.inr ⟨rfl, rfl⟩
  have hmem : (x, z) ∈ u ++ [(x, z)] := by simp
  have lxz : P x < P z := lt_before hi rw0 hmem (hnb _ _ hmem)
  have ezx : fin P (u ++ [(x, z)]) z < fin P (u ++ [(x, z)]) x := lt_after hi rw0 hmem (hnb _ _ hmem)
  have hiE : Inj D (fin P (u ++ [(x, z)])) := inj_fin hi rw0
  -- another way to the same row
  have other : ∀ w, Run D P w → fin P w = fin P (u ++ [(x, z)]) → w.length = (u ++ [(x, z)]).length →
      (∀ m, m ∈ w ↔ m ∈ u ++ [(x, z)]) → Ok D k L P (w ++ v) := by
    intro w r1 r2 r3 r4
    refine h0.replace (p := []) r1 r2 r3 (fun m hm => (r4 m).2 hm) ?_
    intro s hs t ht h1 h2 hlt _ e
    show Met P w s t
    have e : Met P (u ++ [(x, z)]) s t := e
    rw [met_append] at e
    rcases e with e | e | e
    · exact met_start (met_good hi ru hg hs ht h1 h2 hlt e)
    · exact met_start (met_good hi ru hg hs ht h1 h2 hlt (met_end e))
    · refine met_end ?_
      rw [r2, fin_append]; exact e
  -- the left neighbour of `z`
  obtain ⟨a, haD, ha⟩ := fill hi rw0 hxD hzD lxz ezx (P z - 1) (by omega) (by omega)
  by_cases ax : a = x
  · subst ax
    obtain ⟨w, w1, w2, w3, w4⟩ := exch _ (Nat.le_refl _) hi rw0 hnb haD hzD (by omega) ezx
    have := other ((a, z) :: w) w2 w3 (by simpa using w1) w4
    exact (first_good hB hn hl this).1 hx
  have lxa : P x < P a := by
    have : P x ≠ P a := fun e => ax (hi x hxD a haD e).symm
    omega
  have az : a ≠ z := by intro e; subst e; omega
  have eza : fin P (u ++ [(x, z)]) z < fin P (u ++ [(x, z)]) a := by
    have : fin P (u ++ [(x, z)]) z ≠ fin P (u ++ [(x, z)]) a := fun e => az (hiE z hzD a haD e).symm
    refine Classical.byContradiction fun hlt => ?_
    rcases mem0 x a (mem_of_inv hi rw0 hxD haD lxa (by omega)) with q | q
    · exact q hx
    · exact az q.2
  obtain ⟨w, w1, w2, w3, w4⟩ := exch _ (Nat.le_refl _) hi rw0 hnb haD hzD (by omega) eza
  have ok1 := other ((a, z) :: w) w2 w3 (by simpa using w1) w4
  obtain ⟨La, _, l, hlD, hla, Ll, _⟩ := first_good hB hn hl ok1
  have lz : l ≠ z := by intro e; subst e; omega
  have la : l ≠ a := by intro e; subst e; omega
  by_cases lx : l = x
  · -- `x a z` becomes `z x a`
    subst lx
    have hi1 : Inj D (mv P (a, z)) := inj_mv hi haD hzD
    have hnbw : NB w := fun s t h1 h2 =>
      hnb s t ((w4 _).1 (List.mem_cons_of_mem _ h1)) ((w4 _).1 (List.mem_cons_of_mem _ h2))
    have fw : fin (mv P (a, z)) w = fin P (u ++ [(l, z)]) := w3
    obtain ⟨w', w1', w2', w3', w4'⟩ := exch _ (Nat.le_refl _) hi1 w2.2 hnbw hxD hzD
      (by simp only [mv]; grind) (by rw [fw]; exact ezx)
    have ok2 := other ((a, z) :: (l, z) :: w') ⟨w2.1, w2'⟩ (by
        show fin (mv P (a, z)) ((l, z) :: w') = _
        rw [w3', fw]) (by simp only [List.length_cons] at *; omega) (fun m => by
        rw [← w4 m, List.mem_cons, w4' m, List.mem_cons])
    obtain ⟨_, _, l', hlD', hla', _, nm⟩ := first_good hB hn hl ok2
    have : l' = l := hi l' hlD' l hlD (by omega)
    subst this
    apply nm
    right
    refine met_start ?_
    simp only [mv]; grind
  · -- `x … l a z`: the order of `x`, `l` and of `l`, `z` does not change
    have lxl : P x < P l := by
      have : P x ≠ P l := fun e => lx (hi x hxD l hlD e).symm
      omega
    have o1 := lt_fin hi rw0 hxD hlD lxl (fun e => by
      rcases mem0 _ _ e with q | q
      · exact q hx
      · exact lz q.2)
    have o2 := lt_fin hi rw0 hlD hzD (by omega) (fun e => by
      rcases mem0 _ _ e with q | q
      · exact q Ll
      · exact lx q.1)
    omega

theorem ok_rev (h : Ok D k L P ms) : Ok D k (fun s => ¬ L s) (rev P) (flip ms) :=
  ⟨short_rev h.sh, fun s hs t ht hlt hx => by
    have := h.typ t ht s hs (by simp only [rev] at hlt; omega) (fun e => hx (mem_flip.2 e))
    exact ⟨this.2, fun e => e this.1⟩⟩

theorem noBad (hB : Bound (k + 2)) (hn : D.Nodup) (hl : D.length = k + 3) {m : Mv} (hm : ¬ Good L m)
    {u v : List Mv} (h : Ok D k L P (u ++ m :: v)) (hg : ∀ g ∈ u, Good L g) : False := by
  obtain ⟨x, z⟩ := m
  by_cases hx : L x
  · by_cases hz : L z
    · exact noLL hB hn hl hx hz (u := u) (v := v) (by simpa using h) hg
    · exact noLR hB hn hl hx hz _ u v rfl h hg
  · have hz : ¬ L z := fun hz => hm ⟨hx, hz⟩
    have h' := ok_rev h
    refine noLL hB hn hl (P := rev P) (L := fun s => ¬ L s) (x := z) (z := x) hz hx (u := flip u) (v := flip v) ?_ ?_
    · have : flip (u ++ (x, z) :: v) = flip u ++ ([(z, x)] ++ flip v) := by simp [flip]
      rw [← this]; exact h'
    · intro g hg'
      obtain ⟨a, b⟩ := g
      have := hg _ (mem_flip.1 hg')
      exact ⟨fun e => e this.2, this.1⟩

theorem first_bad (L : Nat → Prop) (ms : List Mv) :
    (∀ g ∈ ms, Good L g) ∨ ∃ u m v, ms = u ++ m :: v ∧ (∀ g ∈ u, Good L g) ∧ ¬ Good L m := by
  induction ms with
  | nil => exact Or.inl (by simp)
  | cons m ms ih =>
    by_cases hm : Good L m
    · rcases ih with ih | ⟨u, m', v, e, h1, h2⟩
      · left; intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hm
        · exact ih g hg
      · refine Or.inr ⟨m :: u, m', v, by rw [e]; rfl, ?_, h2⟩
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hm
        · exact h1 g hg
    · exact Or.inr ⟨[], m, ms, rfl, by simp, hm⟩

theorem same_type (hn : D.Nodup) (hl : D.length = k + 3) (L : Nat → Prop) : ∃ s ∈ D, ∃ t ∈ D, s ≠ t ∧ (L s ↔ L t) := by
  match D, hn, hl with
  | a :: b :: c :: D', hn, _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    by_cases h1 : L a ↔ L b
    · exact ⟨a, by simp, b, by simp, hn.1.1, h1⟩
    by_cases h2 : L a ↔ L c
    · exact ⟨a, by simp, c, by simp, hn.1.2.1, h2⟩
    · exact ⟨b, by simp, c, by simp, hn.2.1.1, by
        by_cases a1 : L a <;> by_cases b1 : L b <;> by_cases c1 : L c <;> simp_all⟩

theorem bound_step (hB : Bound (k + 2)) : Bound (k + 3) := by
  intro D P ms hn hl hi hr hc
  refine Classical.byContradiction fun hlt => ?_
  have hs : Short D k P ms := ⟨hi, hr, hc, by
    have e1 : k + 3 - 1 = k + 2 := rfl
    have e2 : k + 3 - 2 = k + 1 := rfl
    rw [e1, e2] at hlt; omega⟩
  obtain ⟨L, hL⟩ := typed_exists hi hr hc
  have hok : Ok D k L P ms := ⟨hs, hL⟩
  rcases first_bad L ms with hg | ⟨u, m, v, e, h1, h2⟩
  · obtain ⟨s, hsD, t, htD, hst, hiff⟩ := same_type hn hl L
    have key : ∀ s ∈ D, ∀ t ∈ D, P s < P t → (L s ↔ L t) → False := by
      intro s hs t ht hlt hiff
      by_cases hm : (s, t) ∈ ms
      · have := hg _ hm; exact this.1 (hiff.2 this.2)
      · have := hL s hs t ht hlt hm; exact this.2 (hiff.1 this.1)
    rcases Int.lt_trichotomy (P s) (P t) with e | e | e
    · exact key s hsD t htD e hiff
    · exact hst (hi s hsD t htD e)
    · exact key t htD s hsD e hiff.symm
  · subst e
    exact noBad hB hn hl h2 hok h1

end

theorem bound (n : Nat) : Bound n := by
  induction n with
  | zero => intro D P ms _ _ _ _ _; simp
  | succ n ih =>
    rcases n with _ | _ | k
    · intro D P ms _ _ _ _ _; simp
    · intro D P ms _ _ _ _ _; simp
    · exact bound_step ih

/-! ### Rows as lists -/

/-- The dancers at places `i` and `i + 1` (counted from 0) change places. -/
def swapAt : Nat → List Nat → List Nat
  | 0, a :: b :: l => b :: a :: l
  | i + 1, a :: l => a :: swapAt i l
  | _, l => l

/-- The row after the exchanges in `w`, performed from left to right. -/
def after (l : List Nat) : List Nat → List Nat
  | [] => l
  | i :: w => after (swapAt i l) w

/-- `a` and `b` are neighbours in the row `l`. -/
def Beside (l : List Nat) (a b : Nat) : Prop := ∃ p q, l = p ++ a :: b :: q ∨ l = p ++ b :: a :: q

/-- `a` and `b` are neighbours at some time during the exchanges `w` (start and end included). -/
def Meet (l w : List Nat) (a b : Nat) : Prop := ∃ k, Beside (after l (w.take k)) a b

/-- Every two of the dancers `0, …, n - 1`, who start in this order, meet. -/
def AllMeet (n : Nat) (w : List Nat) : Prop := ∀ a b, a < n → b < n → a ≠ b → Meet (List.range n) w a b

def pos (l : List Nat) : Nat → Int := fun s => (l.idxOf s : Int)

theorem swapAt_cases (i : Nat) (l : List Nat) :
    swapAt i l = l ∨ ∃ p a b q, l = p ++ a :: b :: q ∧ swapAt i l = p ++ b :: a :: q := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => exact Or.inl rfl
    | [_] => exact Or.inl rfl
    | a :: b :: q => exact Or.inr ⟨[], a, b, q, rfl, rfl⟩
  | succ i ih =>
    match l with
    | [] => exact Or.inl rfl
    | c :: l =>
      rcases ih l with h | ⟨p, a, b, q, h1, h2⟩
      · left; show c :: swapAt i l = _; rw [h]
      · right; exact ⟨c :: p, a, b, q, by rw [h1]; rfl, by show c :: swapAt i l = _; rw [h2]; rfl⟩

theorem pos_swap {p q : List Nat} {a b : Nat} (hn : (p ++ a :: b :: q).Nodup) :
    pos (p ++ b :: a :: q) = mv (pos (p ++ a :: b :: q)) (a, b) ∧
    pos (p ++ a :: b :: q) b = pos (p ++ a :: b :: q) a + 1 := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨_, ⟨⟨ab, aq⟩, bq, _⟩, hd⟩ := hn
  have ap : a ∉ p := fun h => hd a h a (Or.inl rfl) rfl
  have bp : b ∉ p := fun h => hd b h b (Or.inr (Or.inl rfl)) rfl
  constructor
  · funext s
    simp only [pos, mv, List.idxOf_append, List.idxOf_cons, ap, bp, ite_false]
    by_cases h1 : s = a
    · subst h1; simp [ap, ab, Ne.symm ab]
    by_cases h2 : s = b
    · subst h2; simp [bp, Ne.symm ab]
    by_cases h3 : s ∈ p <;> simp [h1, h2, h3, Ne.symm h1, Ne.symm h2]
  · simp only [pos, List.idxOf_append, List.idxOf_cons, ap, bp, ite_false]
    simp [ab]; omega

theorem pos_beside {l : List Nat} {a b : Nat} (hn : l.Nodup) (h : Beside l a b) :
    pos l b = pos l a + 1 ∨ pos l a = pos l b + 1 := by
  obtain ⟨p, q, h | h⟩ := h
  · subst h; exact Or.inl (pos_swap hn).2
  · subst h; exact Or.inr (pos_swap hn).2

theorem nodup_swap {p q : List Nat} {a b : Nat} (hn : (p ++ a :: b :: q).Nodup) : (p ++ b :: a :: q).Nodup :=
  (List.Perm.append_left p (List.Perm.swap b a q)).nodup_iff.1 hn

theorem to_run {D : List Nat} (w : List Nat) : ∀ l : List Nat, l.Nodup → (∀ s ∈ l, s ∈ D) →
    ∃ ms : List Mv, ms.length ≤ w.length ∧ Run D (pos l) ms ∧
      ∀ a b, Meet l w a b → Met (pos l) ms a b ∨ Met (pos l) ms b a := by
  induction w with
  | nil =>
    intro l hn _
    refine ⟨[], Nat.le_refl _, trivial, ?_⟩
    rintro a b ⟨k, h⟩
    rw [List.take_nil] at h
    exact pos_beside hn h
  | cons i w ih =>
    intro l hn hD
    rcases swapAt_cases i l with e | ⟨p, a, b, q, rfl, e⟩
    · obtain ⟨ms, h1, h2, h3⟩ := ih l hn hD
      refine ⟨ms, by simp only [List.length_cons]; omega, h2, ?_⟩
      rintro a b ⟨k, h⟩
      rcases k with _ | k
      · exact (pos_beside hn h).elim (fun e => Or.inl (met_start e)) (fun e => Or.inr (met_start e))
      · refine h3 a b ⟨k, ?_⟩
        rw [List.take_succ_cons] at h
        have h : Beside (after (swapAt i l) (w.take k)) a b := h
        rw [e] at h; exact h
    · have hn' := nodup_swap hn
      obtain ⟨ms, h1, h2, h3⟩ := ih (p ++ b :: a :: q) hn' (fun s hs => hD s (by
        simp only [List.mem_append, List.mem_cons] at *
        rcases hs with h | h | h | h <;> simp [h]))
      have pe := pos_swap hn
      rw [pe.1] at h2 h3
      refine ⟨(a, b) :: ms, by simp only [List.length_cons]; omega,
        ⟨⟨hD a (by simp), hD b (by simp), pe.2⟩, h2⟩, ?_⟩
      rintro s t ⟨k, h⟩
      rcases k with _ | k
      · exact (pos_beside hn h).elim (fun e => Or.inl (met_start e)) (fun e => Or.inr (met_start e))
      · have h : Beside (after (swapAt i (p ++ a :: b :: q)) (w.take k)) s t := by
          rw [List.take_succ_cons] at h; exact h
        rw [e] at h
        rcases h3 s t ⟨k, h⟩ with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

theorem inj_pos (l : List Nat) : Inj l (pos l) := by
  intro s hs t ht e
  have e' : l.idxOf s = l.idxOf t := by simp only [pos] at e; omega
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hs)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 ht)
  rw [← h1, ← h2]; congr 1

theorem lower_twice (n : Nat) (w : List Nat) (h : AllMeet n w) : (n - 1) * (n - 2) ≤ 2 * w.length := by
  obtain ⟨ms, h1, h2, h3⟩ := to_run (D := List.range n) w (List.range n) List.nodup_range (fun _ h => h)
  have := bound n (List.range n) (pos (List.range n)) ms List.nodup_range List.length_range (inj_pos _) h2
    (fun s hs t ht hne => h3 s t (h s t (List.mem_range.1 hs) (List.mem_range.1 ht) hne))
  omega

/-- If every two of `n` dancers meet, there were at least `(n-1)(n-2)/2` exchanges of neighbours. -/
theorem lower (n : Nat) (w : List Nat) (h : AllMeet n w) : (n - 1) * (n - 2) / 2 ≤ w.length := by
  have := lower_twice n w h; omega

/-! ### A schedule with this number of exchanges -/

/-- `i, i - 1, …, 1` -/
def down : Nat → List Nat
  | 0 => []
  | i + 1 => (i + 1) :: down i

/-- One dancer after the other walks to place 1. -/
def schedule : Nat → List Nat
  | 0 => []
  | m + 1 => schedule m ++ down (m + 1)

theorem down_length (i : Nat) : (down i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [down, List.length_cons, ih]

theorem schedule_length (m : Nat) : 2 * (schedule m).length = (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [schedule, List.length_append, down_length]
    have a1 : (m + 1 + 1) * (m + 1) = m * (m + 1) + 2 * (m + 1) := Nat.add_mul m 2 (m + 1)
    have a2 := Nat.mul_comm m (m + 1)
    omega

theorem after_append (l u v : List Nat) : after l (u ++ v) = after (after l u) v := by
  induction u generalizing l with
  | nil => rfl
  | cons i u ih => exact ih (swapAt i l)

theorem swapAt_append (p : List Nat) (a b : Nat) (q : List Nat) :
    swapAt p.length (p ++ a :: b :: q) = p ++ b :: a :: q := by
  induction p with
  | nil => rfl
  | cons c p ih => show c :: swapAt p.length (p ++ a :: b :: q) = _; rw [ih]; rfl

theorem meet_left {l u v : List Nat} {a b : Nat} (h : Meet l u a b) : Meet l (u ++ v) a b := by
  obtain ⟨k, h⟩ := h
  refine ⟨min k u.length, ?_⟩
  rw [List.take_append_of_le_length (Nat.min_le_right ..)]
  by_cases hk : k ≤ u.length
  · rw [Nat.min_eq_left hk]; exact h
  · rw [Nat.min_eq_right (by omega), List.take_length]
    rw [List.take_of_length_le (by omega)] at h; exact h

theorem meet_right {l u v : List Nat} {a b : Nat} (h : Meet (after l u) v a b) : Meet l (u ++ v) a b := by
  obtain ⟨k, h⟩ := h
  refine ⟨u.length + k, ?_⟩
  rw [List.take_length_add_append, after_append]; exact h

/-- `x` walks to the left past everybody in `Y` and meets them all. -/
theorem pass (j : Nat) : ∀ (Y : List Nat) (c x : Nat) (q : List Nat), Y.length = j →
    after (c :: (Y ++ x :: q)) (down j) = c :: x :: (Y ++ q) ∧ ∀ y ∈ Y, Meet (c :: (Y ++ x :: q)) (down j) y x := by
  induction j with
  | zero =>
    intro Y c x q h
    have : Y = [] := List.length_eq_zero_iff.1 h
    subst this; exact ⟨rfl, by simp⟩
  | succ j ih =>
    intro Y c x q h
    rcases List.eq_nil_or_concat Y with rfl | ⟨Y', y, rfl⟩
    · simp at h
    rw [List.concat_eq_append] at *
    have hl : Y'.length = j := by simpa using h
    have e : swapAt (j + 1) (c :: (Y' ++ [y] ++ x :: q)) = c :: (Y' ++ x :: (y :: q)) := by
      have := swapAt_append (c :: Y') y x q
      simp only [List.length_cons, hl, List.cons_append] at this
      simpa using this
    obtain ⟨i1, i2⟩ := ih Y' c x (y :: q) hl
    constructor
    · show after (swapAt (j + 1) _) (down j) = _
      rw [e, i1]; simp
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · have := i2 z hz
        rw [← e] at this
        exact meet_right (u := [j + 1]) this
      · have : z = y := by simpa using hz
        subst this
        exact ⟨0, c :: Y', q, Or.inl (by simp [after])⟩

theorem mem_down {a i : Nat} : a ∈ down i ↔ 1 ≤ a ∧ a ≤ i := by
  induction i with
  | zero => simp [down]; omega
  | succ i ih => simp only [down, List.mem_cons, ih]; omega

theorem range_split (n m : Nat) (h : m + 2 ≤ n) : ∃ r, List.range' (m + 1) (n - (m + 1)) = (m + 1) :: r ∧
    r = List.range' (m + 2) (n - (m + 2)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + 2 + d := ⟨n - (m + 2), by omega⟩
  have : m + 2 + d - (m + 1) = d + 1 := by omega
  rw [this, List.range'_succ]
  refine ⟨_, rfl, ?_⟩
  have : m + 2 + d - (m + 2) = d := by omega
  rw [this]

theorem after_schedule (n : Nat) (m : Nat) (h : m + 2 ≤ n) :
    after (List.range n) (schedule m) = 0 :: (down (m + 1) ++ List.range' (m + 2) (n - (m + 2))) := by
  induction m with
  | zero =>
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
    show List.range (d + 2) = _
    have : d + 2 - (0 + 2) = d := by omega
    rw [this, List.range_eq_range', List.range'_succ, List.range'_succ]
    rfl
  | succ m ih =>
    have i := ih (by omega)
    obtain ⟨r, e1, e2⟩ := range_split n (m + 1) h
    rw [schedule, after_append, i, e1, (pass (m + 1) (down (m + 1)) 0 (m + 2) r (down_length _)).1, e2]
    rfl

theorem meet_schedule (n : Nat) (m : Nat) (h : m + 2 ≤ n) (a b : Nat) (hab : a < b) (hb : b ≤ m + 1) :
    Meet (List.range n) (schedule m) a b := by
  induction m with
  | zero =>
    have : a = 0 := by omega
    have : b = 1 := by omega
    subst_vars
    refine ⟨0, [], List.range' 2 (n - 2), Or.inl ?_⟩
    exact after_schedule n 0 h
  | succ m ih =>
    by_cases hb' : b ≤ m + 1
    · exact meet_left (ih (by omega) hb')
    have eb : b = m + 2 := by omega
    subst eb
    by_cases ha : a = 0
    · subst ha
      refine ⟨(schedule (m + 1)).length, [], down (m + 1) ++ List.range' (m + 1 + 2) (n - (m + 1 + 2)), Or.inl ?_⟩
      rw [List.take_length, after_schedule n (m + 1) h]; rfl
    · refine meet_right ?_
      obtain ⟨r, e1, e2⟩ := range_split n (m + 1) h
      rw [after_schedule n m (by omega), e1]
      exact (pass (m + 1) (down (m + 1)) 0 (m + 2) r (down_length _)).2 a (mem_down.2 (by omega))

theorem meet_symm {l w : List Nat} {a b : Nat} (h : Meet l w a b) : Meet l w b a := by
  obtain ⟨k, p, q, h⟩ := h; exact ⟨k, p, q, h.symm⟩

/-- `(n-1)(n-2)/2` exchanges are enough. -/
theorem upper (n : Nat) : ∃ w, AllMeet n w ∧ w.length = (n - 1) * (n - 2) / 2 := by
  rcases n with _ | _ | m
  · exact ⟨[], fun a b h => absurd h (Nat.not_lt_zero a), rfl⟩
  · exact ⟨[], fun a b h1 h2 h3 => absurd (by omega : a = b) h3, rfl⟩
  · refine ⟨schedule m, ?_, ?_⟩
    · intro a b h1 h2 h3
      rcases Nat.lt_or_gt_of_ne h3 with h | h
      · exact meet_schedule (m + 2) m (Nat.le_refl _) a b h (by omega)
      · exact meet_symm (meet_schedule (m + 2) m (Nat.le_refl _) b a h (by omega))
    · have := schedule_length m
      have e1 : m + 1 + 1 - 1 = m + 1 := rfl
      have e2 : m + 1 + 1 - 2 = m := rfl
      rw [e1, e2]; omega

/-- The fewest exchanges of neighbours after which every two of `n` dancers have been neighbours: `(n-1)(n-2)/2`. -/
theorem fewest_exchanges (n : Nat) :
    (∃ w, AllMeet n w ∧ w.length = (n - 1) * (n - 2) / 2) ∧ ∀ w, AllMeet n w → (n - 1) * (n - 2) / 2 ≤ w.length :=
  ⟨upper n, lower n⟩

/-! ### Dances -/

/-- The distance by which the dancer `s` moves in the step from the row `l` to the row `l'`. -/
def moved (l l' : List Nat) (s : Nat) : Nat := (pos l' s - pos l s).natAbs

/-- The cost of a step is the sum of these distances. -/
def stepCost (l l' : List Nat) : Nat := (l.map (moved l l')).sum

/-- The cost of the dance that starts with the row `l` and continues with the rows in `D`. -/
def cost : List Nat → List (List Nat) → Nat
  | _, [] => 0
  | l, l' :: D => stepCost l l' + cost l' D

/-- Some dancers `x`, `y`, `z` stand in this order before the step and in the order `z`, `y`, `x` after it. -/
def Reverses (l l' : List Nat) : Prop := ∃ x ∈ l, ∃ y ∈ l, ∃ z ∈ l,
  pos l x < pos l y ∧ pos l y < pos l z ∧ pos l' z < pos l' y ∧ pos l' y < pos l' x

instance (l l' : List Nat) : Decidable (Reverses l l') := by unfold Reverses; infer_instance

/-- No step of the dance reverses three dancers. -/
def NoReversal : List Nat → List (List Nat) → Prop
  | _, [] => True
  | l, l' :: D => ¬ Reverses l l' ∧ NoReversal l' D

/-- A dance of `0, …, n - 1`, who start in this order, in which every two of them are neighbours in some row.
`D` is the list of the rows after the first one. -/
structure Full (n : Nat) (D : List (List Nat)) : Prop where
  rows : ∀ l ∈ D, l.Perm (List.range n)
  meet : ∀ a b, a < n → b < n → a ≠ b → ∃ l ∈ List.range n :: D, Beside l a b

theorem mem_take_pos {l : List Nat} {x m : Nat} (hx : x ∈ l) (h : l.idxOf x < m) : x ∈ l.take m := by
  have h1 := List.idxOf_lt_length_of_mem hx
  have h2 : l.idxOf x < (l.take m).length := by rw [List.length_take]; omega
  have e : (l.take m)[l.idxOf x] = x := by rw [List.getElem_take]; exact List.getElem_idxOf h1
  exact e ▸ List.getElem_mem h2

theorem mem_drop_pos {l : List Nat} {x m : Nat} (hx : x ∈ l) (h : m ≤ l.idxOf x) : x ∈ l.drop m := by
  have h1 := List.idxOf_lt_length_of_mem hx
  have h2 : l.idxOf x - m < (l.drop m).length := by rw [List.length_drop]; omega
  have e : (l.drop m)[l.idxOf x - m] = x := by
    rw [List.getElem_drop]
    have : m + (l.idxOf x - m) = l.idxOf x := by omega
    simp only [this]; exact List.getElem_idxOf h1
  exact e ▸ List.getElem_mem h2

theorem count_left {l t : List Nat} {b : Nat} (ht : t.Nodup) (h : ∀ x ∈ t, x ∈ l ∧ pos l x < pos l b) :
    (t.length : Int) ≤ pos l b := by
  have := List.Nodup.length_le_of_subset ht (l₂ := l.take (l.idxOf b)) (fun x hx =>
    mem_take_pos (h x hx).1 (by have := (h x hx).2; simp only [pos] at this; omega))
  rw [List.length_take] at this
  simp only [pos]; omega

theorem count_right {l t : List Nat} {b : Nat} (hb : b ∈ l) (ht : t.Nodup) (h : ∀ x ∈ t, x ∈ l ∧ pos l b < pos l x) :
    (t.length : Int) + pos l b + 1 ≤ l.length := by
  have := List.Nodup.length_le_of_subset ht (l₂ := l.drop (l.idxOf b + 1)) (fun x hx =>
    mem_drop_pos (h x hx).1 (by have := (h x hx).2; simp only [pos] at this; omega))
  have h1 := List.idxOf_lt_length_of_mem hb
  rw [List.length_drop] at this
  simp only [pos]; omega

theorem pos_mid {p q : List Nat} {a : Nat} (h : a ∉ p) : pos (p ++ a :: q) a = p.length := by
  simp [pos, List.idxOf_append, h]

theorem pos_front {p q : List Nat} {y : Nat} (h : y ∈ p) : pos (p ++ q) y < p.length := by
  have := List.idxOf_lt_length_of_mem h
  simp only [pos, List.idxOf_append, h, ite_true]; omega

theorem pos_back {p q : List Nat} {a b y : Nat} (hn : (p ++ a :: b :: q).Nodup) (h : y ∈ q) :
    (p.length : Int) + 1 < pos (p ++ a :: b :: q) y := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨_, ⟨⟨ab, aq⟩, bq, _⟩, hd⟩ := hn
  have yp : y ∉ p := fun e => hd y e y (Or.inr (Or.inr h)) rfl
  have ya : a ≠ y := fun e => aq (e ▸ h)
  have yb : b ≠ y := fun e => bq (e ▸ h)
  simp only [pos, List.idxOf_append, yp, ite_false, List.idxOf_cons, beq_iff_eq, ya, yb]
  simp; omega

/-- If no three dancers are reversed, then neighbours who have to change order move towards their places. -/
theorem toward {l' p q : List Nat} {a b : Nat} (hn : (p ++ a :: b :: q).Nodup) (hp : l'.Perm (p ++ a :: b :: q))
    (hr : ¬ Reverses (p ++ a :: b :: q) l') (h : pos l' b < pos l' a) :
    (p.length : Int) + 1 ≤ pos l' a ∧ pos l' b ≤ p.length := by
  have hi := inj_pos l'
  have mem : ∀ y, y ∈ p ++ a :: b :: q → y ∈ l' := fun y hy => hp.mem_iff.2 hy
  have hn' := hn
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn'
  obtain ⟨np, ⟨⟨ab, aq⟩, bq, nq⟩, hd⟩ := hn'
  have ap : a ∉ p := fun e => hd a e a (Or.inl rfl) rfl
  have bp : b ∉ p := fun e => hd b e b (Or.inr (Or.inl rfl)) rfl
  have pa : pos (p ++ a :: b :: q) a = p.length := pos_mid ap
  have pb := (pos_swap hn).2
  constructor
  · have := count_left (l := l') (t := b :: p) (b := a) (List.nodup_cons.2 ⟨bp, np⟩) (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨mem _ (by simp), h⟩
      · refine ⟨mem _ (by simp [hy]), Classical.byContradiction fun e => hr ?_⟩
        have ne : pos l' y ≠ pos l' a := fun e' => ap (hi y (mem _ (by simp [hy])) a (mem _ (by simp)) e' ▸ hy)
        have := pos_front (q := a :: b :: q) hy
        exact ⟨y, by simp [hy], a, by simp, b, by simp, by omega, by omega, h, by omega⟩)
    simp only [List.length_cons] at this; omega
  · have := count_right (l := l') (t := a :: q) (b := b) (mem _ (by simp)) (List.nodup_cons.2 ⟨aq, nq⟩) (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨mem _ (by simp), h⟩
      · refine ⟨mem _ (by simp [hy]), Classical.byContradiction fun e => hr ?_⟩
        have ne : pos l' y ≠ pos l' b := fun e' => bq (hi y (mem _ (by simp [hy])) b (mem _ (by simp)) e' ▸ hy)
        have := pos_back hn hy
        exact ⟨a, by simp, b, by simp, y, by simp [hy], by omega, by omega, by omega, h⟩)
    have e := hp.length_eq
    simp only [List.length_append, List.length_cons] at this e; omega

theorem cost_swap {l' p q : List Nat} {a b : Nat} (hn : (p ++ a :: b :: q).Nodup)
    (h : (p.length : Int) + 1 ≤ pos l' a ∧ pos l' b ≤ p.length) :
    stepCost (p ++ a :: b :: q) l' = stepCost (p ++ b :: a :: q) l' + 2 := by
  have e := (pos_swap hn).1
  have pb := (pos_swap hn).2
  have hn' := hn
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn'
  obtain ⟨np, ⟨⟨ab, aq⟩, bq, nq⟩, hd⟩ := hn'
  have ap : a ∉ p := fun e => hd a e a (Or.inl rfl) rfl
  have bp : b ∉ p := fun e => hd b e b (Or.inr (Or.inl rfl)) rfl
  have pa : pos (p ++ a :: b :: q) a = p.length := pos_mid ap
  have same : ∀ s, s ≠ a → s ≠ b → moved (p ++ a :: b :: q) l' s = moved (p ++ b :: a :: q) l' s := by
    intro s h1 h2; simp only [moved, e, mv, h1, h2, ite_false]
  have m1 : p.map (moved (p ++ a :: b :: q) l') = p.map (moved (p ++ b :: a :: q) l') :=
    List.map_congr_left fun s hs => same s (fun e => ap (e ▸ hs)) (fun e => bp (e ▸ hs))
  have m2 : q.map (moved (p ++ a :: b :: q) l') = q.map (moved (p ++ b :: a :: q) l') :=
    List.map_congr_left fun s hs => same s (fun e => aq (e ▸ hs)) (fun e => bq (e ▸ hs))
  have m3 : moved (p ++ a :: b :: q) l' a = moved (p ++ b :: a :: q) l' a + 1 := by
    simp only [moved, e, mv, ite_true]; omega
  have m4 : moved (p ++ a :: b :: q) l' b = moved (p ++ b :: a :: q) l' b + 1 := by
    simp only [moved, e, mv, Ne.symm ab, ite_true, ite_false]; omega
  have : stepCost (p ++ a :: b :: q) l' = (p.map (moved (p ++ a :: b :: q) l')).sum +
      (moved (p ++ a :: b :: q) l' a + (moved (p ++ a :: b :: q) l' b + (q.map (moved (p ++ a :: b :: q) l')).sum)) := by
    simp only [stepCost, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
  rw [this, m1, m2, m3, m4]
  simp only [stepCost, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
  omega

theorem noRev_swap {l' p q : List Nat} {a b : Nat} (hn : (p ++ a :: b :: q).Nodup)
    (hr : ¬ Reverses (p ++ a :: b :: q) l') (h : pos l' b < pos l' a) : ¬ Reverses (p ++ b :: a :: q) l' := by
  have e := (pos_swap hn).1
  have mem : ∀ s, s ∈ p ++ b :: a :: q → s ∈ p ++ a :: b :: q := by
    intro s hs; simp only [List.mem_append, List.mem_cons] at *
    rcases hs with h | h | h | h <;> simp [h]
  have hi := inj_pos (p ++ a :: b :: q)
  have pb := (pos_swap hn).2
  have key : ∀ s t, s ∈ p ++ a :: b :: q → t ∈ p ++ a :: b :: q → pos (p ++ b :: a :: q) s < pos (p ++ b :: a :: q) t →
      pos l' t < pos l' s → pos (p ++ a :: b :: q) s < pos (p ++ a :: b :: q) t := by
    intro s t hs ht h1 h2
    have ab : a ≠ b := by intro e; subst e; omega
    rw [e] at h1
    have hne : ¬ (s = b ∧ t = a) := by rintro ⟨rfl, rfl⟩; omega
    have i1 := hi s hs a (by simp)
    have i2 := hi s hs b (by simp)
    have i3 := hi t ht a (by simp)
    have i4 := hi t ht b (by simp)
    simp only [mv] at h1
    grind
  rintro ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4⟩
  exact hr ⟨x, mem x hx, y, mem y hy, z, mem z hz, key x y (mem x hx) (mem y hy) h1 h4,
    key y z (mem y hy) (mem z hz) h2 h3, h3, h4⟩

theorem sorted_of_adj (f : Nat → Int) : ∀ l : List Nat, (∀ p a b q, l = p ++ a :: b :: q → f a ≤ f b) →
    l.Pairwise (fun x y => f x ≤ f y)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | c :: d :: l, h => by
    have ih := sorted_of_adj f (d :: l) (fun p a b q e => h (c :: p) a b q (by rw [e]; rfl))
    have h0 : f c ≤ f d := h [] c d l rfl
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h0
    · have := (List.pairwise_cons.1 ih).1 y hy; omega

theorem descent {l l' : List Nat} (hn : l.Nodup) (hp : l'.Perm l) (hne : l ≠ l') :
    ∃ p a b q, l = p ++ a :: b :: q ∧ pos l' b < pos l' a := by
  refine Classical.byContradiction fun hc => hne ?_
  have hn' : l'.Nodup := hp.nodup_iff.2 hn
  refine List.Perm.eq_of_pairwise (le := fun x y => pos l' x ≤ pos l' y) ?_ ?_ ?_ hp.symm
  · intro a b ha hb h1 h2
    exact inj_pos l' a (hp.mem_iff.2 ha) b hb (by omega)
  · refine sorted_of_adj _ l fun p a b q e => ?_
    refine Classical.byContradiction fun h => hc ⟨p, a, b, q, e, by omega⟩
  · refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    simp only [pos, List.Nodup.idxOf_getElem hn']; omega

theorem sum_map_zero : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.sum_cons, sum_map_zero l]

theorem stepCost_self (l : List Nat) : stepCost l l = 0 := by
  have : l.map (moved l l) = l.map (fun _ => 0) := List.map_congr_left fun s _ => by simp [moved]
  rw [stepCost, this, sum_map_zero]

/-- A step that does not reverse three dancers can be replaced by exchanges of neighbours, two units of cost each. -/
theorem step_run (N : Nat) : ∀ l l' : List Nat, l.Nodup → l'.Perm l → ¬ Reverses l l' → stepCost l l' ≤ N →
    ∃ w, after l w = l' ∧ 2 * w.length = stepCost l l' := by
  induction N with
  | zero =>
    intro l l' hn hp hr hN
    by_cases e : l = l'
    · subst e; exact ⟨[], rfl, by rw [stepCost_self]; rfl⟩
    obtain ⟨p, a, b, q, rfl, h⟩ := descent hn hp e
    have := cost_swap hn (toward hn hp hr h); omega
  | succ N ih =>
    intro l l' hn hp hr hN
    by_cases e : l = l'
    · subst e; exact ⟨[], rfl, by rw [stepCost_self]; rfl⟩
    obtain ⟨p, a, b, q, rfl, h⟩ := descent hn hp e
    have hc := cost_swap hn (toward hn hp hr h)
    have pp : (p ++ a :: b :: q).Perm (p ++ b :: a :: q) := List.Perm.append_left p (List.Perm.swap b a q)
    obtain ⟨w, h1, h2⟩ := ih (p ++ b :: a :: q) l' (nodup_swap hn) (hp.trans pp) (noRev_swap hn hr h) (by omega)
    refine ⟨p.length :: w, ?_, by simp only [List.length_cons]; omega⟩
    show after (swapAt p.length (p ++ a :: b :: q)) w = l'
    rw [swapAt_append]; exact h1

theorem to_schedule (D : List (List Nat)) : ∀ l : List Nat, l.Nodup → (∀ r ∈ D, r.Perm l) → NoReversal l D →
    ∃ w, 2 * w.length = cost l D ∧ ∀ a b, (∃ r ∈ l :: D, Beside r a b) → Meet l w a b := by
  induction D with
  | nil =>
    intro l _ _ _
    refine ⟨[], rfl, ?_⟩
    rintro a b ⟨r, hr, h⟩
    have : r = l := by simpa using hr
    subst this; exact ⟨0, h⟩
  | cons l' D ih =>
    intro l hn hp hr
    have hp' := hp l' (by simp)
    obtain ⟨w1, h1, h2⟩ := step_run _ l l' hn hp' hr.1 (Nat.le_refl _)
    obtain ⟨w2, h3, h4⟩ := ih l' (hp'.nodup_iff.2 hn) (fun r hr => (hp r (by simp [hr])).trans hp'.symm) hr.2
    refine ⟨w1 ++ w2, by simp only [List.length_append, cost]; omega, ?_⟩
    rintro a b ⟨r, hr, h⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨0, h⟩
    · exact meet_right (by rw [h1]; exact h4 a b ⟨r, hr, h⟩)

/-- If every two of `n` dancers meet and no step reverses three dancers, the cost is at least `(n-1)(n-2)`. -/
theorem dance_lower (n : Nat) (D : List (List Nat)) (h : Full n D) (hr : NoReversal (List.range n) D) :
    (n - 1) * (n - 2) ≤ cost (List.range n) D := by
  obtain ⟨w, h1, h2⟩ := to_schedule D (List.range n) List.nodup_range h.rows hr
  have := lower_twice n w (fun a b ha hb hab => h2 a b (h.meet a b ha hb hab))
  omega

/-- The rows after the first one if the exchanges in `w` are performed one by one. -/
def rowsOf : List Nat → List Nat → List (List Nat)
  | _, [] => []
  | l, i :: w => swapAt i l :: rowsOf (swapAt i l) w

theorem swapAt_perm (i : Nat) (l : List Nat) : (swapAt i l).Perm l := by
  rcases swapAt_cases i l with h | ⟨p, a, b, q, h1, h2⟩
  · rw [h]
  · rw [h1] at h2 ⊢; rw [h2]; exact List.Perm.append_left p (List.Perm.swap a b q)

theorem rowsOf_perm (w : List Nat) : ∀ l, ∀ r ∈ rowsOf l w, r.Perm l := by
  induction w with
  | nil => intro l r hr; simp [rowsOf] at hr
  | cons i w ih =>
    intro l r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact swapAt_perm i l
    · exact (ih _ r hr).trans (swapAt_perm i l)

theorem swapAt_step (i : Nat) {l : List Nat} (hn : l.Nodup) :
    ¬ Reverses l (swapAt i l) ∧ stepCost l (swapAt i l) ≤ 2 := by
  rcases swapAt_cases i l with h | ⟨p, a, b, q, rfl, h2⟩
  · rw [h]; refine ⟨?_, by rw [stepCost_self]; omega⟩
    rintro ⟨x, _, y, _, z, _, h1, _, _, h4⟩; omega
  · rw [h2]
    have e := pos_swap hn
    have hi := inj_pos (p ++ a :: b :: q)
    have ab : a ≠ b := by
      simp only [List.nodup_append, List.nodup_cons, List.mem_cons, not_or] at hn; exact hn.2.1.1.1
    constructor
    · rintro ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4⟩
      rw [e.1] at h3 h4
      have i1 := lt_mv hi (m := (a, b)) ⟨by simp, by simp, e.2⟩ hx hy h1
      have i2 := lt_mv hi (m := (a, b)) ⟨by simp, by simp, e.2⟩ hy hz h2
      by_cases q1 : (x, y) = (a, b)
      · by_cases q2 : (y, z) = (a, b)
        · cases q1; cases q2; exact ab rfl
        · have := i2 q2; omega
      · have := i1 q1; omega
    · have ap : a ∉ p := by
        simp only [List.nodup_append, List.mem_cons] at hn; exact fun h => hn.2.2 a h a (Or.inl rfl) rfl
      have pa := pos_mid (q := b :: q) ap
      rw [cost_swap hn (by rw [e.1]; simp only [mv, ite_true, Ne.symm ab, ite_false]; omega), stepCost_self]
      exact Nat.le_refl _

theorem rowsOf_cost (w : List Nat) : ∀ l, l.Nodup → NoReversal l (rowsOf l w) ∧ cost l (rowsOf l w) ≤ 2 * w.length := by
  induction w with
  | nil => intro l _; exact ⟨trivial, Nat.le_refl _⟩
  | cons i w ih =>
    intro l hn
    have h1 := swapAt_step i hn
    have h2 := ih (swapAt i l) ((swapAt_perm i l).nodup_iff.2 hn)
    refine ⟨⟨h1.1, h2.1⟩, ?_⟩
    simp only [rowsOf, cost, List.length_cons]; omega

theorem rowsOf_mem (w : List Nat) : ∀ l k, after l (w.take k) ∈ l :: rowsOf l w := by
  induction w with
  | nil => intro l k; rw [List.take_nil]; exact List.mem_cons_self
  | cons i w ih =>
    intro l k
    rcases k with _ | k
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (swapAt i l) k)

/-- A dance with cost `(n-1)(n-2)`. -/
theorem dance_upper (n : Nat) :
    ∃ D, Full n D ∧ NoReversal (List.range n) D ∧ cost (List.range n) D = (n - 1) * (n - 2) := by
  obtain ⟨w, h1, h2⟩ := upper n
  have hf : Full n (rowsOf (List.range n) w) := ⟨rowsOf_perm w _, fun a b ha hb hab => by
    obtain ⟨k, h⟩ := h1 a b ha hb hab
    exact ⟨_, rowsOf_mem w _ k, h⟩⟩
  have hc := rowsOf_cost w (List.range n) List.nodup_range
  refine ⟨_, hf, hc.1, ?_⟩
  have := dance_lower n _ hf hc.1
  omega

/-- The least cost of a dance of `n` dancers in which every two meet and no step reverses three dancers is `(n-1)(n-2)`. -/
theorem least_cost (n : Nat) :
    (∃ D, Full n D ∧ NoReversal (List.range n) D ∧ cost (List.range n) D = (n - 1) * (n - 2)) ∧
    ∀ D, Full n D → NoReversal (List.range n) D → (n - 1) * (n - 2) ≤ cost (List.range n) D :=
  ⟨dance_upper n, dance_lower n⟩

/-! ### Arbitrary steps -/

theorem sub_mid {l t l' : List Nat} (hp : l'.Perm l) (ht : t.Nodup) (i j : Nat)
    (h : ∀ x ∈ t, x ∈ l ∧ (i : Int) ≤ pos l' x ∧ pos l' x < i + j) : t.length ≤ j := by
  have := List.Nodup.length_le_of_subset ht (l₂ := (l'.take (i + j)).drop i) (fun x hx => by
    obtain ⟨h1, h2, h3⟩ := h x hx
    simp only [pos] at h2 h3
    have hx' := hp.mem_iff.2 h1
    have h4 := List.idxOf_lt_length_of_mem hx'
    have h5 : l'.idxOf x - i < ((l'.take (i + j)).drop i).length := by
      rw [List.length_drop, List.length_take]; omega
    have e : ((l'.take (i + j)).drop i)[l'.idxOf x - i] = x := by
      rw [List.getElem_drop, List.getElem_take]
      have : i + (l'.idxOf x - i) = l'.idxOf x := by omega
      simp only [this]; exact List.getElem_idxOf h4
    exact e ▸ List.getElem_mem h5)
  rw [List.length_drop, List.length_take] at this; omega

theorem last_with (P : Nat → Prop) : ∀ l : List Nat, (∃ x ∈ l, P x) →
    ∃ p a r, l = p ++ a :: r ∧ P a ∧ ∀ y ∈ r, ¬ P y
  | [], h => by simp at h
  | c :: l, h => by
    by_cases hl : ∃ x ∈ l, P x
    · obtain ⟨p, a, r, e, h1, h2⟩ := last_with P l hl
      exact ⟨c :: p, a, r, by rw [e]; rfl, h1, h2⟩
    · obtain ⟨x, hx, hP⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨[], x, l, rfl, hP, fun y hy h => hl ⟨y, hy, h⟩⟩
      · exact absurd ⟨x, hx, hP⟩ hl

theorem pos_getElem {l : List Nat} (hn : l.Nodup) {i : Nat} (hi : i < l.length) : pos l l[i] = i := by
  simp only [pos, List.Nodup.idxOf_getElem hn]

theorem pos_lt {l : List Nat} {x : Nat} (h : x ∈ l) : pos l x < l.length := by
  have := List.idxOf_lt_length_of_mem h; simp only [pos]; omega

/-- If the step is not trivial, somebody moves to the right. -/
theorem some_right {l l' : List Nat} (hn : l.Nodup) (hp : l'.Perm l) (hne : l ≠ l') : ∃ x ∈ l, pos l x < pos l' x := by
  refine Classical.byContradiction fun hc => hne ?_
  have hle : ∀ x ∈ l, pos l' x ≤ pos l x := fun x hx => Classical.byContradiction fun h => hc ⟨x, hx, by omega⟩
  have hn' : l'.Nodup := hp.nodup_iff.2 hn
  refine List.ext_getElem hp.length_eq.symm fun i h1 h2 => ?_
  have hx : l[i] ∈ l := List.getElem_mem h1
  have e1 : pos l l[i] = i := pos_getElem hn h1
  have e2 : (i : Int) ≤ pos l' l[i] := by
    refine Classical.byContradiction fun h => ?_
    have := sub_mid (t := l.take (i + 1)) hp (List.Nodup.sublist (List.take_sublist ..) hn) 0 i (fun x hx => by
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hx
      rw [List.length_take] at hj
      rw [List.getElem_take] at e
      have hxl : x ∈ l := e ▸ List.getElem_mem _
      have e3 : pos l x = j := e ▸ pos_getElem hn _
      have := hle x hxl
      refine ⟨hxl, by simp only [pos]; omega, ?_⟩
      by_cases hji : j = i
      · subst hji; rw [← e]; omega
      · omega)
    rw [List.length_take] at this; omega
  have e3 := hle _ hx
  have e4 : pos l' l'[i] = i := pos_getElem hn' h2
  exact (inj_pos l' _ (hp.mem_iff.2 hx) _ (List.getElem_mem h2) (by omega))

/-- Two dancers `a`, `b` who can be exchanged such that both move towards their places and not beyond. -/
theorem exchange {l l' : List Nat} (hn : l.Nodup) (hp : l'.Perm l) (hne : l ≠ l') :
    ∃ p a m b q, l = p ++ a :: (m ++ b :: q) ∧ (p.length : Int) + m.length + 1 ≤ pos l' a ∧ pos l' b ≤ p.length := by
  obtain ⟨p, a, r, e, h1, h2⟩ := last_with (fun x => pos l x < pos l' x) l (some_right hn hp hne)
  have hn1 := hn
  rw [e] at hn1
  have hn2 := hn1
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hn1
  obtain ⟨np, ⟨ar, nr⟩, hd⟩ := hn1
  have ap : a ∉ p := fun h => hd a h a (Or.inl rfl) rfl
  have pa : pos l a = p.length := by rw [e]; exact pos_mid ap
  have hal : a ∈ l := by rw [e]; simp
  have ht := pos_lt (hp.mem_iff.2 hal)
  have hlen : l'.length = p.length + 1 + r.length := by
    rw [hp.length_eq, e]; simp only [List.length_append, List.length_cons]; omega
  -- the places of the dancers in `r`
  have pr : ∀ j (hj : j < r.length), pos l r[j] = p.length + 1 + j := by
    intro j hj
    have hj' : p.length + 1 + j < (p ++ a :: r).length := by simp only [List.length_append, List.length_cons]; omega
    have : (p ++ a :: r)[p.length + 1 + j] = r[j] := by
      rw [List.getElem_append_right (by omega)]
      have : p.length + 1 + j - p.length = j + 1 := by omega
      simp only [this, List.getElem_cons_succ]
    have := pos_getElem hn2 hj'
    simp_all
  have : ∃ b ∈ r, pos l b ≤ pos l' a ∧ pos l' b ≤ p.length := by
    refine Classical.byContradiction fun hc => ?_
    obtain ⟨d, hd⟩ : ∃ d : Nat, pos l' a = p.length + d := ⟨(pos l' a - p.length).toNat, by omega⟩
    have := sub_mid (t := a :: r.take d) hp (List.nodup_cons.2 ⟨fun h => ar (List.mem_of_mem_take h),
      List.Nodup.sublist (List.take_sublist ..) nr⟩) (p.length + 1) d (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hal, by omega, by omega⟩
        · obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.1 hx
          rw [List.length_take] at hj
          rw [List.getElem_take] at ej
          have hxr : x ∈ r := ej ▸ List.getElem_mem _
          have e3 : pos l x = p.length + 1 + j := ej ▸ pr j (by omega)
          have h3 := h2 x hxr
          have h4 : ¬ pos l' x ≤ p.length := fun h => hc ⟨x, hxr, by omega, h⟩
          exact ⟨by rw [e]; simp [hxr], by omega, by omega⟩)
    simp only [List.length_cons, List.length_take] at this; omega
  obtain ⟨b, hb, h3, h4⟩ := this
  obtain ⟨m, q, er⟩ := List.append_of_mem hb
  refine ⟨p, a, m, b, q, by rw [e, er], ?_, h4⟩
  have hm : m.length < r.length := by rw [er]; simp
  have := pr m.length hm
  have e5 : r[m.length] = b := by simp [er]
  rw [e5] at this; omega

/-- The two dancers `a`, `b` in the row `p a m b q` change places. -/
theorem pos_far {p m q : List Nat} {a b : Nat} (hn : (p ++ a :: (m ++ b :: q)).Nodup) :
    pos (p ++ b :: (m ++ a :: q)) = mv (pos (p ++ a :: (m ++ b :: q))) (a, b) ∧
    pos (p ++ a :: (m ++ b :: q)) a = p.length ∧ pos (p ++ a :: (m ++ b :: q)) b = p.length + m.length + 1 := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨_, ⟨⟨am, ab, aq⟩, _, ⟨bq, _⟩, hd2⟩, hd⟩ := hn
  have ap : a ∉ p := fun h => hd a h a (Or.inl rfl) rfl
  have bp : b ∉ p := fun h => hd b h b (Or.inr (Or.inr (Or.inl rfl))) rfl
  have bm : b ∉ m := fun h => hd2 b h b (Or.inl rfl) rfl
  refine ⟨?_, pos_mid ap, ?_⟩
  · funext s
    simp only [pos, mv, List.idxOf_append, List.idxOf_cons, ap, bp, am, bm, ite_false]
    by_cases h1 : s = a
    · subst h1; simp [ap, am, ab, Ne.symm ab]
    by_cases h2 : s = b
    · subst h2; simp [bp, h1]
    by_cases h3 : s ∈ p <;> by_cases h4 : s ∈ m <;> simp [h1, h2, h3, h4, Ne.symm h1, Ne.symm h2]
  · simp only [pos, List.idxOf_append, List.idxOf_cons, bp, bm, ite_false]
    simp [ab]; omega

theorem cost_far {l' p m q : List Nat} {a b : Nat} (hn : (p ++ a :: (m ++ b :: q)).Nodup)
    (h : (p.length : Int) + m.length + 1 ≤ pos l' a ∧ pos l' b ≤ p.length) :
    stepCost (p ++ a :: (m ++ b :: q)) l' = stepCost (p ++ b :: (m ++ a :: q)) l' + 2 * (m.length + 1) := by
  obtain ⟨e, pa, pb⟩ := pos_far hn
  have hn' := hn
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn'
  obtain ⟨_, ⟨⟨am, ab, aq⟩, _, ⟨bq, _⟩, hd2⟩, hd⟩ := hn'
  have ap : a ∉ p := fun h => hd a h a (Or.inl rfl) rfl
  have bp : b ∉ p := fun h => hd b h b (Or.inr (Or.inr (Or.inl rfl))) rfl
  have bm : b ∉ m := fun h => hd2 b h b (Or.inl rfl) rfl
  generalize hf : moved (p ++ a :: (m ++ b :: q)) l' = f at *
  generalize hg : moved (p ++ b :: (m ++ a :: q)) l' = g at *
  have same : ∀ s, s ≠ a → s ≠ b → f s = g s := by
    intro s h1 h2; rw [← hf, ← hg]; simp only [moved, e, mv, h1, h2, ite_false]
  have m1 : p.map f = p.map g :=
    List.map_congr_left fun s hs => same s (fun e => ap (e ▸ hs)) (fun e => bp (e ▸ hs))
  have m2 : m.map f = m.map g :=
    List.map_congr_left fun s hs => same s (fun e => am (e ▸ hs)) (fun e => bm (e ▸ hs))
  have m3 : q.map f = q.map g :=
    List.map_congr_left fun s hs => same s (fun e => aq (e ▸ hs)) (fun e => bq (e ▸ hs))
  have m4 : f a = g a + (m.length + 1) := by
    rw [← hf, ← hg]; simp only [moved, e, mv, ite_true]; omega
  have m5 : f b = g b + (m.length + 1) := by
    rw [← hf, ← hg]; simp only [moved, e, mv, Ne.symm ab, ite_true, ite_false]; omega
  have c1 : stepCost (p ++ a :: (m ++ b :: q)) l' = (p.map f).sum + (f a + ((m.map f).sum + (f b + (q.map f).sum))) := by
    simp only [stepCost, hf, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
  have c2 : stepCost (p ++ b :: (m ++ a :: q)) l' = (p.map g).sum + (g b + ((m.map g).sum + (g a + (q.map g).sum))) := by
    simp only [stepCost, hg, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
  rw [c1, c2, m1, m2, m3, m4, m5]; omega

theorem walk_right (m : List Nat) : ∀ (p : List Nat) (a : Nat) (r : List Nat),
    ∃ w, w.length = m.length ∧ after (p ++ a :: (m ++ r)) w = p ++ (m ++ a :: r) := by
  induction m with
  | nil => intro p a r; exact ⟨[], rfl, rfl⟩
  | cons c m ih =>
    intro p a r
    obtain ⟨w, h1, h2⟩ := ih (p ++ [c]) a r
    refine ⟨p.length :: w, by simp only [List.length_cons, h1], ?_⟩
    show after (swapAt p.length (p ++ a :: c :: (m ++ r))) w = _
    rw [swapAt_append]
    have : p ++ c :: a :: (m ++ r) = (p ++ [c]) ++ a :: (m ++ r) := by simp
    rw [this, h2]; simp

theorem walk_left (m : List Nat) : ∀ (p : List Nat) (b : Nat) (r : List Nat),
    ∃ w, w.length = m.length ∧ after (p ++ (m ++ b :: r)) w = p ++ b :: (m ++ r) := by
  induction m with
  | nil => intro p b r; exact ⟨[], rfl, rfl⟩
  | cons c m ih =>
    intro p b r
    obtain ⟨w, h1, h2⟩ := ih (p ++ [c]) b r
    refine ⟨w ++ [p.length], by simp only [List.length_append, List.length_cons, List.length_nil, h1], ?_⟩
    have : p ++ (c :: m ++ b :: r) = (p ++ [c]) ++ (m ++ b :: r) := by simp
    rw [after_append, this, h2]
    have : (p ++ [c]) ++ b :: (m ++ r) = p ++ c :: b :: (m ++ r) := by simp
    rw [this]
    show swapAt p.length (p ++ c :: b :: (m ++ r)) = _
    rw [swapAt_append]; rfl

/-- An exchange at distance `d` can be replaced by `2d - 1` exchanges of neighbours. -/
theorem simulate (p m q : List Nat) (a b : Nat) :
    ∃ w, w.length = 2 * m.length + 1 ∧ after (p ++ a :: (m ++ b :: q)) w = p ++ b :: (m ++ a :: q) := by
  obtain ⟨w1, h1, h2⟩ := walk_right m p a (b :: q)
  obtain ⟨w2, h3, h4⟩ := walk_left m p b (a :: q)
  refine ⟨w1 ++ (p.length + m.length) :: w2, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
  rw [after_append, h2]
  show after (swapAt (p.length + m.length) (p ++ (m ++ a :: b :: q))) w2 = _
  have : p ++ (m ++ a :: b :: q) = (p ++ m) ++ a :: b :: q := by simp
  rw [this, ← List.length_append, swapAt_append]
  have : (p ++ m) ++ b :: a :: q = p ++ (m ++ b :: a :: q) := by simp
  rw [this, h4]

/-! Pairs of neighbours, from left to right. -/

def first (a : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | b :: _ => [(a, b)]

def adj : List Nat → List (Nat × Nat)
  | [] => []
  | a :: l => first a l ++ adj l

def last : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | [c], a => [(c, a)]
  | _ :: d :: l, a => last (d :: l) a

theorem adj_append (p : List Nat) (a : Nat) (r : List Nat) : adj (p ++ a :: r) = adj p ++ last p a ++ adj (a :: r) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    match p, ih with
    | [], _ => rfl
    | d :: p, ih =>
      have ih : adj (d :: p ++ a :: r) = adj (d :: p) ++ last (d :: p) a ++ adj (a :: r) := ih
      show (c, d) :: adj (d :: p ++ a :: r) = _
      rw [ih]; rfl

theorem last_length (a : Nat) : ∀ p : List Nat, (last p a).length ≤ 1
  | [] => by simp [last]
  | [_] => by simp [last]
  | _ :: d :: l => by simp only [last]; exact last_length a (d :: l)

theorem first_length (a : Nat) (l : List Nat) : (first a l).length ≤ 1 := by cases l <;> simp [first]

theorem first_append (a : Nat) (c : Nat) (m r : List Nat) : first a (c :: m ++ r) = first a (c :: m) := rfl

theorem mem_adj {l : List Nat} {x y : Nat} : (x, y) ∈ adj l ↔ ∃ p q, l = p ++ x :: y :: q := by
  constructor
  · intro h
    induction l with
    | nil => simp [adj] at h
    | cons c l ih =>
      simp only [adj, List.mem_append] at h
      rcases h with h | h
      · cases l with
        | nil => simp [first] at h
        | cons d l =>
          simp only [first, List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨[], l, rfl⟩
      · obtain ⟨p, q, e⟩ := ih h; exact ⟨c :: p, q, by rw [e]; rfl⟩
  · rintro ⟨p, q, rfl⟩
    rw [adj_append]; simp [adj, first]

theorem beside_iff {l : List Nat} {x y : Nat} : Beside l x y ↔ (x, y) ∈ adj l ∨ (y, x) ∈ adj l := by
  rw [mem_adj, mem_adj]
  constructor
  · rintro ⟨p, q, h | h⟩
    · exact Or.inl ⟨p, q, h⟩
    · exact Or.inr ⟨p, q, h⟩
  · rintro (⟨p, q, h⟩ | ⟨p, q, h⟩)
    · exact ⟨p, q, Or.inl h⟩
    · exact ⟨p, q, Or.inr h⟩

/-- An exchange at distance `d` creates at most `d + 1` new pairs of neighbours, and at most `4`. -/
theorem new_pairs (p m q : List Nat) (a b : Nat) : ∃ Q : List (Nat × Nat),
    2 * m.length + 1 + Q.length ≤ 3 * (m.length + 1) ∧
    ∀ x y, Beside (p ++ b :: (m ++ a :: q)) x y → Beside (p ++ a :: (m ++ b :: q)) x y ∨ (x, y) ∈ Q ∨ (y, x) ∈ Q := by
  have l1 := last_length b p
  have l2 := first_length a q
  match m with
  | [] =>
    refine ⟨last p b ++ first a q, by simp only [List.length_append, List.length_nil]; omega, fun x y h => ?_⟩
    rw [beside_iff] at h ⊢
    simp only [List.nil_append, adj_append, adj, first, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h ⊢
    grind
  | [c] =>
    refine ⟨last p b ++ first a q, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      fun x y h => ?_⟩
    rw [beside_iff] at h ⊢
    simp only [List.cons_append, List.nil_append, adj_append, adj, first, List.mem_append, List.mem_cons,
      Prod.mk.injEq] at h ⊢
    grind
  | c :: d :: m =>
    have l3 := last_length a (c :: d :: m)
    refine ⟨last p b ++ (b, c) :: last (c :: d :: m) a ++ first a q, by
      simp only [List.length_append, List.length_cons] at *; omega, fun x y h => ?_⟩
    rw [beside_iff] at h ⊢
    have e1 : adj (p ++ b :: (c :: d :: m ++ a :: q)) = adj p ++ last p b ++ ((b, c) :: (adj (c :: d :: m) ++
        last (c :: d :: m) a ++ (first a q ++ adj q))) := by
      rw [adj_append]
      show _ ++ ((b, c) :: adj (c :: d :: m ++ a :: q)) = _
      rw [adj_append]; rfl
    have e2 : adj (p ++ a :: (c :: d :: m ++ b :: q)) = adj p ++ last p a ++ ((a, c) :: (adj (c :: d :: m) ++
        last (c :: d :: m) b ++ (first b q ++ adj q))) := by
      rw [adj_append]
      show _ ++ ((a, c) :: adj (c :: d :: m ++ b :: q)) = _
      rw [adj_append]; rfl
    rw [e1] at h
    rw [e2]
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at h ⊢
    grind

/-- Every step of cost `2S` can be replaced by `A` exchanges of neighbours and creates `B` new pairs of neighbours,
where `A + B ≤ 3S`. -/
theorem any_step (N : Nat) : ∀ l l' : List Nat, l.Nodup → l'.Perm l → stepCost l l' ≤ N →
    ∃ (w : List Nat) (Q : List (Nat × Nat)), after l w = l' ∧ 2 * (w.length + Q.length) ≤ 3 * stepCost l l' ∧
      ∀ x y, Beside l' x y → Beside l x y ∨ (x, y) ∈ Q ∨ (y, x) ∈ Q := by
  induction N with
  | zero =>
    intro l l' hn hp hN
    by_cases e : l = l'
    · subst e; exact ⟨[], [], rfl, Nat.zero_le _, fun x y h => Or.inl h⟩
    obtain ⟨p, a, m, b, q, rfl, h⟩ := exchange hn hp e
    have := cost_far hn h; omega
  | succ N ih =>
    intro l l' hn hp hN
    by_cases e : l = l'
    · subst e; exact ⟨[], [], rfl, Nat.zero_le _, fun x y h => Or.inl h⟩
    obtain ⟨p, a, m, b, q, rfl, h⟩ := exchange hn hp e
    have hc := cost_far hn h
    have pp : (p ++ b :: (m ++ a :: q)).Perm (p ++ a :: (m ++ b :: q)) := by
      refine List.Perm.append_left p ?_
      have h1 : (b :: (m ++ a :: q)).Perm (b :: a :: (m ++ q)) := List.Perm.cons b List.perm_middle
      have h2 : (a :: (m ++ b :: q)).Perm (a :: b :: (m ++ q)) := List.Perm.cons a List.perm_middle
      exact h1.trans ((List.Perm.swap a b _).trans h2.symm)
    obtain ⟨w1, s1, s2⟩ := simulate p m q a b
    obtain ⟨Q1, n1, n2⟩ := new_pairs p m q a b
    obtain ⟨w2, Q2, i1, i2, i3⟩ := ih (p ++ b :: (m ++ a :: q)) l' (pp.nodup_iff.2 hn) (hp.trans pp.symm) (by omega)
    refine ⟨w1 ++ w2, Q1 ++ Q2, by rw [after_append, s2, i1], by simp only [List.length_append]; omega, ?_⟩
    intro x y hxy
    simp only [List.mem_append]
    rcases i3 x y hxy with h | h | h
    · rcases n2 x y h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem any_schedule (D : List (List Nat)) : ∀ l : List Nat, l.Nodup → (∀ r ∈ D, r.Perm l) →
    ∃ (w : List Nat) (Q : List (Nat × Nat)), 2 * (w.length + Q.length) ≤ 3 * cost l D ∧
      ∀ a b, (∃ r ∈ l :: D, Beside r a b) → Meet l w a b ∧ (Beside l a b ∨ (a, b) ∈ Q ∨ (b, a) ∈ Q) := by
  induction D with
  | nil =>
    intro l _ _
    refine ⟨[], [], Nat.zero_le _, ?_⟩
    rintro a b ⟨r, hr, h⟩
    have : r = l := by simpa using hr
    subst this; exact ⟨⟨0, h⟩, Or.inl h⟩
  | cons l' D ih =>
    intro l hn hp
    have hp' := hp l' (by simp)
    obtain ⟨w1, Q1, h1, h2, h3⟩ := any_step _ l l' hn hp' (Nat.le_refl _)
    obtain ⟨w2, Q2, h4, h5⟩ := ih l' (hp'.nodup_iff.2 hn) (fun r hr => (hp r (by simp [hr])).trans hp'.symm)
    refine ⟨w1 ++ w2, Q1 ++ Q2, by simp only [List.length_append, cost]; omega, ?_⟩
    rintro a b ⟨r, hr, h⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨⟨0, h⟩, Or.inl h⟩
    · obtain ⟨h6, h7⟩ := h5 a b ⟨r, hr, h⟩
      refine ⟨meet_right (by rw [h1]; exact h6), ?_⟩
      simp only [List.mem_append]
      rcases h7 with h | h | h
      · rcases h3 a b h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))

/-- The pairs `(a, b)` with `a + 2 ≤ b < n`. -/
def farPairs : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (List.range (n - 1)).map (fun a => (a, n)) ++ farPairs n

theorem mem_farPairs {n a b : Nat} : (a, b) ∈ farPairs n ↔ a + 2 ≤ b ∧ b < n := by
  induction n with
  | zero => simp [farPairs]
  | succ n ih =>
    simp only [farPairs, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨x, h, rfl, rfl⟩ | h) <;> omega
    · intro h
      by_cases hb : b = n
      · exact Or.inl ⟨a, by omega, rfl, hb.symm⟩
      · exact Or.inr (by omega)

theorem farPairs_nodup (n : Nat) : (farPairs n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_append.2 ⟨?_, ih, ?_⟩
    · exact List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range
    · rintro ⟨x, y⟩ h1 ⟨x', y'⟩ h2 e
      rw [mem_farPairs] at h2
      simp only [List.mem_map, Prod.mk.injEq] at h1 e
      obtain ⟨_, _, _, h3⟩ := h1; omega

theorem farPairs_length (n : Nat) : 2 * (farPairs n).length = (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [farPairs, List.length_append, List.length_map, List.length_range]
    rcases n with _ | _ | k
    · rfl
    · rfl
    · have e1 : k + 1 + 1 - 1 = k + 1 := rfl
      have e2 : k + 1 + 1 - 2 = k := rfl
      have e3 : k + 1 + 1 + 1 - 1 = k + 2 := rfl
      have e4 : k + 1 + 1 + 1 - 2 = k + 1 := rfl
      rw [e1, e2] at ih
      rw [e1, e3, e4]
      have a1 : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := Nat.add_mul k 2 (k + 1)
      have a2 := Nat.mul_comm k (k + 1)
      omega

theorem count_pairs (n : Nat) (Q : List (Nat × Nat))
    (h : ∀ a b, a + 2 ≤ b → b < n → (a, b) ∈ Q ∨ (b, a) ∈ Q) : (n - 1) * (n - 2) ≤ 2 * Q.length := by
  have := List.Nodup.length_le_of_subset (farPairs_nodup n) (l₂ := Q.map fun x => (min x.1 x.2, max x.1 x.2)) (by
    rintro ⟨a, b⟩ hab
    rw [mem_farPairs] at hab
    refine List.mem_map.2 ?_
    rcases h a b hab.1 hab.2 with h | h
    · exact ⟨_, h, by simp only [Prod.mk.injEq]; omega⟩
    · exact ⟨_, h, by simp only [Prod.mk.injEq]; omega⟩)
  rw [List.length_map] at this
  have := farPairs_length n; omega

theorem pos_range {n a : Nat} (h : a < n) : pos (List.range n) a = a := by
  have := pos_getElem (List.nodup_range (n := n)) (i := a) (by simpa using h)
  simpa using this

/-- With arbitrary steps the cost is at least `2(n-1)(n-2)/3`. -/
theorem any_lower (n : Nat) (D : List (List Nat)) (h : Full n D) :
    2 * ((n - 1) * (n - 2)) ≤ 3 * cost (List.range n) D := by
  obtain ⟨w, Q, h1, h2⟩ := any_schedule D (List.range n) List.nodup_range h.rows
  have h3 := lower_twice n w (fun a b ha hb hab => (h2 a b (h.meet a b ha hb hab)).1)
  have h4 := count_pairs n Q (fun a b hab hb => by
    rcases (h2 a b (h.meet a b (by omega) hb (by omega))).2 with h | h
    · have := pos_beside List.nodup_range h
      rw [pos_range (by omega : a < n), pos_range hb] at this; omega
    · exact h)
  omega

/-! ### Two dances of eight dancers -/

def besideB : List Nat → Nat → Nat → Bool
  | c :: d :: l, a, b => (c == a && d == b) || (c == b && d == a) || besideB (d :: l) a b
  | _, _, _ => false

theorem beside_of (a b : Nat) : ∀ l, besideB l a b = true → Beside l a b
  | [], h => by simp [besideB] at h
  | [_], h => by simp [besideB] at h
  | c :: d :: l, h => by
    simp only [besideB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
    · exact ⟨[], l, Or.inl rfl⟩
    · exact ⟨[], l, Or.inr rfl⟩
    · obtain ⟨p, q, h⟩ := beside_of a b (d :: l) h
      exact ⟨c :: p, q, h.imp (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)⟩

theorem full_of (n : Nat) (D : List (List Nat)) (h1 : ∀ l ∈ D, l.Perm (List.range n))
    (h2 : ∀ a < n, ∀ b < n, a ≠ b → ∃ l ∈ List.range n :: D, besideB l a b = true) : Full n D :=
  ⟨h1, fun a b ha hb hab => (h2 a ha b hb hab).imp fun _ h => ⟨h.1, beside_of a b _ h.2⟩⟩

/-- The dance in the question. No step reverses three dancers, and the cost is 42. -/
theorem question : Full 8 [[1,3,0,5,2,7,4,6], [3,5,1,7,0,6,2,4], [5,7,3,6,1,4,0,2]] ∧
    NoReversal (List.range 8) [[1,3,0,5,2,7,4,6], [3,5,1,7,0,6,2,4], [5,7,3,6,1,4,0,2]] ∧
    cost (List.range 8) [[1,3,0,5,2,7,4,6], [3,5,1,7,0,6,2,4], [5,7,3,6,1,4,0,2]] = 42 :=
  ⟨full_of _ _ (by decide) (by decide), ⟨by decide, by decide, by decide, trivial⟩, by decide⟩

/-- With other steps 34 is possible. -/
theorem thirty_four : Full 8 [[0,1,2,3,4,6,5,7], [0,1,2,4,3,6,5,7], [0,6,2,4,1,3,5,7], [0,6,2,4,1,5,3,7],
      [6,0,2,4,1,7,5,3], [6,1,2,4,0,7,5,3], [6,1,4,2,7,0,5,3], [6,1,4,7,2,5,0,3]] ∧
    cost (List.range 8) [[0,1,2,3,4,6,5,7], [0,1,2,4,3,6,5,7], [0,6,2,4,1,3,5,7], [0,6,2,4,1,5,3,7],
      [6,0,2,4,1,7,5,3], [6,1,2,4,0,7,5,3], [6,1,4,2,7,0,5,3], [6,1,4,7,2,5,0,3]] = 34 :=
  ⟨full_of _ _ (by decide) (by decide), by decide⟩

/-! Tests of the definitions -/

example : stepCost [0,1,2] [2,1,0] = 4 := by decide
example : Reverses [0,1,2] [2,1,0] := by decide
example : ¬ Reverses [0,1,2] [2,0,1] := by decide
example : swapAt 1 [5,6,7,8] = [5,7,6,8] := by decide
example : after [0,1,2,3] [1,2,1] = [0,3,2,1] := by decide
example : cost [0,1,2,3] (rowsOf [0,1,2,3] [1,2,1]) = 6 := by decide

#print axioms fewest_exchanges
#print axioms least_cost
#print axioms any_lower
#print axioms question
#print axioms thirty_four

end Dance
