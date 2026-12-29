/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
Lean 4.37.1, core library only.

A word is rearranged by writing first its letters in odd positions and then those in even positions, where both parts
are rearranged by the same rule. How often must this be repeated until a word of `n` distinct letters returns?

* `order_two`: for `n ≥ 3` the word returns after two steps if and only if `n = 2 ^ b` or `n = 2 ^ b - 1`.
* `order_plus_one`, `order_plus_two`: for odd `b` and `n = 2 ^ b + 1`, and for odd `b ≥ 3` and `n = 2 ^ b + 2`, it
  returns for the first time after `n - 1` steps.
* `order_plus_one_even`: the number of steps for `n = 2 ^ (2 * m) + 1` with `m ≥ 2`.
* `order_minus_two`: for odd `b ≥ 3` and `n = 2 ^ b - 2` it returns after `3 * 2 ^ (b - 2) - 2` steps.

`iter shuffle t s = s ↔ N ∣ t` for all `t` says that `N` is the number of steps until `s` returns for the first time.
-/
set_option autoImplicit false
namespace Shuffle

/-! ## Repeated steps -/

/-- `iter f t x` applies `f` to `x` exactly `t` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => iter f t (f x)

theorem iter_add {α : Type} (f : α → α) (s t : Nat) (x : α) : iter f (s + t) x = iter f t (iter f s x) := by
  induction s generalizing x with
  | zero => simp [iter]
  | succ s ih => rw [Nat.succ_add]; exact ih (f x)

theorem iter_succ {α : Type} (f : α → α) (t : Nat) (x : α) : iter f (t + 1) x = f (iter f t x) :=
  iter_add f t 1 x

theorem iter_mem {α : Type} {f : α → α} {X : List α} (cl : ∀ x ∈ X, f x ∈ X) (t : Nat) :
    ∀ x ∈ X, iter f t x ∈ X := by
  induction t with
  | zero => exact fun x h => h
  | succ t ih => exact fun x h => ih _ (cl x h)

theorem iter_inj {α : Type} {f : α → α} {X : List α} (cl : ∀ x ∈ X, f x ∈ X)
    (inj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) (t : Nat) :
    ∀ x ∈ X, ∀ y ∈ X, iter f t x = iter f t y → x = y := by
  induction t with
  | zero => exact fun x _ y _ h => h
  | succ t ih => exact fun x hx y hy h => inj x hx y hy (ih _ (cl x hx) _ (cl y hy) h)

theorem iter_mul {α : Type} {f : α → α} {p : Nat} {a : α} (h : iter f p a = a) (q : Nat) : iter f (p * q) a = a := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iter_add, ih, h]

theorem iter_mod {α : Type} {f : α → α} {p : Nat} {a : α} (h : iter f p a = a) (t : Nat) :
    iter f t a = iter f (t % p) a := by
  conv => lhs; rw [← Nat.div_add_mod t p, iter_add, iter_mul h]

/-- If `p > 0` is the least positive number of steps that fixes `a`, then exactly the multiples of `p` fix `a`. -/
theorem period {α : Type} {f : α → α} {a : α} {p : Nat} (p0 : 0 < p) (hp : iter f p a = a)
    (mini : ∀ t, 0 < t → t < p → iter f t a ≠ a) (t : Nat) : iter f t a = a ↔ p ∣ t := by
  constructor
  · intro h
    rw [iter_mod hp] at h
    by_cases z : t % p = 0
    · exact Nat.dvd_of_mod_eq_zero z
    · exact absurd h (mini _ (by omega) (Nat.mod_lt _ p0))
  · rintro ⟨q, rfl⟩
    exact iter_mul hp q

/-- `y` is reached from `x` after some number of steps. -/
def Reach {α : Type} (f : α → α) (x y : α) : Prop := ∃ t, iter f t x = y

theorem Reach.refl {α : Type} (f : α → α) (x : α) : Reach f x x := ⟨0, rfl⟩

theorem Reach.trans {α : Type} {f : α → α} {x y z : α} : Reach f x y → Reach f y z → Reach f x z
  | ⟨s, hs⟩, ⟨t, ht⟩ => ⟨s + t, by rw [iter_add, hs, ht]⟩

theorem Reach.step {α : Type} {f : α → α} {x y z : α} (h : Reach f x y) (e : f y = z) : Reach f x z :=
  h.trans ⟨1, e⟩

theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases c : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, pm⟩ := c
      exact ih m hm pm
    · exact ⟨n, hn, fun m hm pm => c ⟨m, hm, pm⟩⟩

/-- If `f` permutes the members of the list `X` and all of them are reached from one of them, then `f` moves them in
one cycle, whose length is the length of `X`. -/
theorem one_cycle {α : Type} {f : α → α} {X : List α} {a : α} (nd : X.Nodup) (ha : a ∈ X)
    (cl : ∀ x ∈ X, f x ∈ X) (inj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) (reach : ∀ x ∈ X, Reach f a x) :
    ∀ x ∈ X, ∀ t, iter f t x = x ↔ X.length ∣ t := by
  have back : ∀ s t, iter f (s + t) a = iter f s a → iter f t a = a := by
    intro s t h
    rw [Nat.add_comm, iter_add] at h
    exact iter_inj cl inj s _ (iter_mem cl t a ha) _ ha h
  have orbit : ∀ k, (∀ i j, i < j → j < k → iter f i a ≠ iter f j a) → k ≤ X.length := by
    intro k hk
    have h1 : ((List.range k).map fun t => iter f t a).Nodup := by
      refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem ?_)
      intro i j _ hj ij
      exact hk i j ij (List.mem_range.1 hj)
    have h2 := h1.length_le_of_subset (l₂ := X) (by
      intro x hx
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact iter_mem cl t a ha)
    simpa using h2
  have some_period : ∃ p, 0 < p ∧ iter f p a = a := by
    apply Classical.byContradiction
    intro hn
    have := orbit (X.length + 1) (by
      intro i j ij _ h
      exact hn ⟨j - i, by omega, back i (j - i) (by rw [Nat.add_sub_cancel' (by omega)]; exact h.symm)⟩)
    omega
  obtain ⟨p, ⟨p0, hp⟩, mini⟩ := least some_period
  have dvd := period p0 hp fun t t0 ht e => mini t ht ⟨t0, e⟩
  have h1 : p ≤ X.length := orbit p (by
    intro i j ij jp h
    exact mini (j - i) (by omega) ⟨by omega, back i (j - i) (by rw [Nat.add_sub_cancel' (by omega)]; exact h.symm)⟩)
  have h2 : X.length ≤ p := by
    have := nd.length_le_of_subset (l₂ := (List.range p).map fun t => iter f t a) (by
      intro x hx
      obtain ⟨t, rfl⟩ := reach x hx
      exact List.mem_map.2 ⟨t % p, List.mem_range.2 (Nat.mod_lt _ p0), (iter_mod hp t).symm⟩)
    simpa using this
  have e : p = X.length := by omega
  subst e
  intro x hx t
  obtain ⟨s, rfl⟩ := reach x hx
  rw [← dvd, ← iter_add]
  constructor
  · exact back s t
  · intro h
    rw [Nat.add_comm, iter_add, h]

/-! Let `P` undo the steps of `Q`, where the member `x` of `X` stands for `q x`. -/

theorem undo_iter {α β : Type} {P : β → β} {Q : α → α} {q : α → β} {X : List α} (cl : ∀ x ∈ X, Q x ∈ X)
    (inv : ∀ x ∈ X, P (q (Q x)) = q x) (t : Nat) : ∀ x ∈ X, iter P t (q (iter Q t x)) = q x := by
  induction t with
  | zero => intro x _; rfl
  | succ t ih => intro x hx; rw [iter_succ Q, iter, inv _ (iter_mem cl t x hx), ih x hx]

theorem undo_fixes {α β : Type} {P : β → β} {Q : α → α} {q : α → β} {X : List α} (cl : ∀ x ∈ X, Q x ∈ X)
    (inv : ∀ x ∈ X, P (q (Q x)) = q x) (qi : ∀ x ∈ X, ∀ y ∈ X, q x = q y → x = y) (t : Nat) :
    (∀ x ∈ X, iter P t (q x) = q x) ↔ ∀ x ∈ X, iter Q t x = x := by
  constructor
  · intro h x hx
    have m := iter_mem cl t x hx
    exact qi _ m _ hx ((h _ m).symm.trans (undo_iter cl inv t x hx))
  · intro h x hx
    have := undo_iter cl inv t x hx
    rwa [h x hx] at this

theorem undo_cycle {α β : Type} {P : β → β} {Q : α → α} {q : α → β} {X : List α} {a : α} (nd : X.Nodup) (ha : a ∈ X)
    (cl : ∀ x ∈ X, Q x ∈ X) (inv : ∀ x ∈ X, P (q (Q x)) = q x) (qi : ∀ x ∈ X, ∀ y ∈ X, q x = q y → x = y)
    (reach : ∀ x ∈ X, Reach Q a x) : ∀ x ∈ X, ∀ t, iter P t (q x) = q x ↔ X.length ∣ t := by
  have cyc := one_cycle nd ha cl (fun x hx y hy e => qi x hx y hy (by rw [← inv x hx, e, inv y hy])) reach
  intro x hx t
  have big : t ≤ X.length * t := Nat.le_mul_of_pos_left _ (List.length_pos_of_mem hx)
  have all := Nat.dvd_mul_right X.length t
  have m := iter_mem cl (X.length * t - t) x hx
  have e := undo_iter cl inv t _ m
  rw [← iter_add, Nat.sub_add_cancel big, (cyc x hx _).2 all] at e
  rw [e]
  constructor
  · intro h
    have := Nat.dvd_sub all ((cyc x hx _).1 (qi _ m _ hx h))
    rwa [Nat.sub_sub_self big] at this
  · intro h
    rw [(cyc x hx _).2 (Nat.dvd_sub all h)]

/-! ## The shuffle -/

/-- The letters in odd positions, that is the first, the third, the fifth letter and so on. -/
def odds {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: s => a :: odds s

/-- The letters in even positions. -/
def evens {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: s => b :: evens s

theorem length_odds {α : Type} : ∀ s : List α, (odds s).length = (s.length + 1) / 2
  | [] => by simp [odds]
  | [_] => by simp [odds]
  | _ :: _ :: s => by simp only [odds, List.length_cons, length_odds s]; omega

theorem length_evens {α : Type} : ∀ s : List α, (evens s).length = s.length / 2
  | [] => by simp [evens]
  | [_] => by simp [evens]
  | _ :: _ :: s => by simp only [evens, List.length_cons, length_evens s]; omega

theorem get_odds {α : Type} : ∀ (s : List α) (j : Nat), (odds s)[j]? = s[2 * j]?
  | [], _ => by simp [odds]
  | [a], 0 => rfl
  | [a], j + 1 => by simp [odds, Nat.mul_succ]
  | a :: _ :: s, 0 => rfl
  | a :: _ :: s, j + 1 => by simp only [odds, List.getElem?_cons_succ, Nat.mul_succ, get_odds s j]

theorem get_evens {α : Type} : ∀ (s : List α) (j : Nat), (evens s)[j]? = s[2 * j + 1]?
  | [], _ => by simp [evens]
  | [a], j => by simp [evens]
  | _ :: b :: s, 0 => rfl
  | _ :: b :: s, j + 1 => by simp only [evens, List.getElem?_cons_succ, Nat.mul_succ, get_evens s j]

/-- The function of the question. A word with at least two letters is mapped to the rearranged word of its letters in
odd positions, followed by the rearranged word of its letters in even positions. -/
def shuffle {α : Type} (s : List α) : List α :=
  if _h : 1 < s.length then shuffle (odds s) ++ shuffle (evens s) else s
termination_by s.length
decreasing_by
  · rw [length_odds]; omega
  · rw [length_evens]; omega

/-- The letter in position `j` of the rearranged word of length `n` comes from position `index n j`. Positions are
numbered from 0. -/
def index (n j : Nat) : Nat :=
  if _h : 1 < n then
    if j < (n + 1) / 2 then 2 * index ((n + 1) / 2) j else 2 * index (n / 2) (j - (n + 1) / 2) + 1
  else j
termination_by n

theorem length_shuffle {α : Type} (s : List α) : (shuffle s).length = s.length := by
  generalize h : s.length = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    rw [shuffle]
    split
    · rw [List.length_append, ih _ (by rw [length_odds]; omega) _ rfl, ih _ (by rw [length_evens]; omega) _ rfl,
        length_odds, length_evens]
      omega
    · exact h

theorem index_lt {n j : Nat} (h : j < n) : index n j < n := by
  induction n using Nat.strongRecOn generalizing j with
  | _ n ih =>
    rw [index]
    split
    · split
      · have := ih ((n + 1) / 2) (by omega) (j := j) (by omega)
        omega
      · have := ih (n / 2) (by omega) (j := j - (n + 1) / 2) (by omega)
        omega
    · exact h

theorem index_zero (n : Nat) : index n 0 = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [index]
    split
    · rw [ite_eq_left (by omega), ih _ (by omega)]
    · rfl

theorem get_shuffle {α : Type} (s : List α) (j : Nat) (h : j < s.length) : (shuffle s)[j]? = s[index s.length j]? := by
  generalize hn : s.length = n
  induction n using Nat.strongRecOn generalizing s j with
  | _ n ih =>
    rw [shuffle, index, hn]
    split
    · rw [List.getElem?_append, length_shuffle, length_odds, hn]
      split
      · rw [ih ((n + 1) / 2) (by omega) (odds s) j (by rw [length_odds]; omega) (by rw [length_odds, hn]), get_odds]
      · rw [ih (n / 2) (by omega) (evens s) _ (by rw [length_evens]; omega) (by rw [length_evens, hn]), get_evens]
    · rfl

theorem length_iter {α : Type} (t : Nat) (s : List α) : (iter shuffle t s).length = s.length := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [iter, ih, length_shuffle]

theorem get_iter {α : Type} (t : Nat) (s : List α) (j : Nat) (h : j < s.length) :
    (iter shuffle t s)[j]? = s[iter (index s.length) t j]? := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [iter_succ, get_shuffle _ _ (by rw [length_iter]; exact h), length_iter, ih _ (index_lt h)]
    rfl

/-- A word with distinct letters returns after `t` steps if and only if `t` steps of `index` fix all positions. -/
theorem returns {α : Type} {s : List α} (nd : s.Nodup) (t : Nat) :
    iter shuffle t s = s ↔ ∀ j, j < s.length → iter (index s.length) t j = j := by
  have lt : ∀ j, j < s.length → iter (index s.length) t j < s.length := fun j h =>
    List.mem_range.1 (iter_mem (X := List.range s.length)
      (fun x hx => List.mem_range.2 (index_lt (List.mem_range.1 hx))) t j (List.mem_range.2 h))
  constructor
  · intro h j hj
    have e := get_iter t s j hj
    rw [h] at e
    exact nd.eq_of_getElem?_eq (lt j hj) e.symm
  · intro h
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j < s.length
    · rw [get_iter t s j hj, h j hj]
    · rw [List.getElem?_eq_none (by rw [length_iter]; omega), List.getElem?_eq_none (by omega)]

/-- Position 0 is always fixed, so only the other positions matter. -/
theorem returns_pos {α : Type} {s : List α} (nd : s.Nodup) (t : Nat) :
    iter shuffle t s = s ↔ ∀ j, j ≠ 0 → j < s.length → iter (index s.length) t j = j := by
  rw [returns nd]
  refine ⟨fun h j _ hj => h j hj, fun h j hj => ?_⟩
  by_cases c : j = 0
  · subst c
    clear h
    induction t with
    | zero => rfl
    | succ t ih => rw [iter, index_zero, ih]
  · exact h j c hj

/-- If the other positions form one cycle of length `N`, then the word returns for the first time after `N` steps. -/
theorem returns_cycle {α : Type} {s : List α} (nd : s.Nodup) {N : Nat} (h2 : 2 ≤ s.length)
    (h : ∀ j, j ≠ 0 → j < s.length → ∀ t, iter (index s.length) t j = j ↔ N ∣ t) (t : Nat) :
    iter shuffle t s = s ↔ N ∣ t := by
  rw [returns_pos nd]
  exact ⟨fun a => (h 1 (by omega) h2 t).1 (a 1 (by omega) h2), fun a j j0 hj => (h j j0 hj t).2 a⟩

-- the numbers in the question, for lengths from 1 to 14
#guard ((List.range 14).map fun n => (List.range 50).find? fun t =>
  0 < t && iter shuffle t (List.range (n + 1)) == List.range (n + 1)) =
  [1, 1, 2, 2, 3, 4, 2, 2, 8, 9, 12, 28, 8, 42].map some

/-! ## Reversal of the binary digits -/

/-- The number obtained from `x < 2 ^ b` by reversing its `b` binary digits, see `testBit_rev`. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x => if x < 2 ^ b then 2 * rev b x else 2 * rev b (x - 2 ^ b) + 1

theorem testBit_rev (b : Nat) : ∀ x i, x < 2 ^ b → i < b → (rev b x).testBit i = x.testBit (b - 1 - i) := by
  induction b with
  | zero => intro x i _ hi; omega
  | succ b ih =>
    intro x i hx hi
    have p : 2 ^ (b + 1) = 2 * 2 ^ b := Nat.pow_succ'
    rw [rev]
    by_cases c : x < 2 ^ b
    · rw [ite_eq_left c]
      match i with
      | 0 => simp [Nat.testBit_lt_two_pow c]
      | i + 1 =>
        rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide), ih x i c (by omega)]
        congr 1; omega
    · rw [ite_eq_right c]
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ b + y := ⟨x - 2 ^ b, by omega⟩
      rw [Nat.add_sub_cancel_left]
      match i with
      | 0 => simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (show y < 2 ^ b by omega)]
      | i + 1 =>
        rw [Nat.testBit_succ, show (2 * rev b y + 1) / 2 = rev b y by omega, ih y i (by omega) (by omega),
          show b + 1 - 1 - (i + 1) = b - 1 - i by omega, Nat.testBit_two_pow_add_gt (by omega)]

theorem rev_lt (b : Nat) : ∀ x, x < 2 ^ b → rev b x < 2 ^ b := by
  induction b with
  | zero => intro x _; simp [rev]
  | succ b ih =>
    intro x h
    have p : 2 ^ (b + 1) = 2 * 2 ^ b := Nat.pow_succ'
    rw [rev]
    split
    · have := ih x (by assumption); omega
    · have := ih (x - 2 ^ b) (by omega); omega

theorem rev_zero (b : Nat) : rev b 0 = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [rev, ite_eq_left (Nat.pow_pos (by decide)), ih]

theorem rev_last (b : Nat) : rev b (2 ^ b - 1) = 2 ^ b - 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have p : 2 ^ (b + 1) = 2 * 2 ^ b := Nat.pow_succ'
    have : 0 < 2 ^ b := Nat.pow_pos (by decide)
    rw [rev, ite_eq_right (by omega), show 2 ^ (b + 1) - 1 - 2 ^ b = 2 ^ b - 1 by omega, ih]
    omega

theorem rev_low (b : Nat) : ∀ a y, a < 2 → y < 2 ^ b → rev (b + 1) (a + 2 * y) = rev b y + a * 2 ^ b := by
  induction b with
  | zero =>
    intro a y ha hy
    have : y = 0 := by simpa using hy
    subst this
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> decide
  | succ b ih =>
    intro a y ha hy
    have p : 2 ^ (b + 1) = 2 * 2 ^ b := Nat.pow_succ'
    have e : a * 2 ^ (b + 1) = 2 * (a * 2 ^ b) := by rw [p, ← Nat.mul_assoc, Nat.mul_comm a, Nat.mul_assoc]
    rw [rev, e]
    conv => rhs; rw [rev]
    by_cases h : y < 2 ^ b
    · rw [ite_eq_left (by omega), ite_eq_left h, ih a y ha h]; omega
    · rw [ite_eq_right (by omega), ite_eq_right h, show a + 2 * y - 2 ^ (b + 1) = a + 2 * (y - 2 ^ b) by omega,
        ih a (y - 2 ^ b) ha (by omega)]
      omega

/-- The number with lowest digit `a`, highest digit `d` and the middle part `y < M`. -/
abbrev pt (M a y d : Nat) : Nat := a + 2 * y + 2 * M * d

theorem as_pt {M x : Nat} (h : x < 4 * M) : ∃ a y d, a < 2 ∧ y < M ∧ d < 2 ∧ x = pt M a y d := by
  by_cases c : x < 2 * M
  · exact ⟨x % 2, x / 2, 0, by omega, by omega, by omega, by unfold pt; omega⟩
  · exact ⟨(x - 2 * M) % 2, (x - 2 * M) / 2, 1, by omega, by omega, by omega, by unfold pt; omega⟩

theorem pow_two (c : Nat) : 2 ^ (c + 1) = 2 * 2 ^ c ∧ 2 ^ (c + 2) = 4 * 2 ^ c ∧ 0 < 2 ^ c := by
  refine ⟨Nat.pow_succ', ?_, Nat.pow_pos (by decide)⟩
  rw [Nat.pow_succ, Nat.pow_succ]
  omega

theorem rev_pt {c a y d : Nat} (ha : a < 2) (hd : d < 2) (hy : y < 2 ^ c) :
    rev (c + 2) (pt (2 ^ c) a y d) = pt (2 ^ c) d (rev c y) a := by
  have p := pow_two c
  have l := rev_low c a y ha hy
  have ca : a = 0 ∨ a = 1 := by omega
  have cd : d = 0 ∨ d = 1 := by omega
  unfold pt
  rw [rev]
  rcases cd with rfl | rfl
  · rw [ite_eq_left (by omega), show a + 2 * y + 2 * 2 ^ c * 0 = a + 2 * y by omega, l]
    rcases ca with rfl | rfl <;> omega
  · rw [ite_eq_right (by omega), show a + 2 * y + 2 * 2 ^ c * 1 - 2 ^ (c + 1) = a + 2 * y by omega, l]
    rcases ca with rfl | rfl <;> omega

theorem rev_rev (b : Nat) : ∀ x, x < 2 ^ b → rev b (rev b x) = x := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    match b with
    | 0 => intro x h; have : x = 0 := by simpa using h
           subst this; rfl
    | 1 => intro x h; have : x = 0 ∨ x = 1 := by omega
           rcases this with rfl | rfl <;> decide
    | c + 2 =>
      intro x h
      have p := pow_two c
      obtain ⟨a, y, d, ha, hy, hd, rfl⟩ := as_pt (M := 2 ^ c) (x := x) (by omega)
      rw [rev_pt ha hd hy, rev_pt hd ha (rev_lt c y hy), ih c (by omega) y hy]

theorem rev_inj {b x y : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (h : rev b x = rev b y) : x = y := by
  rw [← rev_rev b x hx, h, rev_rev b y hy]

theorem rev_ne_zero {b x : Nat} (hx : x < 2 ^ b) (h : x ≠ 0) : rev b x ≠ 0 := fun e =>
  h (rev_inj hx (by omega) (by rw [e, rev_zero]))

theorem rev_ne_last {b x : Nat} (hx : x < 2 ^ b) (h : x ≠ 2 ^ b - 1) : rev b x ≠ 2 ^ b - 1 := fun e =>
  h (rev_inj hx (by omega) (by rw [e, rev_last]))

/-! ## The entries of the rearranged word -/

theorem split_range (h k : Nat) (f : Nat → Nat) : (List.range (h + k)).map f =
    (List.range h).map f ++ (List.range k).map fun i => f (h + i) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- The sequence of all values of `index n` is the sequence of the reversed numbers without those that are at least
`n`. -/
theorem truncated (b : Nat) : ∀ n, n ≤ 2 ^ b →
    (List.range n).map (index n) = ((List.range (2 ^ b)).map (rev b)).filter (· < n) := by
  have parts : ∀ n, (List.range n).map (index n) = ((List.range ((n + 1) / 2)).map (index ((n + 1) / 2))).map (2 * ·) ++
      ((List.range (n / 2)).map (index (n / 2))).map (2 * · + 1) := by
    intro n
    by_cases h : 1 < n
    · conv => lhs; rw [show List.range n = List.range ((n + 1) / 2 + n / 2) by congr 1; omega, split_range]
      rw [List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun j hj => ?_
        rw [index, dite_eq_left h, ite_eq_left (List.mem_range.1 hj)]
        rfl
      · refine List.map_congr_left fun j hj => ?_
        rw [index, dite_eq_left h, ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rfl
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [index]
  induction b with
  | zero =>
    intro n hn
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [index, rev]
  | succ b ih =>
    intro n hn
    have p : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
    have r : (List.range (2 ^ (b + 1))).map (rev (b + 1)) = ((List.range (2 ^ b)).map (rev b)).map (2 * ·) ++
        ((List.range (2 ^ b)).map (rev b)).map (2 * · + 1) := by
      rw [p, split_range, List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun j hj => ?_
        rw [rev, ite_eq_left (List.mem_range.1 hj)]
        rfl
      · refine List.map_congr_left fun j hj => ?_
        rw [rev, ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rfl
    rw [parts, r, List.filter_append, ih _ (by omega), ih _ (by omega)]
    generalize (List.range (2 ^ b)).map (rev b) = R
    rw [List.filter_map, List.filter_map]
    congr 3 <;> (funext x; simp; omega)

/-- For `n = 2 ^ b` the index is the reversal of the digits. -/
theorem index_pow (b : Nat) : ∀ x, x < 2 ^ b → index (2 ^ b) x = rev b x := by
  induction b with
  | zero =>
    intro x h
    have : x = 0 := by omega
    subst this
    exact index_zero _
  | succ b ih =>
    intro x h
    have p := pow_two b
    rw [index, dite_eq_left (by omega), show (2 ^ (b + 1) + 1) / 2 = 2 ^ b by omega,
      show 2 ^ (b + 1) / 2 = 2 ^ b by omega, rev]
    split
    · rw [ih x (by assumption)]
    · rw [ih _ (by omega)]

/-- For `n = 2 ^ b - 1` only the last number is missing. -/
theorem index_pred (b : Nat) : ∀ x, x < 2 ^ b - 1 → index (2 ^ b - 1) x = rev b x := by
  induction b with
  | zero => intro x h; omega
  | succ b ih =>
    intro x h
    have p := pow_two b
    by_cases b0 : 2 ^ b = 1
    · have : x = 0 := by omega
      subst this
      rw [index_zero, rev_zero]
    · rw [index, dite_eq_left (by omega), show (2 ^ (b + 1) - 1 + 1) / 2 = 2 ^ b by omega,
        show (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 by omega, rev]
      split
      · rw [index_pow b x (by assumption)]
      · rw [ih _ (by omega)]

/-- For `n = 2 ^ b + 1` the number `2 ^ b` is inserted after the first one. -/
theorem index_succ (b : Nat) : ∀ x, x < 2 ^ b →
    index (2 ^ b + 1) (x + 1) = if x = 0 then 2 ^ b else rev b x := by
  induction b with
  | zero =>
    intro x h
    have : x = 0 := by omega
    subst this
    rw [index]
    simp [index]
  | succ b ih =>
    intro x h
    have p := pow_two b
    rw [index, dite_eq_left (by omega), show (2 ^ (b + 1) + 1 + 1) / 2 = 2 ^ b + 1 by omega,
      show (2 ^ (b + 1) + 1) / 2 = 2 ^ b by omega, rev]
    by_cases c : x < 2 ^ b
    · rw [ite_eq_left (by omega), ite_eq_left c, ih x c]
      split <;> omega
    · rw [ite_eq_right (by omega), ite_eq_right c, ite_eq_right (by omega), index_pow b _ (by omega),
        show x + 1 - (2 ^ b + 1) = x - 2 ^ b by omega]

/-- A word of `n ≥ 3` distinct letters does not stay as it is. It returns after two steps if and only if
`n = 2 ^ b` or `n = 2 ^ b - 1` for some `b`. -/
theorem order_two {α : Type} {s : List α} (nd : s.Nodup) (h3 : 3 ≤ s.length) :
    shuffle s ≠ s ∧ (shuffle (shuffle s) = s ↔ ∃ b, s.length = 2 ^ b ∨ s.length + 1 = 2 ^ b) := by
  have one := returns nd 1
  have two := returns nd 2
  generalize s.length = n at h3 one two
  have half : index n ((n + 1) / 2) = 1 := by
    rw [index, dite_eq_left (by omega), ite_eq_right (by omega), Nat.sub_self, index_zero]
  have power : ∀ n, 2 ≤ n → ∃ k, index n 1 = 2 ^ k := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro h
      by_cases c : n = 2
      · subst c
        exact ⟨0, by rw [index, dite_eq_left (by omega), ite_eq_right (by omega), index_zero]⟩
      · obtain ⟨k, hk⟩ := ih ((n + 1) / 2) (by omega) (by omega)
        exact ⟨k + 1, by rw [index, dite_eq_left (by omega), ite_eq_left (by omega), hk, Nat.pow_succ']⟩
  constructor
  · intro e
    have e := one.1 e 1 (by omega)
    change index n 1 = 1 at e
    rw [index, dite_eq_left (by omega), ite_eq_left (by omega)] at e
    omega
  · refine two.trans ⟨fun h => ?_, ?_⟩
    · have e := h ((n + 1) / 2) (by omega)
      change index n (index n ((n + 1) / 2)) = _ at e
      obtain ⟨k, hk⟩ := power n (by omega)
      rw [half, hk] at e
      exact ⟨k + 1, by rw [Nat.pow_succ']; omega⟩
    · rintro ⟨b, rfl | e⟩ j hj
      · change index _ (index _ j) = j
        rw [index_pow b j hj, index_pow b _ (rev_lt b j hj), rev_rev b j hj]
      · obtain rfl : n = 2 ^ b - 1 := by omega
        have l := rev_lt b j (by omega)
        have := rev_ne_last (b := b) (x := j) (by omega) (by omega)
        change index _ (index _ j) = j
        rw [index_pred b j hj, index_pred b _ (by omega), rev_rev b j (by omega)]

/-! ## Reversal followed by adding 1 -/

/-- Reversal of the digits, followed by adding 1 modulo `2 ^ b`. -/
def next (b x : Nat) : Nat := if rev b x + 1 = 2 ^ b then 0 else rev b x + 1

theorem next_lt {b x : Nat} (h : x < 2 ^ b) : next b x < 2 ^ b := by
  have := rev_lt b x h
  unfold next
  split <;> omega

theorem next_inj {b x y : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (h : next b x = next b y) : x = y := by
  refine rev_inj hx hy ?_
  unfold next at h
  split at h <;> split at h <;> omega

theorem next_last (b : Nat) : next b (2 ^ b - 1) = 0 := by
  have : 0 < 2 ^ b := Nat.pow_pos (by decide)
  rw [next, rev_last, ite_eq_left (by omega)]

theorem next_eq {b x : Nat} (hx : x < 2 ^ b) (h : x ≠ 2 ^ b - 1) : next b x = rev b x + 1 := by
  have := rev_ne_last hx h
  rw [next, ite_eq_right (by omega)]

theorem next_zero {b : Nat} (hb : 1 ≤ b) : next b 0 = 1 := by
  have : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
  rw [next_eq (by omega) (by omega), rev_zero]

theorem mem_next (b : Nat) : ∀ x ∈ List.range (2 ^ b), next b x ∈ List.range (2 ^ b) := fun _ h =>
  List.mem_range.2 (next_lt (List.mem_range.1 h))

theorem iter_next_lt {b x : Nat} (hx : x < 2 ^ b) (t : Nat) : iter (next b) t x < 2 ^ b :=
  List.mem_range.1 (iter_mem (mem_next b) t x (List.mem_range.2 hx))

theorem iter_next_inj {b x y : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (t : Nat)
    (h : iter (next b) t x = iter (next b) t y) : x = y :=
  iter_inj (mem_next b) (fun _ hx _ hy => next_inj (List.mem_range.1 hx) (List.mem_range.1 hy)) t x
    (List.mem_range.2 hx) y (List.mem_range.2 hy) h

/-- If all numbers below `2 ^ b` are reached from 0, then `next b` moves them in one cycle. -/
theorem next_period {b : Nat} (h : ∀ x, x < 2 ^ b → Reach (next b) 0 x) (x : Nat) (hx : x < 2 ^ b) (t : Nat) :
    iter (next b) t x = x ↔ 2 ^ b ∣ t := by
  have := one_cycle (a := 0) List.nodup_range (List.mem_range.2 (Nat.pow_pos (by decide))) (mem_next b)
    (fun _ hx _ hy => next_inj (List.mem_range.1 hx) (List.mem_range.1 hy))
    (fun x hx => h x (List.mem_range.1 hx)) x (List.mem_range.2 hx) t
  rwa [List.length_range] at this

/-- The cycle of `next b` through 0, if its length is `p`: the first `p` numbers are different, and `2 ^ b - 1` is the
last one. -/
theorem orbit {b p : Nat} (p0 : 0 < p) (per : ∀ t, iter (next b) t 0 = 0 ↔ p ∣ t) :
    (∀ i j, i < p → j < p → iter (next b) i 0 = iter (next b) j 0 → i = j) ∧
    (∀ k, k + 1 < p → iter (next b) k 0 ≠ 2 ^ b - 1) ∧ iter (next b) (p - 1) 0 = 2 ^ b - 1 ∧
    ∀ y, Reach (next b) 0 y → ∃ k, k < p ∧ iter (next b) k 0 = y := by
  have pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have lt : ∀ i, iter (next b) i 0 < 2 ^ b := iter_next_lt pos
  have same : iter (next b) p 0 = 0 := (per p).2 (Nat.dvd_refl p)
  have key : ∀ i j, i ≤ j → j < p → iter (next b) i 0 = iter (next b) j 0 → i = j := by
    intro i j ij hj e
    rw [show j = (j - i) + i by omega, iter_add] at e
    have d := (per _).1 (iter_next_inj pos (lt _) i e).symm
    apply Classical.byContradiction
    intro
    have := Nat.le_of_dvd (by omega) d
    omega
  have distinct : ∀ i j, i < p → j < p → iter (next b) i 0 = iter (next b) j 0 → i = j := by
    intro i j hi hj e
    rcases Nat.le_total i j with ij | ij
    · exact key i j ij hj e
    · exact (key j i ij hi e.symm).symm
  have last : iter (next b) (p - 1) 0 = 2 ^ b - 1 := by
    refine next_inj (lt _) (by omega) ?_
    rw [next_last, ← iter_succ (next b), Nat.sub_add_cancel p0, same]
  refine ⟨distinct, fun k hk e => ?_, last, ?_⟩
  · have := distinct k (p - 1) (by omega) (by omega) (by rw [e, last])
    omega
  · rintro y ⟨t, rfl⟩
    exact ⟨t % p, Nat.mod_lt _ p0, (iter_mod same t).symm⟩

section step
variable {c y : Nat} (hy : y < 2 ^ c)
include hy

theorem next_low {a : Nat} (ha : a < 2) : next (c + 2) (pt (2 ^ c) a y 0) = pt (2 ^ c) 1 (rev c y) a := by
  have p := pow_two c
  have r := rev_lt c y hy
  have ca : a = 0 ∨ a = 1 := by omega
  rw [next_eq (by unfold pt; omega) (by unfold pt; omega), rev_pt ha (by omega) hy]
  unfold pt
  omega

theorem next_high {a : Nat} (ha : a < 2) (h : y ≠ 2 ^ c - 1) :
    next (c + 2) (pt (2 ^ c) a y 1) = pt (2 ^ c) 0 (next c y) a := by
  have p := pow_two c
  have ca : a = 0 ∨ a = 1 := by omega
  rw [next_eq (by unfold pt; rcases ca with rfl | rfl <;> omega) (by unfold pt; rcases ca with rfl | rfl <;> omega),
    rev_pt ha (by omega) hy, next_eq hy h]
  unfold pt
  omega

end step

theorem next_carry (c : Nat) :
    next (c + 2) (pt (2 ^ c) 0 (2 ^ c - 1) 1) = pt (2 ^ c) 0 0 1 ∧ next (c + 2) (pt (2 ^ c) 1 (2 ^ c - 1) 1) = 0 := by
  have p := pow_two c
  constructor
  · rw [next_eq (by unfold pt; omega) (by unfold pt; omega), rev_pt (by omega) (by omega) (by omega), rev_last]
    unfold pt; omega
  · rw [show pt (2 ^ c) 1 (2 ^ c - 1) 1 = 2 ^ (c + 2) - 1 by unfold pt; omega, next_last]

section four
variable {c y : Nat} (hy : y < 2 ^ c)
include hy

theorem one_step : iter (next (c + 2)) 1 (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 1 (rev c y) 0 := next_low hy (by omega)

theorem two_steps : iter (next (c + 2)) 2 (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 1 y 1 := by
  rw [iter_succ, one_step hy, next_low (rev_lt c y hy) (by omega), rev_rev c y hy]

theorem three_steps (h : y ≠ 2 ^ c - 1) : iter (next (c + 2)) 3 (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 0 (next c y) 1 := by
  rw [iter_succ, two_steps hy, next_high hy (by omega) h]

theorem four_steps (h : y ≠ 2 ^ c - 1) (h' : next c y ≠ 2 ^ c - 1) :
    iter (next (c + 2)) 4 (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 0 (next c (next c y)) 0 := by
  rw [iter_succ, three_steps hy h, next_high (next_lt hy) (by omega) h']

/-- Every four steps the middle part makes two steps, as long as it does not meet `2 ^ c - 1`. -/
theorem walk (k : Nat) (h : ∀ i, i < 2 * k → iter (next c) i y ≠ 2 ^ c - 1) :
    iter (next (c + 2)) (4 * k) (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 0 (iter (next c) (2 * k) y) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := h (2 * k + 1) (by omega)
    rw [iter_succ] at h1
    rw [Nat.mul_succ, iter_add, ih fun i hi => h i (by omega), four_steps (iter_next_lt hy _) (h _ (by omega)) h1,
      ← iter_succ (next c), ← iter_succ (next c)]
    rfl

/-- After `4 * k + r` steps with `0 < r < 4` the number does not have the form `(0, z, 0)`. -/
theorem between {k r : Nat} (h : ∀ i, i < 2 * k → iter (next c) i y ≠ 2 ^ c - 1) (hr : 0 < r) (hr' : r < 4)
    (h3 : r = 3 → iter (next c) (2 * k) y ≠ 2 ^ c - 1) {z : Nat} (hz : z < 2 ^ c) :
    iter (next (c + 2)) (4 * k + r) (pt (2 ^ c) 0 y 0) ≠ pt (2 ^ c) 0 z 0 := by
  have l := iter_next_lt hy (2 * k)
  rw [iter_add, walk hy k h]
  have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl
  · rw [one_step l]; unfold pt; omega
  · rw [two_steps l]; unfold pt; omega
  · rw [three_steps l (h3 rfl)]; unfold pt; omega

/-- The numbers outside the cycle through `2 ^ c - 1`. -/
theorem outside (h : ∀ i, iter (next c) i y ≠ 2 ^ c - 1) (t : Nat) :
    iter (next (c + 2)) t (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 0 y 0 ↔ 4 ∣ t ∧ iter (next c) (t / 2) y = y := by
  by_cases r : t % 4 = 0
  · have e : t = 4 * (t / 4) := by omega
    rw [show t / 2 = 2 * (t / 4) by omega]
    conv => lhs; rw [e, walk hy _ fun i _ => h i]
    constructor
    · intro w
      unfold pt at w
      exact ⟨by omega, by omega⟩
    · intro w
      rw [w.2]
  · constructor
    · intro w
      have := between hy (k := t / 4) (r := t % 4) (fun i _ => h i) (by omega) (by omega) (fun _ => h _) hy
      rw [Nat.div_add_mod] at this
      exact absurd w this
    · intro w
      omega

end four

/-- Every number lies on the path of a number of the form `(0, y, 0)`. -/
theorem cover {c : Nat} (hc : 1 ≤ c) {x : Nat} (hx : x < 2 ^ (c + 2)) :
    ∃ y, y < 2 ^ c ∧ Reach (next (c + 2)) (pt (2 ^ c) 0 y 0) x := by
  have p := pow_two c
  have pos : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  have back : ∀ y, 0 < y → y < 2 ^ c → rev c (y - 1) ≠ 2 ^ c - 1 ∧ next c (rev c (y - 1)) = y := by
    intro y h0 hy
    have n := rev_ne_last (b := c) (x := y - 1) (by omega) (by omega)
    exact ⟨n, by rw [next_eq (rev_lt c _ (by omega)) n, rev_rev c _ (by omega)]; omega⟩
  obtain ⟨a, y, d, ha, hy, hd, rfl⟩ := as_pt (M := 2 ^ c) (x := x) (by omega)
  have ca : a = 0 ∨ a = 1 := by omega
  have cd : d = 0 ∨ d = 1 := by omega
  rcases ca with rfl | rfl <;> rcases cd with rfl | rfl
  · exact ⟨y, hy, Reach.refl _ _⟩
  · by_cases h : y = 0
    · subst h
      obtain ⟨h1, h2⟩ := back (2 ^ c - 1) (by omega) (by omega)
      refine ⟨_, rev_lt c (2 ^ c - 1 - 1) (by omega), 4, ?_⟩
      rw [iter_succ, three_steps (rev_lt c _ (by omega)) h1, h2, (next_carry c).1]
    · obtain ⟨h1, h2⟩ := back y (by omega) hy
      exact ⟨_, rev_lt c (y - 1) (by omega), 3, by rw [three_steps (rev_lt c _ (by omega)) h1, h2]⟩
  · exact ⟨_, rev_lt c y hy, 1, by rw [one_step (rev_lt c y hy), rev_rev c y hy]⟩
  · exact ⟨y, hy, 2, two_steps hy⟩

/-- Two more digits: one cycle for `c` digits gives one cycle for `c + 2` digits if `c ≥ 1`. -/
theorem reach_two {c : Nat} (hc : 1 ≤ c) (ih : ∀ y, y < 2 ^ c → Reach (next c) 0 y) :
    ∀ x, x < 2 ^ (c + 2) → Reach (next (c + 2)) 0 x := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ c = 2 * K := ⟨2 ^ (c - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  have pos : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  have lt : ∀ i, iter (next c) i 0 < 2 ^ c := iter_next_lt (by omega)
  obtain ⟨-, notlast, last, all⟩ := orbit (by omega) (next_period ih 0 (by omega))
  -- from 0 to the numbers `(0, y, 0)` where `y` has an even place in the cycle for `c` digits
  have even : ∀ k, k < K → Reach (next (c + 2)) 0 (pt (2 ^ c) 0 (iter (next c) (2 * k) 0) 0) := fun k hk =>
    ⟨4 * k, walk (y := 0) (by omega) k fun i hi => notlast i (by omega)⟩
  -- and then to those where it has an odd place
  have one : Reach (next (c + 2)) 0 (pt (2 ^ c) 0 1 0) := by
    have n := notlast (2 * (K - 1)) (by omega)
    have h := (even (K - 1) (by omega)).trans ⟨3, three_steps (lt _) n⟩
    rw [← iter_succ (next c), show 2 * (K - 1) + 1 = 2 ^ c - 1 by omega, last] at h
    refine (h.step (next_carry c).1).step ?_
    rw [next_high (by omega) (by omega) (by omega), next_zero hc]
  have shift : ∀ i, iter (next c) i 1 = iter (next c) (i + 1) 0 := by
    intro i
    rw [Nat.add_comm, iter_add]
    show _ = iter (next c) i (next c 0)
    rw [next_zero hc]
  have odd : ∀ k, k < K → Reach (next (c + 2)) 0 (pt (2 ^ c) 0 (iter (next c) (2 * k + 1) 0) 0) := by
    intro k hk
    refine one.trans ⟨4 * k, ?_⟩
    rw [walk pos k fun i hi => by rw [shift]; exact notlast _ (by omega), shift]
  intro x hx
  obtain ⟨y, hy, r⟩ := cover hc hx
  obtain ⟨i, hi, rfl⟩ := all y (ih y hy)
  refine Reach.trans ?_ r
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have := even (i / 2) (by omega)
    rwa [show 2 * (i / 2) = i by omega] at this
  · have := odd (i / 2) (by omega)
    rwa [show 2 * (i / 2) + 1 = i by omega] at this

theorem next_reach {b : Nat} (hb : b % 2 = 1) : ∀ x, x < 2 ^ b → Reach (next b) 0 x := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    match b with
    | 0 => omega
    | 1 =>
      intro x h
      have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl
      · exact Reach.refl _ _
      · exact ⟨1, by decide⟩
    | c + 2 => exact reach_two (by omega) (ih c (by omega) (by omega))

/-! ## Length `2 ^ b + 1` -/

/-- The number `x < 2 ^ b` stands for a position different from 0. -/
def place (b x : Nat) : Nat := if x = 0 then 2 ^ b else x

theorem place_inj {b : Nat} : ∀ x ∈ List.range (2 ^ b), ∀ y ∈ List.range (2 ^ b), place b x = place b y → x = y := by
  intro x hx y hy h
  have hx := List.mem_range.1 hx
  have hy := List.mem_range.1 hy
  unfold place at h
  split at h <;> split at h <;> omega

theorem places {b j : Nat} (j0 : j ≠ 0) (hj : j < 2 ^ b + 1) : ∃ x ∈ List.range (2 ^ b), place b x = j := by
  by_cases c : j = 2 ^ b
  · exact ⟨0, List.mem_range.2 (by omega), by rw [place, ite_eq_left rfl, c]⟩
  · exact ⟨j, List.mem_range.2 (by omega), by rw [place, ite_eq_right j0]⟩

/-- For `n = 2 ^ b + 1` the index undoes `next b`. -/
theorem index_next (b : Nat) : ∀ x ∈ List.range (2 ^ b), index (2 ^ b + 1) (place b (next b x)) = place b x := by
  intro x hx
  have hx := List.mem_range.1 hx
  have l := rev_lt b x hx
  have e : place b (next b x) = rev b x + 1 := by
    unfold place next
    by_cases c : rev b x + 1 = 2 ^ b
    · rw [ite_eq_left c, ite_eq_left rfl, c]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  rw [e, index_succ b _ l, rev_rev b x hx, place]
  by_cases c : x = 0
  · rw [c, rev_zero]
  · rw [ite_eq_right c, ite_eq_right (rev_ne_zero hx c)]

/-- For odd `b` and `n = 2 ^ b + 1` the positions different from 0 form one cycle. -/
theorem cycle_plus_one {b : Nat} (hb : b % 2 = 1) (j : Nat) (j0 : j ≠ 0) (hj : j < 2 ^ b + 1) (t : Nat) :
    iter (index (2 ^ b + 1)) t j = j ↔ 2 ^ b ∣ t := by
  obtain ⟨x, hx, rfl⟩ := places j0 hj
  have := undo_cycle (a := 0) List.nodup_range (List.mem_range.2 (Nat.pow_pos (by decide))) (mem_next b) (index_next b)
    place_inj (fun x hx => next_reach hb x (List.mem_range.1 hx)) x hx t
  rwa [List.length_range] at this

/-- For odd `b` a word of `n = 2 ^ b + 1` distinct letters returns for the first time after `n - 1` steps. -/
theorem order_plus_one {α : Type} {s : List α} (nd : s.Nodup) {b : Nat} (hb : b % 2 = 1) (hs : s.length = 2 ^ b + 1)
    (t : Nat) : iter shuffle t s = s ↔ 2 ^ b ∣ t := by
  have p := pow_two b
  exact returns_cycle nd (by omega) (by rw [hs]; exact cycle_plus_one hb) t

/-- For every `b` the word of `2 ^ b + 1` letters returns after `t` steps if and only if `t` steps of `next b` fix all
numbers below `2 ^ b`. -/
theorem returns_next {α : Type} {s : List α} (nd : s.Nodup) {b : Nat} (hs : s.length = 2 ^ b + 1) (t : Nat) :
    iter shuffle t s = s ↔ ∀ x, x < 2 ^ b → iter (next b) t x = x := by
  have := undo_fixes (mem_next b) (index_next b) place_inj t
  rw [returns_pos nd, hs]
  constructor
  · intro h x hx
    refine this.1 (fun x hx => h _ ?_ ?_) x (List.mem_range.2 hx) <;>
      (have := List.mem_range.1 hx; unfold place; split <;> omega)
  · intro h j j0 hj
    obtain ⟨x, hx, rfl⟩ := places j0 hj
    exact this.2 (fun x hx => h x (List.mem_range.1 hx)) x hx

/-! ## Length `2 ^ b + 1` for even `b` -/

/-- The step from `c` to `c + 2` digits. Let the cycle through 0 for `c` digits have the odd length `2 * h + 1`, and
let `z` lie outside. Then the cycle through 0 for `c + 2` digits has length `4 * h + 3`, the number 2 lies outside, and
`t` steps fix all numbers outside if and only if `4 * h + 1` and `4` divide `t` and `t / 2` steps fix all numbers
outside for `c` digits. -/
theorem even_step {c h z : Nat} (hc : 1 ≤ c) (hh : 1 ≤ h) (per : ∀ t, iter (next c) t 0 = 0 ↔ 2 * h + 1 ∣ t)
    (hz : z < 2 ^ c) (out : ¬ Reach (next c) 0 z) :
    (∀ t, iter (next (c + 2)) t 0 = 0 ↔ 4 * h + 3 ∣ t) ∧ ¬ Reach (next (c + 2)) 0 2 ∧
    ∀ t, (∀ x, x < 2 ^ (c + 2) → ¬ Reach (next (c + 2)) 0 x → iter (next (c + 2)) t x = x) ↔
      4 * h + 1 ∣ t ∧ 4 ∣ t ∧ ∀ y, y < 2 ^ c → ¬ Reach (next c) 0 y → iter (next c) (t / 2) y = y := by
  have p := pow_two c
  have pos : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  have lt : ∀ i, iter (next c) i 0 < 2 ^ c := iter_next_lt (by omega)
  obtain ⟨distinct, notlast, last, all⟩ := orbit (by omega) per
  rw [Nat.add_sub_cancel] at last
  have same : iter (next c) (2 * h + 1) 0 = 0 := (per _).2 (Nat.dvd_refl _)
  have shift : ∀ i, iter (next c) i 1 = iter (next c) (i + 1) 0 := by
    intro i
    rw [Nat.add_comm, iter_add]
    show _ = iter (next c) i (next c 0)
    rw [next_zero hc]
  -- the first cycle for `c + 2` digits
  have w0 : ∀ k, k ≤ h → iter (next (c + 2)) (4 * k) 0 = pt (2 ^ c) 0 (iter (next c) (2 * k) 0) 0 := fun k hk =>
    walk (by omega) k fun i hi => notlast i (by omega)
  have e0 : iter (next (c + 2)) (4 * h + 3) 0 = 0 := by
    rw [iter_add, w0 h (Nat.le_refl _), last, iter_succ, two_steps (by omega), (next_carry c).2]
  have form : ∀ t y, t < 4 * h + 3 → y < 2 ^ c → iter (next (c + 2)) t 0 = pt (2 ^ c) 0 y 0 →
      ∃ k, k ≤ h ∧ t = 4 * k ∧ y = iter (next c) (2 * k) 0 := by
    intro t y ht hy e
    by_cases r : t % 4 = 0
    · refine ⟨t / 4, by omega, by omega, ?_⟩
      rw [show t = 4 * (t / 4) by omega, w0 _ (by omega)] at e
      unfold pt at e
      omega
    · have := between (c := c) (y := 0) (by omega) (k := t / 4) (r := t % 4) (fun i hi => notlast i (by omega))
        (by omega) (by omega) (fun _ => notlast _ (by omega)) hy
      rw [Nat.div_add_mod] at this
      exact absurd e this
  have per0 : ∀ t, iter (next (c + 2)) t 0 = 0 ↔ 4 * h + 3 ∣ t := by
    refine period (by omega) e0 ?_
    intro t t0 ht e
    obtain ⟨k, hk, rfl, e'⟩ := form t 0 ht (by omega) e
    have := distinct 0 (2 * k) (by omega) (by omega) e'
    omega
  have on : ∀ y, y < 2 ^ c → Reach (next (c + 2)) 0 (pt (2 ^ c) 0 y 0) → ∃ k, k ≤ h ∧ y = iter (next c) (2 * k) 0 := by
    rintro y hy ⟨t, e⟩
    rw [iter_mod e0] at e
    obtain ⟨k, hk, _, e'⟩ := form _ y (Nat.mod_lt _ (by omega)) hy e
    exact ⟨k, hk, e'⟩
  -- the second cycle
  have two : pt (2 ^ c) 0 1 0 = 2 := by unfold pt; omega
  have w1 : ∀ k, k < h → iter (next (c + 2)) (4 * k) 2 = pt (2 ^ c) 0 (iter (next c) (2 * k + 1) 0) 0 := by
    intro k hk
    have := walk (c := c) (y := 1) pos k fun i hi => by rw [shift]; exact notlast _ (by omega)
    rwa [two, shift] at this
  have e1 : iter (next (c + 2)) (4 * h) 2 = pt (2 ^ c) 0 0 1 := by
    have n := notlast (2 * (h - 1) + 1) (by omega)
    rw [show 4 * h = 4 * (h - 1) + 4 by omega, iter_add, w1 (h - 1) (by omega), iter_succ, three_steps (lt _) n,
      ← iter_succ (next c), show 2 * (h - 1) + 1 + 1 = 2 * h by omega, last, (next_carry c).1]
  have e2 : iter (next (c + 2)) (4 * h + 1) 2 = 2 := by
    rw [iter_succ, e1, next_high (by omega) (by omega) (by omega), next_zero hc, two]
  have per1 : ∀ t, iter (next (c + 2)) t 2 = 2 ↔ 4 * h + 1 ∣ t := by
    refine period (by omega) e2 ?_
    intro t t0 ht e
    by_cases r : t % 4 = 0
    · by_cases k : t / 4 = h
      · rw [show t = 4 * h by omega, e1] at e
        unfold pt at e
        omega
      · rw [show t = 4 * (t / 4) by omega, w1 _ (by omega)] at e
        have := distinct (2 * (t / 4) + 1) 1 (by omega) (by omega) (by
          rw [← shift 0]
          show _ = 1
          unfold pt at e
          omega)
        omega
    · have := between (c := c) (y := 1) pos (k := t / 4) (r := t % 4)
        (fun i hi => by rw [shift]; exact notlast _ (by omega)) (by omega) (by omega)
        (fun _ => by rw [shift]; exact notlast _ (by omega)) pos
      rw [Nat.div_add_mod, two] at this
      exact absurd e this
  have out2 : ¬ Reach (next (c + 2)) 0 2 := by
    intro r
    obtain ⟨k, hk, e⟩ := on 1 pos (by rw [two]; exact r)
    have := distinct 1 (2 * k) (by omega) (by omega) (by rw [← shift 0]; exact e)
    omega
  -- the other cycles
  have free : ∀ y, y < 2 ^ c → ¬ Reach (next c) 0 y → ∀ i, iter (next c) i y ≠ 2 ^ c - 1 := by
    intro y hy no i e
    have big : i + 1 ≤ (2 * h + 1) * (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
    refine no ⟨(2 * h + 1) * (i + 1) + 2 * h - i, iter_next_inj (lt _) hy i ?_⟩
    rw [← iter_add, e, ← last, Nat.sub_add_cancel (by omega), iter_add, iter_mul same]
  refine ⟨per0, out2, fun t => ⟨fun a => ?_, fun a x hx no => ?_⟩⟩
  · have use : ∀ y, y < 2 ^ c → ¬ Reach (next c) 0 y → 4 ∣ t ∧ iter (next c) (t / 2) y = y := by
      intro y hy no
      refine (outside hy (free y hy no) t).1 (a _ (by unfold pt; omega) ?_)
      intro r
      obtain ⟨k, _, e⟩ := on y hy r
      exact no ⟨_, e.symm⟩
    exact ⟨(per1 t).1 (a 2 (by omega) out2), (use z hz out).1, fun y hy no => (use y hy no).2⟩
  · obtain ⟨y, hy, i, rfl⟩ := cover hc hx
    rw [← iter_add, Nat.add_comm i t, iter_add]
    refine congrArg _ ?_
    by_cases r : Reach (next c) 0 y
    · obtain ⟨j, hj, rfl⟩ := all y r
      by_cases q : j % 2 = 0
      · refine absurd (Reach.trans ⟨4 * (j / 2), ?_⟩ ⟨i, rfl⟩) no
        rw [w0 _ (by omega), show 2 * (j / 2) = j by omega]
      · have := w1 (j / 2) (by omega)
        rw [show 2 * (j / 2) + 1 = j by omega] at this
        rw [← this, ← iter_add, Nat.add_comm _ t, iter_add, (per1 t).2 a.1]
    · exact (outside hy (free y hy r) t).2 ⟨a.2.1, a.2.2 y hy r⟩

theorem odd_coprime_two {q : Nat} (h : q % 2 = 1) : Nat.Coprime 2 q := by
  rw [Nat.Coprime, Nat.gcd_rec, h, Nat.gcd_one_left]

theorem odd_dvd_half {q t : Nat} (h : q % 2 = 1) (e : 2 ∣ t) : q ∣ t / 2 ↔ q ∣ t := by
  have e' := Nat.mul_div_cancel' e
  constructor
  · intro d
    rw [← e']
    exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
  · intro d
    rw [← e'] at d
    exact (odd_coprime_two h).symm.dvd_of_dvd_mul_left d

theorem odd_pow_sub : ∀ j, 3 ≤ j → (2 ^ j - 3) % 2 = 1
  | j + 1, h => by
    have := pow_two j
    have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- The cycles of `next b` for `b = 2 * m`: the length of the cycle through 0, and the numbers of steps that fix all
numbers outside this cycle. -/
theorem even_cycles (m : Nat) (hm : 1 ≤ m) :
    (∀ t, iter (next (2 * m)) t 0 = 0 ↔ 2 ^ (m + 1) - 1 ∣ t) ∧ ¬ Reach (next (2 * m)) 0 2 ∧
    (2 ≤ m → ∀ t, (∀ x, x < 2 ^ (2 * m) → ¬ Reach (next (2 * m)) 0 x → iter (next (2 * m)) t x = x) ↔
      2 ^ m ∣ t ∧ ∀ j, 3 ≤ j → j ≤ m + 1 → 2 ^ j - 3 ∣ t) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases m0 : m = 0
    · subst m0
      refine ⟨period (by decide) (by decide) ?_, ?_, by omega⟩
      · intro t t0 ht
        have : t = 1 ∨ t = 2 := by omega
        rcases this with rfl | rfl <;> decide
      · rintro ⟨t, e⟩
        rw [iter_mod (p := 3) (by decide)] at e
        have m := Nat.mod_lt t (show 0 < 3 by decide)
        generalize t % 3 = r at m e
        have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> revert e <;> decide
    · obtain ⟨per, out, rest⟩ := ih (by omega)
      have p := pow_two m
      have p' : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := Nat.pow_succ'
      have big : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
      have large : 2 < 2 ^ (2 * m) :=
        Nat.lt_of_lt_of_le (show 2 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      have step := even_step (c := 2 * m) (h := 2 ^ m - 1) (z := 2) (by omega) (by omega)
        (by rw [show 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 by omega]; exact per) large out
      rw [show 4 * (2 ^ m - 1) + 3 = 2 ^ (m + 1 + 1) - 1 by omega,
        show 4 * (2 ^ m - 1) + 1 = 2 ^ (m + 1 + 1) - 3 by omega] at step
      refine ⟨step.1, step.2.1, fun _ t => (step.2.2 t).trans ?_⟩
      have half : 4 ∣ t → (2 ^ m ∣ t / 2 ↔ 2 ^ (m + 1) ∣ t) := by
        intro h
        conv => rhs; rw [show t = 2 * (t / 2) by omega, Nat.pow_succ']
        exact (Nat.mul_dvd_mul_iff_left (by decide)).symm
      by_cases m1 : m = 1
      · subst m1
        constructor
        · intro h
          refine ⟨h.2.1, fun j h3 h4 => ?_⟩
          have : j = 3 := by omega
          subst this
          exact h.1
        · intro h
          refine ⟨h.2 3 (by omega) (by omega), h.1, fun y hy no => ?_⟩
          have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact absurd ⟨0, rfl⟩ no
          · exact absurd ⟨1, by decide⟩ no
          · have := iter_mul (f := next (2 * 1)) (p := 1) (a := 2) (by decide) (t / 2)
            rwa [Nat.one_mul] at this
          · exact absurd ⟨2, by decide⟩ no
      · rw [rest (by omega) (t / 2)]
        constructor
        · intro ⟨h1, h2, h3, h4⟩
          refine ⟨(half h2).1 h3, fun j a b => ?_⟩
          by_cases e : j = m + 1 + 1
          · subst e; exact h1
          · exact (odd_dvd_half (odd_pow_sub j a) (by omega)).1 (h4 j a (by omega))
        · intro ⟨h1, h2⟩
          have four : 4 ∣ t := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ m + 1 by omega)) h1
          exact ⟨h2 _ (by omega) (Nat.le_refl _), four, (half four).2 h1, fun j a b =>
            (odd_dvd_half (odd_pow_sub j a) (by omega)).2 (h2 j a (by omega))⟩

/-- `2 ^ m` times the least common multiple of `2 ^ (m + 1) - 1` and all `2 ^ j - 3` with `3 ≤ j ≤ m + 1`. -/
def order (m : Nat) : Nat :=
  2 ^ m * (List.range' 3 (m - 1)).foldr (fun j a => Nat.lcm (2 ^ j - 3) a) (2 ^ (m + 1) - 1)

theorem odd_lcm {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : Nat.lcm a b % 2 = 1 := by
  apply Classical.byContradiction
  intro h
  have e : 2 ∣ Nat.lcm a b := by omega
  have h1 := (odd_dvd_half ha e).2 (Nat.dvd_lcm_left a b)
  have h2 := (odd_dvd_half hb e).2 (Nat.dvd_lcm_right a b)
  have pos : 0 < Nat.lcm a b := Nat.lcm_pos (by omega) (by omega)
  have := Nat.le_of_dvd (by omega) (Nat.lcm_dvd h1 h2)
  omega

theorem order_dvd {m : Nat} (hm : 2 ≤ m) (t : Nat) : order m ∣ t ↔
    2 ^ m ∣ t ∧ 2 ^ (m + 1) - 1 ∣ t ∧ ∀ j, 3 ≤ j → j ≤ m + 1 → 2 ^ j - 3 ∣ t := by
  have key : ∀ l : List Nat, (∀ j ∈ l, 3 ≤ j) →
      l.foldr (fun j a => Nat.lcm (2 ^ j - 3) a) (2 ^ (m + 1) - 1) % 2 = 1 ∧
      (l.foldr (fun j a => Nat.lcm (2 ^ j - 3) a) (2 ^ (m + 1) - 1) ∣ t ↔
        2 ^ (m + 1) - 1 ∣ t ∧ ∀ j ∈ l, 2 ^ j - 3 ∣ t) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := pow_two m
      exact ⟨by simp only [List.foldr_nil]; omega, by simp⟩
    | cons j l ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
      refine ⟨odd_lcm (odd_pow_sub j (h j List.mem_cons_self)) h1, ?_⟩
      rw [List.foldr_cons, Nat.lcm_dvd_iff, h2]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have mem : ∀ j, j ∈ List.range' 3 (m - 1) ↔ 3 ≤ j ∧ j ≤ m + 1 := by
    intro j
    rw [List.mem_range'_1]
    omega
  obtain ⟨odd, split⟩ := key (List.range' 3 (m - 1)) fun j hj => ((mem j).1 hj).1
  constructor
  · intro h
    have h1 := split.1 (Nat.dvd_trans (Nat.dvd_mul_left _ _) h)
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) h, h1.1, fun j a b => h1.2 j ((mem j).2 ⟨a, b⟩)⟩
  · intro h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((odd_coprime_two odd).pow_left m) h.1
      (split.2 ⟨h.2.1, fun j hj => h.2.2 j ((mem j).1 hj).1 ((mem j).1 hj).2⟩)

/-- For `m ≥ 2` a word of `2 ^ (2 * m) + 1` distinct letters returns for the first time after `order m` steps. -/
theorem order_plus_one_even {α : Type} {s : List α} (nd : s.Nodup) {m : Nat} (hm : 2 ≤ m)
    (hs : s.length = 2 ^ (2 * m) + 1) (t : Nat) : iter shuffle t s = s ↔ order m ∣ t := by
  obtain ⟨per, -, rest⟩ := even_cycles m (by omega)
  have rest := rest hm t
  rw [returns_next nd hs, order_dvd hm]
  constructor
  · intro h
    have h2 := rest.1 fun x hx _ => h x hx
    exact ⟨h2.1, (per t).1 (h 0 (Nat.pow_pos (by decide))), h2.2⟩
  · intro ⟨h1, h2, h3⟩ x hx
    by_cases r : Reach (next (2 * m)) 0 x
    · obtain ⟨i, rfl⟩ := r
      rw [← iter_add, Nat.add_comm i t, iter_add, (per t).2 h2]
    · exact rest.2 ⟨h1, h3⟩ x hx r

example : order 2 = 140 ∧ order 3 = 1560 ∧ order 4 = 934960 := by decide

/-! ## Length `2 ^ b - 2` -/

theorem index_minus (b x : Nat) (hb : 2 ≤ b) (h : x < 2 ^ b - 2) :
    index (2 ^ b - 2) x = rev b (if x + 1 < 2 ^ (b - 1) then x else x + 1) := by
  match b with
  | b + 1 =>
    have p := pow_two b
    rw [Nat.add_sub_cancel, index]
    by_cases b1 : b = 1
    · subst b1
      have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl <;> simp [index_zero, rev]
    · have : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      rw [dite_eq_left (by omega), show (2 ^ (b + 1) - 2 + 1) / 2 = 2 ^ b - 1 by omega,
        show (2 ^ (b + 1) - 2) / 2 = 2 ^ b - 1 by omega, rev]
      by_cases c : x + 1 < 2 ^ b
      · rw [ite_eq_left (by omega), ite_eq_left c, ite_eq_left (by omega), index_pred b x (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right c, ite_eq_right (by omega), index_pred b _ (by omega),
          show x - (2 ^ b - 1) = x + 1 - 2 ^ b by omega]

theorem minus_low {c a y : Nat} (hy : y < 2 ^ c) (ha : a < 2) (h : a = 0 ∨ y ≠ 2 ^ c - 1) :
    index (2 ^ (c + 2) - 2) (pt (2 ^ c) a y 0) = pt (2 ^ c) 0 (rev c y) a := by
  have p := pow_two c
  rw [index_minus _ _ (by omega) (by unfold pt; omega), show c + 2 - 1 = c + 1 by omega,
    ite_eq_left (by unfold pt; omega), rev_pt ha (by omega) hy]

section minus
variable {c y : Nat} (hy : y < 2 ^ c) (h : y ≠ 2 ^ c - 1)
include hy h

theorem minus_even : index (2 ^ (c + 2) - 2) (pt (2 ^ c) 0 y 1) = pt (2 ^ c) 1 (rev c y) 1 := by
  have p := pow_two c
  rw [index_minus _ _ (by omega) (by unfold pt; omega), show c + 2 - 1 = c + 1 by omega,
    ite_eq_right (by unfold pt; omega), show pt (2 ^ c) 0 y 1 + 1 = pt (2 ^ c) 1 y 1 by unfold pt; omega,
    rev_pt (by omega) (by omega) hy]

theorem minus_odd : index (2 ^ (c + 2) - 2) (pt (2 ^ c) 1 y 1) = pt (2 ^ c) 1 (rev c (y + 1)) 0 := by
  have p := pow_two c
  rw [index_minus _ _ (by omega) (by unfold pt; omega), show c + 2 - 1 = c + 1 by omega,
    ite_eq_right (by unfold pt; omega), show pt (2 ^ c) 1 y 1 + 1 = pt (2 ^ c) 0 (y + 1) 1 by unfold pt; omega,
    rev_pt (by omega) (by omega) (by omega)]

end minus

theorem minus_carry {c : Nat} (hc : 1 ≤ c) : index (2 ^ (c + 2) - 2) (pt (2 ^ c) 1 (2 ^ c - 1) 0) = 1 := by
  have p := pow_two c
  have : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  rw [index_minus _ _ (by omega) (by unfold pt; omega), show c + 2 - 1 = c + 1 by omega,
    ite_eq_right (by unfold pt; omega), show pt (2 ^ c) 1 (2 ^ c - 1) 0 + 1 = pt (2 ^ c) 0 0 1 by unfold pt; omega,
    rev_pt (by omega) (by omega) (by omega), rev_zero]
  rfl

/-- For odd `b ≥ 3` a word of `n = 2 ^ b - 2` distinct letters returns for the first time after
`3 * 2 ^ (b - 2) - 2` steps. -/
theorem order_minus_two {α : Type} {s : List α} (nd : s.Nodup) {b : Nat} (hb : b % 2 = 1) (h3 : 3 ≤ b)
    (hs : s.length = 2 ^ b - 2) (t : Nat) : iter shuffle t s = s ↔ 3 * 2 ^ (b - 2) - 2 ∣ t := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  rw [returns nd, hs, Nat.add_sub_cancel]
  have pos : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  have p := pow_two c
  have ev : 2 ∣ 2 ^ c := Nat.dvd_trans (by decide) (Nat.pow_dvd_pow 2 (show 1 ≤ c by omega))
  have reach := next_reach (b := c) (by omega)
  obtain ⟨distinct, notlast, last, all⟩ := orbit (by omega) (next_period reach 0 (by omega))
  have lt : ∀ i, iter (next c) i 0 < 2 ^ c := iter_next_lt (by omega)
  -- the positions that are reached from 1
  have three : ∀ k, k < 2 ^ c →
      iter (index (2 ^ (c + 2) - 2)) (3 * k) 1 = pt (2 ^ c) 1 (rev c (iter (next c) k 0)) 0 := by
    intro k
    induction k with
    | zero => intro _; show 1 = pt (2 ^ c) 1 (rev c 0) 0; rw [rev_zero]; rfl
    | succ k ih =>
      intro h
      have l := notlast k h
      have r := rev_ne_last (lt k) l
      rw [Nat.mul_succ, iter_add, ih (by omega)]
      show index _ (index _ (index _ _)) = _
      rw [minus_low (rev_lt c _ (lt k)) (by omega) (.inr r), rev_rev c _ (lt k), minus_even (lt k) l,
        minus_odd (rev_lt c _ (lt k)) r, ← next_eq (lt k) l, ← iter_succ (next c)]
  have one : ∀ k, k + 1 < 2 ^ c →
      iter (index (2 ^ (c + 2) - 2)) (3 * k + 1) 1 = pt (2 ^ c) 0 (iter (next c) k 0) 1 := by
    intro k h
    rw [iter_succ, three k (by omega),
      minus_low (rev_lt c _ (lt k)) (by omega) (.inr (rev_ne_last (lt k) (notlast k h))), rev_rev c _ (lt k)]
  have two : ∀ k, k + 1 < 2 ^ c →
      iter (index (2 ^ (c + 2) - 2)) (3 * k + 2) 1 = pt (2 ^ c) 1 (rev c (iter (next c) k 0)) 1 := by
    intro k h
    rw [iter_succ _ (3 * k + 1), one k h, minus_even (lt k) (notlast k h)]
  have per1 : iter (index (2 ^ (c + 2) - 2)) t 1 = 1 ↔ 3 * 2 ^ c - 2 ∣ t := by
    refine period (by omega) ?_ ?_ t
    · rw [show 3 * 2 ^ c - 2 = 3 * (2 ^ c - 1) + 1 by omega, iter_succ, three _ (by omega), last, rev_last,
        minus_carry (by omega)]
    · intro t t0 ht e
      have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases this with r | r | r
      · rw [show t = 3 * (t / 3) by omega, three _ (by omega)] at e
        have := distinct (t / 3) 0 (by omega) (by omega)
          (rev_inj (lt _) (lt _) (by show _ = rev c 0; rw [rev_zero]; unfold pt at e; omega))
        omega
      · rw [show t = 3 * (t / 3) + 1 by omega, one _ (by omega)] at e
        unfold pt at e
        omega
      · rw [show t = 3 * (t / 3) + 2 by omega, two _ (by omega)] at e
        unfold pt at e
        omega
  constructor
  · intro h
    exact per1.1 (h 1 (by omega))
  · intro h x hx
    have on : ∀ i, iter (index (2 ^ (c + 2) - 2)) t (iter (index (2 ^ (c + 2) - 2)) i 1) =
        iter (index (2 ^ (c + 2) - 2)) i 1 := by
      intro i
      rw [← iter_add, Nat.add_comm i t, iter_add, per1.2 h]
    have small : ∀ k, k < 2 ^ c → iter (next c) k 0 ≠ 2 ^ c - 1 → k + 1 < 2 ^ c := by
      intro k hk h
      by_cases e : k = 2 ^ c - 1
      · subst e; exact absurd last h
      · omega
    obtain ⟨a, y, d, ha, hy, hd, rfl⟩ := as_pt (M := 2 ^ c) (x := x) (by omega)
    obtain ⟨k, hk, e⟩ := all y (reach y hy)
    obtain ⟨k', hk', e'⟩ := all (rev c y) (reach _ (rev_lt c y hy))
    have ca : a = 0 ∨ a = 1 := by omega
    have cd : d = 0 ∨ d = 1 := by omega
    rcases ca with rfl | rfl <;> rcases cd with rfl | rfl
    · -- these positions are exchanged in pairs
      have sq : iter (index (2 ^ (c + 2) - 2)) 2 (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 0 y 0 := by
        show index _ (index _ _) = _
        rw [minus_low hy (by omega) (.inl rfl), minus_low (rev_lt c y hy) (by omega) (.inl rfl), rev_rev c y hy]
      have : 2 ∣ t := Nat.dvd_trans (by omega) h
      rw [show t = 2 * (t / 2) by omega, iter_mul sq]
    · have := one k (small k hk (by rw [e]; unfold pt at hx; omega))
      rw [← e, ← this, on]
    · have := three k' hk'
      rw [e', rev_rev c y hy] at this
      rw [← this, on]
    · have := two k' (small k' hk' (by rw [e']; exact rev_ne_last hy (by unfold pt at hx; omega)))
      rw [e', rev_rev c y hy] at this
      rw [← this, on]

/-! ## Length `2 ^ b + 2` -/

/-- For `n = 2 ^ b + 2` the number `2 ^ b` is inserted after the first one, and `2 ^ b + 1` in the second half. -/
theorem index_plus_two {b x : Nat} (hx : x < 2 ^ (b + 1)) :
    index (2 ^ (b + 1) + 2) (if x ≤ 2 ^ b then x + 1 else x + 2) = if x = 0 then 2 ^ (b + 1) else rev (b + 1) x := by
  have p := pow_two b
  rw [index, dite_eq_left (by omega), show (2 ^ (b + 1) + 2 + 1) / 2 = 2 ^ b + 1 by omega,
    show (2 ^ (b + 1) + 2) / 2 = 2 ^ b + 1 by omega, rev]
  by_cases c : x < 2 ^ b
  · rw [ite_eq_left (show x ≤ 2 ^ b by omega), ite_eq_left (by omega), ite_eq_left c, index_succ b x c]
    split <;> omega
  · by_cases e : x = 2 ^ b
    · subst e
      rw [ite_eq_left (Nat.le_refl _), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.sub_self, Nat.sub_self, index_zero, rev_zero]
    · rw [ite_eq_right (show ¬ x ≤ 2 ^ b by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right c, show x + 2 - (2 ^ b + 1) = x - 2 ^ b + 1 by omega, index_succ b _ (by omega),
        ite_eq_right (by omega)]

theorem index_plus_two_last (b : Nat) : index (2 ^ (b + 1) + 2) (2 ^ b + 2) = 2 ^ (b + 1) + 1 := by
  have p := pow_two b
  rw [index, dite_eq_left (by omega), show (2 ^ (b + 1) + 2 + 1) / 2 = 2 ^ b + 1 by omega,
    show (2 ^ (b + 1) + 2) / 2 = 2 ^ b + 1 by omega, ite_eq_right (by omega),
    show 2 ^ b + 2 - (2 ^ b + 1) = 0 + 1 by omega, index_succ b 0 (by omega), ite_eq_left rfl]
  omega

/-- The inverse of `index (4 * M + 2)` on the positions different from 0, where `M = 2 ^ c`. -/
def undo (c v : Nat) : Nat :=
  if v = 4 * 2 ^ c then 1 else if v = 4 * 2 ^ c + 1 then 2 * 2 ^ c + 2 else
    if rev (c + 2) v ≤ 2 * 2 ^ c then rev (c + 2) v + 1 else rev (c + 2) v + 2

theorem undo_spec {c v : Nat} (h0 : v ≠ 0) (hv : v < 4 * 2 ^ c + 2) :
    undo c v ≠ 0 ∧ undo c v < 4 * 2 ^ c + 2 ∧ index (4 * 2 ^ c + 2) (undo c v) = v := by
  have p := pow_two c
  have small := index_plus_two (b := c + 1) (x := 0) (Nat.pow_pos (by decide))
  have big := index_plus_two_last (c + 1)
  unfold undo
  by_cases h1 : v = 4 * 2 ^ c
  · rw [ite_eq_left h1]
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left rfl, p.2.1] at small
    exact ⟨by omega, by omega, by rw [h1]; exact small⟩
  · rw [ite_eq_right h1]
    by_cases h2 : v = 4 * 2 ^ c + 1
    · rw [ite_eq_left h2]
      rw [p.2.1, p.1] at big
      exact ⟨by omega, by omega, by rw [h2]; exact big⟩
    · rw [ite_eq_right h2]
      have l := rev_lt (c + 2) v (by omega)
      have e := index_plus_two (b := c + 1) (x := rev (c + 2) v) l
      rw [ite_eq_right (rev_ne_zero (by omega) h0), rev_rev (c + 2) v (by omega), p.2.1, p.1] at e
      exact ⟨by split <;> omega, by split <;> omega, e⟩

section undo
variable {c y : Nat} (hy : y < 2 ^ c)
include hy

theorem undo_a : undo c (pt (2 ^ c) 0 y 0) = pt (2 ^ c) 1 (rev c y) 0 := by
  have r := rev_lt c y hy
  rw [undo, rev_pt (by omega) (by omega) hy, ite_eq_right (by unfold pt; omega), ite_eq_right (by unfold pt; omega),
    ite_eq_left (by unfold pt; omega)]
  unfold pt; omega

theorem undo_b : undo c (pt (2 ^ c) 0 y 1) = pt (2 ^ c) 0 (rev c y + 1) 0 := by
  have r := rev_lt c y hy
  rw [undo, rev_pt (by omega) (by omega) hy, ite_eq_right (by unfold pt; omega), ite_eq_right (by unfold pt; omega),
    ite_eq_left (by unfold pt; omega)]
  unfold pt; omega

theorem undo_c (h0 : y ≠ 0) : undo c (pt (2 ^ c) 1 y 0) = pt (2 ^ c) 0 (rev c y + 1) 1 := by
  have r := rev_lt c y hy
  have := rev_ne_zero hy h0
  rw [undo, rev_pt (by omega) (by omega) hy, ite_eq_right (by unfold pt; omega), ite_eq_right (by unfold pt; omega),
    ite_eq_right (by unfold pt; omega)]
  unfold pt; omega

theorem undo_d : undo c (pt (2 ^ c) 1 y 1) = pt (2 ^ c) 1 (rev c y + 1) 1 := by
  have r := rev_lt c y hy
  rw [undo, rev_pt (by omega) (by omega) hy, ite_eq_right (by unfold pt; omega), ite_eq_right (by unfold pt; omega),
    ite_eq_right (by unfold pt; omega)]
  unfold pt; omega

end undo

/-- The steps in which a digit is carried, and the steps from `4 * M`, `1` and `4 * M + 1`. -/
theorem undo_carry {c : Nat} (hc : 1 ≤ c) :
    undo c (pt (2 ^ c) 0 (2 ^ c - 1) 1) = pt (2 ^ c) 0 0 1 ∧
    undo c (pt (2 ^ c) 1 (2 ^ c - 1) 0) = 4 * 2 ^ c ∧
    undo c (4 * 2 ^ c) = pt (2 ^ c) 1 0 0 ∧
    undo c (pt (2 ^ c) 1 0 0) = pt (2 ^ c) 1 0 1 ∧
    undo c (pt (2 ^ c) 1 (2 ^ c - 1) 1) = 4 * 2 ^ c + 1 ∧
    undo c (4 * 2 ^ c + 1) = pt (2 ^ c) 0 1 1 := by
  have pos : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [undo_b (by omega), rev_last]; unfold pt; omega
  · rw [undo_c (by omega) (by omega), rev_last]; unfold pt; omega
  · rw [undo, ite_eq_left rfl]; rfl
  · rw [undo, rev_pt (by omega) (by omega) (by omega), rev_zero, ite_eq_right (by unfold pt; omega),
      ite_eq_right (by unfold pt; omega), ite_eq_left (by unfold pt; omega)]
    unfold pt; omega
  · rw [undo_d (by omega), rev_last]; unfold pt; omega
  · rw [undo, ite_eq_right (by omega), ite_eq_left rfl]; unfold pt; omega

/-- Reversal of the digits, followed by adding 2, with the values 0 and 1 exchanged. -/
def twice (c y : Nat) : Nat := if y = 2 ^ c - 1 then 0 else if rev c y = 2 ^ c - 2 then 1 else rev c y + 2

/-- For odd `c` the map `twice c` moves all numbers below `2 ^ c` in one cycle. -/
theorem twice_reach {c : Nat} (hc : c % 2 = 1) : ∀ y, y < 2 ^ c → Reach (twice c) 0 y := by
  match c with
  | 0 => omega
  | 1 =>
    intro y hy
    have : y = 0 ∨ y = 1 := by omega
    rcases this with rfl | rfl
    · exact Reach.refl _ _
    · exact ⟨1, by decide⟩
  | c + 2 =>
    have p := pow_two c
    have pos : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
    have ev : 2 ∣ 2 ^ c := Nat.dvd_trans (by decide) (Nat.pow_dvd_pow 2 (show 1 ≤ c by omega))
    have reach := next_reach (b := c) (by omega)
    obtain ⟨-, notlast, last, all⟩ := orbit (by omega) (next_period reach 0 (by omega))
    have lt : ∀ i, iter (next c) i 0 < 2 ^ c := iter_next_lt (by omega)
    -- a step in which no digit is carried
    have plain : ∀ a y d, a < 2 → d < 2 → y < 2 ^ c → y ≠ 2 ^ c - 1 →
        twice (c + 2) (pt (2 ^ c) a y d) = pt (2 ^ c) d (next c y) a := by
      intro a y d ha hd hy h
      have r := rev_lt c y hy
      have n := rev_ne_last hy h
      have ca : a = 0 ∨ a = 1 := by omega
      have cd : d = 0 ∨ d = 1 := by omega
      rw [twice, rev_pt ha hd hy, next_eq hy h]
      rcases ca with rfl | rfl <;> rcases cd with rfl | rfl <;> unfold pt <;>
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] <;> omega
    have carry : twice (c + 2) (pt (2 ^ c) 0 (2 ^ c - 1) 0) = pt (2 ^ c) 0 0 1 ∧
        twice (c + 2) (pt (2 ^ c) 0 (2 ^ c - 1) 1) = pt (2 ^ c) 1 0 1 ∧
        twice (c + 2) (pt (2 ^ c) 1 (2 ^ c - 1) 0) = pt (2 ^ c) 1 0 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [twice, rev_pt (by omega) (by omega) (by omega), rev_last] <;> unfold pt
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    -- a run that starts with the middle part 0; the outer digits are exchanged in each step
    have run : ∀ k a d, a < 2 → d < 2 → k < 2 ^ c → iter (twice (c + 2)) k (pt (2 ^ c) a 0 d) =
        if k % 2 = 0 then pt (2 ^ c) a (iter (next c) k 0) d else pt (2 ^ c) d (iter (next c) k 0) a := by
      intro k a d ha hd
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro h
        rw [iter_succ, ih (by omega), iter_succ (next c)]
        by_cases q : k % 2 = 0
        · rw [ite_eq_left q, ite_eq_right (by omega), plain _ _ _ ha hd (lt k) (notlast k h)]
        · rw [ite_eq_right q, ite_eq_left (by omega), plain _ _ _ hd ha (lt k) (notlast k h)]
    have full : ∀ a d, a < 2 → d < 2 → Reach (twice (c + 2)) (pt (2 ^ c) a 0 d) (pt (2 ^ c) d (2 ^ c - 1) a) := by
      intro a d ha hd
      exact ⟨2 ^ c - 1, by rw [run _ a d ha hd (by omega), ite_eq_right (by omega), last]⟩
    have r00 : Reach (twice (c + 2)) 0 (pt (2 ^ c) 0 0 0) := Reach.refl _ _
    have r01 := (r00.trans (full 0 0 (by omega) (by omega))).step carry.1
    have r10 := (r01.trans (full 0 1 (by omega) (by omega))).step carry.2.2
    have r11 := (r10.trans (full 1 0 (by omega) (by omega))).step carry.2.1
    have start : ∀ a d, a < 2 → d < 2 → Reach (twice (c + 2)) 0 (pt (2 ^ c) a 0 d) := by
      intro a d ha hd
      have ca : a = 0 ∨ a = 1 := by omega
      have cd : d = 0 ∨ d = 1 := by omega
      rcases ca with rfl | rfl <;> rcases cd with rfl | rfl <;> assumption
    intro x hx
    obtain ⟨a, y, d, ha, hy, hd, rfl⟩ := as_pt (M := 2 ^ c) (x := x) (by omega)
    obtain ⟨k, hk, rfl⟩ := all y (reach y hy)
    by_cases q : k % 2 = 0
    · exact (start a d ha hd).trans ⟨k, by rw [run k a d ha hd hk, ite_eq_left q]⟩
    · exact (start d a hd ha).trans ⟨k, by rw [run k d a hd ha hk, ite_eq_right q]⟩

/-- All positions different from 0 are reached from `2 * M`. -/
theorem undo_reach {c : Nat} (hc : c % 2 = 1) :
    ∀ x, x ≠ 0 → x < 4 * 2 ^ c + 2 → Reach (undo c) (pt (2 ^ c) 0 0 1) x := by
  have pos : 1 < 2 ^ c := Nat.one_lt_two_pow (by omega)
  have carry := undo_carry (c := c) (by omega)
  -- the long run through all numbers `(1, y, 1)`
  have long : ∀ y, y < 2 ^ c → Reach (undo c) (pt (2 ^ c) 1 0 1) (pt (2 ^ c) 1 y 1) := by
    intro y hy
    obtain ⟨i, rfl⟩ := next_reach hc y hy
    clear hy
    induction i with
    | zero => exact Reach.refl _ _
    | succ i ih =>
      have l := iter_next_lt (b := c) (x := 0) (by omega) i
      rw [iter_succ]
      by_cases e : iter (next c) i 0 = 2 ^ c - 1
      · rw [e, next_last]; exact Reach.refl _ _
      · exact ih.step (by rw [undo_d l, next_eq l e])
  have on : ∀ {x}, Reach (undo c) x (4 * 2 ^ c) → Reach (undo c) x (pt (2 ^ c) 1 0 1) := fun r =>
    (r.step carry.2.2.1).step carry.2.2.2.1
  have out : Reach (undo c) (pt (2 ^ c) 1 0 1) (4 * 2 ^ c + 1) := (long _ (by omega)).step carry.2.2.2.2.1
  have mid : ∀ y, y < 2 ^ c → y ≠ 2 ^ c - 1 →
      Reach (undo c) (pt (2 ^ c) 0 y 1) (pt (2 ^ c) 1 (rev c (rev c y + 1)) 0) := by
    intro y hy h
    have := rev_ne_last hy h
    have := rev_lt c y hy
    exact ((Reach.refl _ _).step (undo_b hy)).step (undo_a (by omega))
  have way : ∀ y, y < 2 ^ c → y ≠ 2 ^ c - 1 → rev c y = 2 ^ c - 2 →
      Reach (undo c) (pt (2 ^ c) 0 y 1) (4 * 2 ^ c) := by
    intro y hy h e
    have := mid y hy h
    rw [e, show 2 ^ c - 2 + 1 = 2 ^ c - 1 by omega, rev_last] at this
    exact this.step carry.2.1
  -- the numbers `(0, y, 1)` are visited in the order of `twice c`
  have main : ∀ y, y < 2 ^ c → Reach (undo c) (pt (2 ^ c) 0 0 1) (pt (2 ^ c) 0 y 1) := by
    have step : ∀ y, y < 2 ^ c →
        twice c y < 2 ^ c ∧ Reach (undo c) (pt (2 ^ c) 0 y 1) (pt (2 ^ c) 0 (twice c y) 1) := by
      intro y hy
      unfold twice
      by_cases h : y = 2 ^ c - 1
      · rw [ite_eq_left h, h]
        exact ⟨by omega, (Reach.refl _ _).step carry.1⟩
      · rw [ite_eq_right h]
        by_cases h' : rev c y = 2 ^ c - 2
        · rw [ite_eq_left h']
          exact ⟨pos, ((on (way y hy h h')).trans out).step carry.2.2.2.2.2⟩
        · rw [ite_eq_right h']
          have h1 := rev_ne_last hy h
          have h2 := rev_lt c y hy
          refine ⟨by omega, (mid y hy h).step ?_⟩
          rw [undo_c (rev_lt c _ (by omega)) (rev_ne_zero (by omega) (by omega)), rev_rev c _ (by omega)]
    have walk : ∀ i, iter (twice c) i 0 < 2 ^ c ∧
        Reach (undo c) (pt (2 ^ c) 0 0 1) (pt (2 ^ c) 0 (iter (twice c) i 0) 1) := by
      intro i
      induction i with
      | zero => exact ⟨by show 0 < _; omega, Reach.refl _ _⟩
      | succ i ih =>
        rw [iter_succ]
        have := step _ ih.1
        exact ⟨this.1, ih.2.trans this.2⟩
    intro y hy
    obtain ⟨i, rfl⟩ := twice_reach hc y hy
    exact (walk i).2
  have exc : Reach (undo c) (pt (2 ^ c) 0 0 1) (4 * 2 ^ c) :=
    (main _ (rev_lt c (2 ^ c - 2) (by omega))).trans
      (way _ (rev_lt c _ (by omega)) (rev_ne_last (by omega) (by omega)) (rev_rev c _ (by omega)))
  have low : ∀ y, y < 2 ^ c → y ≠ 0 → Reach (undo c) (pt (2 ^ c) 0 0 1) (pt (2 ^ c) 0 y 0) := by
    intro y hy h
    refine (main _ (rev_lt c (y - 1) (by omega))).step ?_
    rw [undo_b (rev_lt c _ (by omega)), rev_rev c _ (by omega), Nat.sub_add_cancel (by omega)]
  intro x h0 hx
  by_cases h1 : x = 4 * 2 ^ c
  · rw [h1]; exact exc
  · by_cases h2 : x = 4 * 2 ^ c + 1
    · rw [h2]; exact (on exc).trans out
    · obtain ⟨a, y, d, ha, hy, hd, rfl⟩ := as_pt (M := 2 ^ c) (x := x) (by omega)
      have ca : a = 0 ∨ a = 1 := by omega
      have cd : d = 0 ∨ d = 1 := by omega
      rcases ca with rfl | rfl <;> rcases cd with rfl | rfl
      · exact low y hy (by intro e; subst e; exact h0 rfl)
      · exact main y hy
      · by_cases e : y = 0
        · subst e; exact exc.step carry.2.2.1
        · refine (low _ (rev_lt c y hy) (rev_ne_zero hy e)).step ?_
          rw [undo_a (rev_lt c y hy), rev_rev c y hy]
      · exact (on exc).trans (long y hy)

/-- For odd `b ≥ 3` and `n = 2 ^ b + 2` the positions different from 0 form one cycle. -/
theorem cycle_plus_two {b : Nat} (hb : b % 2 = 1) (h3 : 3 ≤ b) (j : Nat) (j0 : j ≠ 0) (hj : j < 2 ^ b + 2) (t : Nat) :
    iter (index (2 ^ b + 2)) t j = j ↔ 2 ^ b + 1 ∣ t := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  have p := pow_two c
  have mem : ∀ x, x ∈ List.range' 1 (4 * 2 ^ c + 1) ↔ x ≠ 0 ∧ x < 4 * 2 ^ c + 2 := by
    intro x
    rw [List.mem_range'_1]
    omega
  have spec : ∀ x ∈ List.range' 1 (4 * 2 ^ c + 1), _ := fun x hx => undo_spec ((mem x).1 hx).1 ((mem x).1 hx).2
  have := undo_cycle (P := index (4 * 2 ^ c + 2)) (Q := undo c) (q := id) (a := pt (2 ^ c) 0 0 1) List.nodup_range'
    ((mem _).2 (by unfold pt; omega)) (fun x hx => (mem _).2 ⟨(spec x hx).1, (spec x hx).2.1⟩)
    (fun x hx => (spec x hx).2.2) (fun x _ y _ e => e)
    (fun x hx => undo_reach (by omega) x ((mem x).1 hx).1 ((mem x).1 hx).2) j ((mem j).2 (by omega)) t
  rw [List.length_range'] at this
  rw [p.2.1]
  exact this

/-- For odd `b ≥ 3` a word of `n = 2 ^ b + 2` distinct letters returns for the first time after `n - 1` steps. -/
theorem order_plus_two {α : Type} {s : List α} (nd : s.Nodup) {b : Nat} (hb : b % 2 = 1) (h3 : 3 ≤ b)
    (hs : s.length = 2 ^ b + 2) (t : Nat) : iter shuffle t s = s ↔ 2 ^ b + 1 ∣ t :=
  returns_cycle nd (by have := pow_two b; omega) (by rw [hs]; exact cycle_plus_two hb h3) t

end Shuffle

#print axioms Shuffle.returns
#print axioms Shuffle.truncated
#print axioms Shuffle.testBit_rev
#print axioms Shuffle.order_two
#print axioms Shuffle.cycle_plus_one
#print axioms Shuffle.order_plus_one
#print axioms Shuffle.order_plus_one_even
#print axioms Shuffle.order_minus_two
#print axioms Shuffle.cycle_plus_two
#print axioms Shuffle.order_plus_two
