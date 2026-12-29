/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
Lean 4.37.1, core library only.

A set `S` of permutations of `n` points *places* `m` points if any `m` points can be moved to any `m` different
targets by an element of `S`. The other points are not controlled. If `m` is at least a fixed fraction of `n`,
then every product of elements of `S` and their inverses is a product of a bounded number of them.

Main theorems, at the end of the file:
  `short_products`    at most `(256 t) ^ (128 t + 3)` factors if `n ≤ t m` and `m ≥ 8192 t`
  `bounded_products`  for every `t` one bound for all `m ≤ n ≤ t m`

The proof follows the paper `placing-pieces.tex`:
  `Letters.exists_long`     a product of few letters with few points in short cycles
  `growth`                  the number of products grows, unless many products agree on the long cycles
  `exists_small_support`    a short product with small support that still moves many points
  `conj_block`, `conj_even` products of an even number of disjoint transpositions
  `bounded_of_conj`         all products
-/

namespace Placing

/-- A permutation of `0, …, n-1`, given together with its inverse. -/
structure Perm (n : Nat) where
  to : Fin n → Fin n
  inv : Fin n → Fin n
  left : ∀ i, inv (to i) = i
  right : ∀ i, to (inv i) = i

namespace Perm
variable {n : Nat}

instance : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.to⟩

theorem ext {a b : Perm n} (h : ∀ i, a i = b i) : a = b := by
  have h1 : a.to = b.to := funext h
  have h2 : a.inv = b.inv := by
    funext i
    calc a.inv i = b.inv (b (a.inv i)) := (b.left _).symm
      _ = b.inv (a (a.inv i)) := by rw [h]
      _ = b.inv i := by rw [a.right]
  cases a; cases b; simp_all

instance : One (Perm n) := ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
instance : Mul (Perm n) :=
  ⟨fun a b => ⟨fun i => a (b i), fun i => b.inv (a.inv i),
    fun i => by rw [a.left, b.left], fun i => by rw [b.right, a.right]⟩⟩
instance : Inv (Perm n) := ⟨fun a => ⟨a.inv, a.to, a.right, a.left⟩⟩

@[simp] theorem one_apply (i : Fin n) : (1 : Perm n) i = i := rfl
@[simp] theorem mul_apply (a b : Perm n) (i : Fin n) : (a * b) i = a (b i) := rfl
@[simp] theorem inv_apply_self (a : Perm n) (i : Fin n) : a⁻¹ (a i) = i := a.left i
@[simp] theorem apply_inv_self (a : Perm n) (i : Fin n) : a (a⁻¹ i) = i := a.right i

theorem inj (a : Perm n) {i j : Fin n} (h : a i = a j) : i = j := by
  rw [← a.left i, ← a.left j, h]
theorem eq_inv {a : Perm n} {i j : Fin n} (h : a i = j) : i = a⁻¹ j := by
  rw [← h, inv_apply_self]
theorem inv_eq {a : Perm n} {i j : Fin n} (h : a i = j) : a⁻¹ j = i := (eq_inv h).symm

theorem mul_assoc (a b c : Perm n) : a * b * c = a * (b * c) := rfl
@[simp] theorem one_mul (a : Perm n) : 1 * a = a := ext fun _ => rfl
@[simp] theorem mul_one (a : Perm n) : a * 1 = a := ext fun _ => rfl
@[simp] theorem inv_mul (a : Perm n) : a⁻¹ * a = 1 := ext fun i => by simp
@[simp] theorem mul_inv (a : Perm n) : a * a⁻¹ = 1 := ext fun i => by simp
@[simp] theorem inv_inv (a : Perm n) : a⁻¹⁻¹ = a := rfl
@[simp] theorem mul_inv_rev (a b : Perm n) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := rfl
@[simp] theorem one_inv : (1 : Perm n)⁻¹ = 1 := rfl
@[simp] theorem inv_mul_cancel_left (a b : Perm n) : a⁻¹ * (a * b) = b := ext fun i => by simp
@[simp] theorem mul_inv_cancel_left (a b : Perm n) : a * (a⁻¹ * b) = b := ext fun i => by simp

/-- The transposition of `p` and `q`. -/
def swap (p q : Fin n) : Perm n where
  to i := if i = p then q else if i = q then p else i
  inv i := if i = p then q else if i = q then p else i
  left i := by
    by_cases h : i = p
    · subst h; by_cases h2 : q = i <;> simp [h2]
    · by_cases h2 : i = q
      · subst h2; simp [h]
      · simp [h, h2]
  right i := by
    by_cases h : i = p
    · subst h; by_cases h2 : q = i <;> simp [h2]
    · by_cases h2 : i = q
      · subst h2; simp [h]
      · simp [h, h2]

theorem swap_apply (p q i : Fin n) : swap p q i = if i = p then q else if i = q then p else i := rfl
@[simp] theorem swap_left (p q : Fin n) : swap p q p = q := by simp [swap_apply]
@[simp] theorem swap_right (p q : Fin n) : swap p q q = p := by
  rw [swap_apply]; by_cases h : q = p <;> simp [h]
theorem swap_other {p q i : Fin n} (h : i ≠ p) (h' : i ≠ q) : swap p q i = i := by
  simp [swap_apply, h, h']
@[simp] theorem swap_inv (p q : Fin n) : (swap p q)⁻¹ = swap p q := rfl
@[simp] theorem swap_mul_self (p q : Fin n) : swap p q * swap p q = 1 := by
  have := inv_mul (swap p q); rwa [swap_inv] at this
theorem conj_swap (a : Perm n) (p q : Fin n) : a * swap p q * a⁻¹ = swap (a p) (a q) := by
  apply ext; intro i
  simp only [mul_apply]
  by_cases h : i = a p
  · subst h; simp
  · by_cases h2 : i = a q
    · subst h2; simp
    · rw [swap_other h h2, swap_other, apply_inv_self]
      · intro e; exact h (by rw [← e, apply_inv_self])
      · intro e; exact h2 (by rw [← e, apply_inv_self])

/-- Two lists of distinct points of the same length are related by a permutation that fixes all other points. -/
theorem exists_map : ∀ (x y : List (Fin n)), x.Nodup → y.Nodup → x.length = y.length →
    ∃ a : Perm n, x.map a = y ∧ ∀ i, i ∉ x → i ∉ y → a i = i
  | [], [], _, _, _ => ⟨1, rfl, fun _ _ _ => rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | z :: x, w :: y, hx, hy, h => by
    rw [List.nodup_cons] at hx hy
    obtain ⟨a, ha, hf⟩ := exists_map x y hx.2 hy.2 (by simpa using h)
    refine ⟨swap (a z) w * a, ?_, ?_⟩
    · simp only [List.map_cons, mul_apply, swap_left, List.cons.injEq, true_and]
      rw [← ha, List.map_inj_left]
      intro i hi
      have h1 : a i ∈ y := by rw [← ha]; exact List.mem_map_of_mem hi
      simp only [mul_apply]
      exact swap_other (fun e => hx.1 (a.inj e ▸ hi)) (fun e => hy.1 (e ▸ h1))
    · intro i hi hj
      simp only [List.mem_cons, not_or] at hi hj
      have h1 := hf i hi.2 hj.2
      simp only [mul_apply]
      rw [h1]
      refine swap_other (fun e => hi.1 ?_) hj.1
      exact a.inj (h1.trans e)

end Perm

/-! ### Counting with lists of distinct elements -/

theorem nodup_map {α β : Type} {l : List α} (hl : l.Nodup) (f : α → β)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb h e => h (hf a ha b hb e)) hl

theorem length_le_of_inj {α β : Type} {l : List α} (hl : l.Nodup) (f : α → β) (B : List β)
    (hB : ∀ a ∈ l, f a ∈ B) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : l.length ≤ B.length := by
  have := (nodup_map hl f hf).length_le_of_subset (l₂ := B) (by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact hB a ha)
  simpa using this

theorem length_filter_add {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

theorem length_le_of_fibre {α β : Type} (K : Nat) (f : α → β) : ∀ (B : List β) (l : List α), l.Nodup →
    (∀ a ∈ l, f a ∈ B) →
    (∀ b, ∀ l' : List α, l'.Nodup → (∀ a ∈ l', a ∈ l ∧ f a = b) → l'.length ≤ K) →
    l.length ≤ K * B.length
  | [], l, _, hB, _ => by
    cases l with
    | nil => simp
    | cons a l => exact absurd (hB a (by simp)) (by simp)
  | b :: B, l, hl, hB, hK => by
    classical
    have h1 := hK b (l.filter (fun a => decide (f a = b))) (hl.sublist List.filter_sublist)
      (by intro a ha; simpa using List.mem_filter.1 ha)
    have h2 := length_le_of_fibre K f B (l.filter (fun a => !decide (f a = b)))
      (hl.sublist List.filter_sublist)
      (by
        intro a ha
        have := List.mem_filter.1 ha
        have h3 := hB a this.1
        simp only [List.mem_cons] at h3
        rcases h3 with h3 | h3
        · simp [h3] at this
        · exact h3)
      (by
        intro c l' h3 h4
        exact hK c l' h3 (fun a ha => ⟨(List.mem_filter.1 (h4 a ha).1).1, (h4 a ha).2⟩))
    have h3 := length_filter_add (fun a => decide (f a = b)) l
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem exists_list {α : Type} (A : α → Prop) (N : Nat)
    (hN : ∀ l : List α, l.Nodup → (∀ a ∈ l, A a) → l.length ≤ N) :
    ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ A a := by
  classical
  by_cases h : ∃ l : List α, l.Nodup ∧ ∀ a, a ∈ l ↔ A a
  · exact h
  exfalso
  have : ∀ k, ∃ l : List α, l.Nodup ∧ (∀ a ∈ l, A a) ∧ l.length = k := by
    intro k
    induction k with
    | zero => exact ⟨[], List.nodup_nil, by simp, rfl⟩
    | succ k ih =>
      obtain ⟨l, h1, h2, h3⟩ := ih
      by_cases h4 : ∃ a, A a ∧ a ∉ l
      · obtain ⟨a, h5, h6⟩ := h4
        refine ⟨a :: l, List.nodup_cons.2 ⟨h6, h1⟩, ?_, by simp [h3]⟩
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h5
        · exact h2 b hb
      · refine absurd ⟨l, h1, fun a => ⟨h2 a, fun h5 => ?_⟩⟩ h
        exact Classical.byContradiction fun h6 => h4 ⟨a, h5, h6⟩
  obtain ⟨l, h1, h2, h3⟩ := this (N + 1)
  have := hN l h1 h2
  omega

/-- All lists of length `k` with entries below `b`. -/
def words (b : Nat) : Nat → List (List (Fin b))
  | 0 => [[]]
  | k + 1 => (words b k).flatMap fun w => (List.finRange b).map fun i => i :: w

theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      length_flatMap_const f c l (fun b hb => h b (by simp [hb])), List.length_cons, Nat.succ_mul]
    omega

theorem length_words (b : Nat) : ∀ k, (words b k).length = b ^ k
  | 0 => rfl
  | k + 1 => by
    rw [words, length_flatMap_const _ b _ (by intro w _; simp), length_words b k, Nat.pow_succ]

theorem mem_words (b : Nat) : ∀ (k : Nat) (w : List (Fin b)), w.length = k → w ∈ words b k
  | 0, w, h => by simp [words, List.length_eq_zero_iff.1 h]
  | k + 1, [], h => by simp at h
  | k + 1, i :: w, h => by
    rw [words, List.mem_flatMap]
    exact ⟨w, mem_words b k w (by simpa using h), List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩

theorem length_le_pow {α : Type} {b : Nat} (k : Nat) {l : List α} (hl : l.Nodup) (code : α → List (Fin b))
    (hk : ∀ a ∈ l, (code a).length = k)
    (hc : ∀ a ∈ l, ∀ a' ∈ l, code a = code a' → a = a') : l.length ≤ b ^ k := by
  rw [← length_words b k]
  exact length_le_of_inj hl code _ (fun a ha => mem_words b k _ (hk a ha)) hc

theorem length_perms {n : Nat} {l : List (Perm n)} (hl : l.Nodup) : l.length ≤ n ^ n := by
  refine length_le_pow n hl (fun a => (List.finRange n).map a) (by intro a _; simp) ?_
  intro a _ b _ h
  rw [List.map_inj_left] at h
  exact Perm.ext fun i => h i (List.mem_finRange i)

theorem exists_perms {n : Nat} (A : Perm n → Prop) : ∃ l : List (Perm n), l.Nodup ∧ ∀ a, a ∈ l ↔ A a :=
  exists_list A (n ^ n) fun _ hl _ => length_perms hl

open Perm

/-! ### Sums over lists -/

def tot {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum

@[simp] theorem tot_nil {α : Type} (f : α → Nat) : tot [] f = 0 := rfl
@[simp] theorem tot_cons {α : Type} (a : α) (l : List α) (f : α → Nat) : tot (a :: l) f = f a + tot l f := by
  simp [tot]
theorem tot_append {α : Type} (l l' : List α) (f : α → Nat) : tot (l ++ l') f = tot l f + tot l' f := by
  simp [tot]
theorem tot_flatMap {α β : Type} (g : α → List β) (f : β → Nat) :
    ∀ l : List α, tot (l.flatMap g) f = tot l (fun a => tot (g a) f)
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, tot_append, tot_cons, tot_flatMap g f l]
theorem tot_map {α β : Type} (g : α → β) (f : β → Nat) (l : List α) : tot (l.map g) f = tot l (fun a => f (g a)) := by
  simp [tot, List.map_map, Function.comp_def]
theorem tot_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → tot l f ≤ tot l g
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := tot_le (l := l) (fun b hb => h b (by simp [hb]))
    simp only [tot_cons]; omega
theorem tot_congr {α : Type} {f g : α → Nat} {l : List α} (h : ∀ a ∈ l, f a = g a) : tot l f = tot l g :=
  Nat.le_antisymm (tot_le fun a ha => Nat.le_of_eq (h a ha)) (tot_le fun a ha => Nat.le_of_eq (h a ha).symm)
theorem tot_const {α : Type} (c : Nat) : ∀ l : List α, tot l (fun _ => c) = l.length * c
  | [] => by simp
  | a :: l => by simp only [tot_cons, tot_const c l, List.length_cons, Nat.succ_mul]; omega
theorem tot_add {α : Type} (f g : α → Nat) : ∀ l : List α, tot l (fun a => f a + g a) = tot l f + tot l g
  | [] => rfl
  | a :: l => by simp only [tot_cons, tot_add f g l]; omega
theorem tot_mul {α : Type} (c : Nat) (f : α → Nat) : ∀ l : List α, tot l (fun a => c * f a) = c * tot l f
  | [] => rfl
  | a :: l => by simp only [tot_cons, tot_mul c f l, Nat.mul_add]
theorem tot_comm {α β : Type} (f : α → β → Nat) (l' : List β) :
    ∀ l : List α, tot l (fun a => tot l' (fun b => f a b)) = tot l' (fun b => tot l (fun a => f a b))
  | [] => by simp [tot_const]
  | a :: l => by simp only [tot_cons, tot_comm f l' l, tot_add]
theorem tot_ite {α : Type} (p : α → Bool) : ∀ l : List α, tot l (fun a => if p a then 1 else 0) = (l.filter p).length
  | [] => rfl
  | a :: l => by
    simp only [tot_cons, tot_ite p l]
    cases h : p a <;> simp [h]; omega
theorem exists_ge {α : Type} (c : Nat) (f : α → Nat) (l : List α) (h0 : l ≠ [])
    (h : l.length * c ≤ tot l f) : ∃ a ∈ l, c ≤ f a := by
  refine Classical.byContradiction fun h1 => ?_
  have h2 : ∀ a ∈ l, f a + 1 ≤ c := fun a ha =>
    Nat.lt_of_not_le fun h3 => h1 ⟨a, ha, h3⟩
  have h3 := tot_le h2
  rw [tot_const, tot_add, tot_const] at h3
  have : 0 < l.length := List.length_pos_iff.2 h0
  omega

/-! ### Lists of distinct points -/
variable {n : Nat}

def tuples (D : List (Fin n)) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (tuples D k).flatMap fun x => (D.filter fun z => !decide (z ∈ x)).map fun z => z :: x

theorem mem_tuples (D : List (Fin n)) : ∀ (k : Nat) (x : List (Fin n)),
    x ∈ tuples D k ↔ x.Nodup ∧ x.length = k ∧ ∀ z ∈ x, z ∈ D
  | 0, x => by
    simp only [tuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · intro h; exact List.length_eq_zero_iff.1 h.2.1
  | k + 1, x => by
    simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_filter, mem_tuples D k]
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩, z, ⟨h4, h5⟩, rfl⟩
      refine ⟨List.nodup_cons.2 ⟨by simpa using h5, h1⟩, by simp [h2], ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact h4
      · exact h3 w hw
    · rintro ⟨h1, h2, h3⟩
      cases x with
      | nil => simp at h2
      | cons z y =>
        rw [List.nodup_cons] at h1
        exact ⟨y, ⟨h1.2, by simpa using h2, fun w hw => h3 w (by simp [hw])⟩, z,
          ⟨h3 z (by simp), by simpa using h1.1⟩, rfl⟩

theorem nodup_tuples {D : List (Fin n)} (hD : D.Nodup) : ∀ k, (tuples D k).Nodup
  | 0 => by simp [tuples]
  | k + 1 => by
    rw [tuples, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro x _
      exact nodup_map (hD.sublist List.filter_sublist) _ (by intro a _ b _ h; simpa using h)
    · refine List.Pairwise.imp ?_ (nodup_tuples hD k)
      intro x y hxy u hu v hv huv
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hu
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hv
      simp only [List.cons.injEq] at huv
      exact hxy huv.2

theorem length_filter_mem {D x : List (Fin n)} (hD : D.Nodup) (hx : x.Nodup) (h : ∀ z ∈ x, z ∈ D) :
    (D.filter fun z => !decide (z ∈ x)).length = D.length - x.length := by
  have h1 := length_filter_add (fun z => decide (z ∈ x)) D
  have h2 : (D.filter fun z => decide (z ∈ x)).length = x.length := by
    apply Nat.le_antisymm
    · exact (hD.sublist List.filter_sublist).length_le_of_subset fun z hz => by
        simpa using (List.mem_filter.1 hz).2
    · exact hx.length_le_of_subset fun z hz => List.mem_filter.2 ⟨h z hz, by simpa using hz⟩
  omega

theorem length_tuples {D : List (Fin n)} (hD : D.Nodup) (k : Nat) :
    (tuples D (k + 1)).length = (tuples D k).length * (D.length - k) := by
  rw [tuples, length_flatMap_const _ (D.length - k)]
  intro x hx
  have := (mem_tuples D k x).1 hx
  rw [List.length_map, length_filter_mem hD this.1 this.2.2, this.2.1]

theorem tuples_pos {D : List (Fin n)} (hD : D.Nodup) : ∀ k, k ≤ D.length → 0 < (tuples D k).length
  | 0, _ => by simp [tuples]
  | k + 1, h => by
    rw [length_tuples hD]
    exact Nat.mul_pos (tuples_pos hD k (by omega)) (by omega)

/-- Few choices are lost if the points must lie in the smaller set `B`. -/
theorem tuples_ratio {D B : List (Fin n)} (hD : D.Nodup) (hB : B.Nodup) (q : Nat) :
    ∀ k, (∀ i < k, D.length - i ≤ q * (B.length - i)) →
      (tuples D k).length ≤ q ^ k * (tuples B k).length
  | 0, _ => by simp [tuples]
  | k + 1, h => by
    rw [length_tuples hD, length_tuples hB]
    have h1 := tuples_ratio hD hB q k (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    calc _ ≤ (q ^ k * (tuples B k).length) * (q * (B.length - k)) := Nat.mul_le_mul h1 h2
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- `Products S k g`: the permutation `g` is a product of `k` elements of `S`. -/
def Products (S : Perm n → Prop) : Nat → Perm n → Prop
  | 0, g => g = 1
  | k + 1, g => ∃ s h, S s ∧ Products S k h ∧ g = s * h

/-- The data for the averaging: `G` lists the permutations that fix all points outside `D`,
and `s a b` is a letter that agrees with `b * a⁻¹` on `a B` and outside `D`. -/
structure Letters (n : Nat) where
  D : List (Fin n)
  B : List (Fin n)
  G : List (Perm n)
  s : Perm n → Perm n → Perm n
  hD : D.Nodup
  hB : B.Nodup
  sub : ∀ i ∈ B, i ∈ D
  hG : G.Nodup
  mem : ∀ a, a ∈ G ↔ ∀ i, i ∉ D → a i = i
  val : ∀ a ∈ G, ∀ b ∈ G, ∀ i, i ∈ B ∨ i ∉ D → s a b (a i) = b i

namespace Letters
variable (X : Letters n)

theorem one_mem : (1 : Perm n) ∈ X.G := (X.mem 1).2 fun _ _ => rfl
theorem mul_mem {a b : Perm n} (ha : a ∈ X.G) (hb : b ∈ X.G) : a * b ∈ X.G :=
  (X.mem _).2 fun i hi => by rw [mul_apply, (X.mem b).1 hb i hi, (X.mem a).1 ha i hi]
theorem inv_mem {a : Perm n} (ha : a ∈ X.G) : a⁻¹ ∈ X.G :=
  (X.mem _).2 fun i hi => inv_eq ((X.mem a).1 ha i hi)
theorem s_mem {a b : Perm n} (ha : a ∈ X.G) (hb : b ∈ X.G) : X.s a b ∈ X.G :=
  (X.mem _).2 fun i hi => by
    have h := X.val a ha b hb i (Or.inr hi)
    rwa [(X.mem a).1 ha i hi, (X.mem b).1 hb i hi] at h
theorem map_mem {a : Perm n} (ha : a ∈ X.G) {i : Fin n} (hi : i ∈ X.D) : a i ∈ X.D := by
  refine Classical.byContradiction fun h => ?_
  have h1 := (X.mem a).1 ha _ h
  exact h (by rw [a.inj h1]; exact hi)
theorem map_tuple {a : Perm n} (ha : a ∈ X.G) {k : Nat} {x : List (Fin n)} (hx : x ∈ tuples X.D k) :
    x.map a ∈ tuples X.D k := by
  rw [mem_tuples] at hx ⊢
  refine ⟨nodup_map hx.1 _ fun _ _ _ _ h => a.inj h, by simpa using hx.2.1, ?_⟩
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
  exact X.map_mem ha (hx.2.2 i hi)

/-- The number of elements of `G` that move `x` to `y`. -/
def cnt (x y : List (Fin n)) : Nat := (X.G.filter fun a : Perm n => decide (x.map a = y)).length

theorem cnt_ge {k : Nat} {x y : List (Fin n)} (hx : x ∈ tuples X.D k) (hy : y ∈ tuples X.D k) :
    X.G.length ≤ (tuples X.D k).length * X.cnt x y := by
  rw [Nat.mul_comm]
  refine length_le_of_fibre _ (fun a : Perm n => x.map a) _ _ X.hG (fun a ha => X.map_tuple ha hx) ?_
  intro z l hl hz
  cases l with
  | nil => simp
  | cons a0 l0 =>
    have h0 := hz a0 (by simp)
    have hz1 : z ∈ tuples X.D k := h0.2 ▸ X.map_tuple h0.1 hx
    rw [mem_tuples] at hz1 hy
    obtain ⟨c, hc, hf⟩ := exists_map z y hz1.1 hy.1 (by rw [hz1.2.1, hy.2.1])
    have hcG : c ∈ X.G := (X.mem c).2 fun i hi =>
      hf i (fun h => hi (hz1.2.2 i h)) (fun h => hi (hy.2.2 i h))
    refine length_le_of_inj hl (fun a => c * a) _ ?_ ?_
    · intro a ha
      refine List.mem_filter.2 ⟨X.mul_mem hcG (hz a ha).1, ?_⟩
      rw [decide_eq_true_iff, ← hc, ← (hz a ha).2, List.map_map]
      rfl
    · intro a _ b _ h
      have := congrArg (fun g => c⁻¹ * g) h
      simpa using this

/-- `b` is good for `y` if `b⁻¹ y` lies in `B`. -/
def good (y : List (Fin n)) (b : Perm n) : Bool := y.all fun i => decide (b⁻¹ i ∈ X.B)

theorem good_ge {k q : Nat} {y : List (Fin n)} (hy : y ∈ tuples X.D k) (hk : k ≤ X.D.length)
    (hq : (tuples X.D k).length ≤ q * (tuples X.B k).length) :
    X.G.length ≤ q * (X.G.filter (X.good y)).length := by
  have hy' := (mem_tuples _ _ _).1 hy
  have h1 : (tuples X.B k).length * X.G.length ≤
      (tuples X.D k).length * tot (tuples X.B k) (fun z => X.cnt z y) := by
    rw [← tot_const, ← tot_mul]
    refine tot_le fun z hz => X.cnt_ge ?_ hy
    rw [mem_tuples] at hz ⊢
    exact ⟨hz.1, hz.2.1, fun i hi => X.sub i (hz.2.2 i hi)⟩
  have h2 : tot (tuples X.B k) (fun z => X.cnt z y) ≤ (X.G.filter (X.good y)).length := by
    have h3 : ∀ z, X.cnt z y = tot X.G (fun b : Perm n => if decide (z.map b = y) then 1 else 0) :=
      fun z => (tot_ite _ _).symm
    simp only [h3]
    rw [tot_comm, ← tot_ite]
    refine tot_le fun b _ => ?_
    rw [tot_ite]
    by_cases hb : X.good y b = true
    · rw [ite_eq_left hb]
      refine length_le_of_inj (B := [y.map (b⁻¹ : Perm n)]) ((nodup_tuples X.hB k).sublist List.filter_sublist)
        id ?_ (fun _ _ _ _ h => h)
      intro z hz
      have := (List.mem_filter.1 hz).2
      rw [decide_eq_true_iff] at this
      simp only [id, List.mem_singleton, ← this, List.map_map]
      have h4 : (b⁻¹ : Perm n).to ∘ b.to = id := funext fun i => inv_apply_self b i
      rw [h4, List.map_id]
    · rw [ite_eq_right hb, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro z hz h4
      rw [decide_eq_true_iff] at h4
      apply hb
      rw [good, List.all_eq_true]
      intro i hi
      rw [← h4] at hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      rw [decide_eq_true_iff, inv_apply_self]
      exact ((mem_tuples _ _ _).1 hz).2.2 j hj
  have h5 := tuples_pos X.hD k hk
  refine Nat.le_of_mul_le_mul_left (c := (tuples X.D k).length) ?_ h5
  calc (tuples X.D k).length * X.G.length
      ≤ (q * (tuples X.B k).length) * X.G.length := Nat.mul_le_mul_right _ hq
    _ = q * ((tuples X.B k).length * X.G.length) := by ac_rfl
    _ ≤ q * ((tuples X.D k).length * (X.G.filter (X.good y)).length) :=
        Nat.mul_le_mul_left _ (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2))
    _ = _ := by ac_rfl

/-- All products of `r` letters, with multiplicity. -/
def prods : Nat → List (Perm n)
  | 0 => [1]
  | r + 1 => X.G.flatMap fun b => X.G.flatMap fun a => (prods r).map fun y => X.s a b * y

theorem length_prods : ∀ r, (X.prods r).length = (X.G.length * X.G.length) ^ r
  | 0 => rfl
  | r + 1 => by
    rw [prods, length_flatMap_const _ (X.G.length * (X.prods r).length) _ (by
      intro b _
      rw [length_flatMap_const _ (X.prods r).length _ (by intro a _; simp)]), length_prods r, Nat.pow_succ]
    ac_rfl

theorem prods_mem : ∀ r, ∀ y ∈ X.prods r, y ∈ X.G
  | 0, y, h => by
    rw [prods, List.mem_singleton] at h; subst h; exact X.one_mem
  | r + 1, y, h => by
    rw [prods, List.mem_flatMap] at h
    obtain ⟨b, hb, h⟩ := h
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact X.mul_mem (X.s_mem ha hb) (prods_mem r z hz)

theorem prods_products {S : Perm n → Prop} (hS : ∀ a ∈ X.G, ∀ b ∈ X.G, S (X.s a b)) :
    ∀ r, ∀ y ∈ X.prods r, Products S r y
  | 0, y, h => by rw [prods, List.mem_singleton] at h; exact h
  | r + 1, y, h => by
    rw [prods, List.mem_flatMap] at h
    obtain ⟨b, hb, h⟩ := h
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact ⟨_, z, hS a ha b hb, prods_products hS r z hz, rfl⟩

/-- The number of products of `r` letters that move `x` to `y`. -/
def hits (r : Nat) (x y : List (Fin n)) : Nat :=
  tot (X.prods r) fun g : Perm n => if decide (x.map g = y) then 1 else 0

theorem hits_succ (r : Nat) (x y : List (Fin n)) :
    X.hits (r + 1) x y = tot X.G fun b => tot X.G fun a => X.hits r x (y.map ((X.s a b)⁻¹ : Perm n)) := by
  rw [hits, prods, tot_flatMap]
  refine tot_congr fun b _ => ?_
  rw [tot_flatMap]
  refine tot_congr fun a _ => ?_
  rw [tot_map, hits]
  refine tot_congr fun g _ => ?_
  have : (x.map (X.s a b * g) = y) ↔ (x.map g = y.map ((X.s a b)⁻¹ : Perm n)) := by
    constructor
    · rintro rfl
      rw [List.map_map]
      exact List.map_congr_left fun i _ => by simp
    · intro h
      have h1 : (x.map g).map (X.s a b) = (y.map ((X.s a b)⁻¹ : Perm n)).map (X.s a b) := by rw [h]
      rw [List.map_map, List.map_map] at h1
      have h2 : (X.s a b).to ∘ ((X.s a b)⁻¹ : Perm n).to = id := funext fun i => apply_inv_self _ i
      rw [h2, List.map_id] at h1
      exact h1
  simp only [this]

end Letters

theorem tot_mul_right {α : Type} (c : Nat) (f : α → Nat) (l : List α) : tot l (fun a => f a * c) = tot l f * c := by
  rw [Nat.mul_comm, ← tot_mul]
  exact tot_congr fun _ _ => Nat.mul_comm _ _

theorem exists_le {α : Type} (f g : α → Nat) (l : List α) (h0 : l ≠ [])
    (h : tot l f ≤ tot l g) : ∃ a ∈ l, f a ≤ g a := by
  refine Classical.byContradiction fun h1 => ?_
  have h2 : ∀ a ∈ l, g a + 1 ≤ f a := fun a ha =>
    Nat.lt_of_not_le fun h3 => h1 ⟨a, ha, h3⟩
  have h3 := tot_le h2
  rw [tot_add, tot_const] at h3
  have : 0 < l.length := List.length_pos_iff.2 h0
  omega

namespace Letters
variable (X : Letters n)

theorem hits_ge {k p : Nat} (hk : k ≤ X.D.length)
    (hq : (tuples X.D k).length ≤ (p + 1) * (tuples X.B k).length) {x : List (Fin n)} (hx : x ∈ tuples X.D k) :
    ∀ r, ∀ y ∈ tuples X.D k,
      (p + 1) ^ r * (X.G.length * X.G.length) ^ r ≤
        (p + 1) ^ r * ((tuples X.D k).length * X.hits r x y) + p ^ r * (X.G.length * X.G.length) ^ r
  | 0, y, _ => by simp
  | r + 1, y, hy => by
    have ih := hits_ge hk hq hx r
    -- the contribution of one `b`
    have h1 : ∀ b ∈ X.G, X.G.length * ((p + 1) ^ r * (X.G.length * X.G.length) ^ r) ≤
        (p + 1) ^ r * ((tuples X.D k).length * tot X.G fun a => X.hits r x (y.map ((X.s a b)⁻¹ : Perm n))) +
          (if !X.good y b then 1 else 0) * (X.G.length * (p ^ r * (X.G.length * X.G.length) ^ r)) := by
      intro b hb
      by_cases hg : X.good y b = true
      · -- good
        have h2 : (X.prods r).length * X.G.length ≤
            (tuples X.D k).length * tot X.G fun a => X.hits r x (y.map ((X.s a b)⁻¹ : Perm n)) := by
          have h3 : tot X.G (fun a => X.hits r x (y.map ((X.s a b)⁻¹ : Perm n))) =
              tot (X.prods r) fun g : Perm n => X.cnt (y.map (b⁻¹ : Perm n)) (x.map g) := by
            simp only [hits]
            rw [tot_comm]
            refine tot_congr fun g _ => ?_
            rw [cnt, ← tot_ite]
            refine tot_congr fun a ha => ?_
            have h4 : y.map ((X.s a b)⁻¹ : Perm n) = (y.map (b⁻¹ : Perm n)).map a := by
              rw [List.map_map]
              refine List.map_congr_left fun i hi => ?_
              have h5 : b⁻¹ i ∈ X.B := by
                have := List.all_eq_true.1 hg i hi
                rwa [decide_eq_true_iff] at this
              have h6 := X.val a ha b hb _ (Or.inl h5)
              rw [apply_inv_self] at h6
              exact inv_eq h6
            rw [h4]
            have : (x.map g = (y.map (b⁻¹ : Perm n)).map a) ↔ ((y.map (b⁻¹ : Perm n)).map a = x.map g) :=
              ⟨Eq.symm, Eq.symm⟩
            simp only [this]
          rw [h3, ← tot_mul, ← tot_const]
          refine tot_le fun g hg' => X.cnt_ge (X.map_tuple (X.inv_mem hb) hy) (X.map_tuple (X.prods_mem r g hg') hx)
        rw [length_prods] at h2
        have h3 := Nat.mul_le_mul_left ((p + 1) ^ r) h2
        refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h3 (Nat.le_add_right _ _))
        ac_rfl
      · have h2 := tot_le (l := X.G) (f := fun _ => (p + 1) ^ r * (X.G.length * X.G.length) ^ r)
          (g := fun a => (p + 1) ^ r * ((tuples X.D k).length * X.hits r x (y.map ((X.s a b)⁻¹ : Perm n))) +
            p ^ r * (X.G.length * X.G.length) ^ r)
          (fun a ha => ih _ (X.map_tuple (X.inv_mem (X.s_mem ha hb)) hy))
        rw [tot_const, tot_add, tot_const, tot_mul, tot_mul] at h2
        simpa [hg] using h2
    have h2 := tot_le h1
    rw [tot_const, tot_add, tot_mul, tot_mul, ← hits_succ] at h2
    have h3 : tot X.G (fun b => (if !X.good y b then 1 else 0) * (X.G.length * (p ^ r * (X.G.length * X.G.length) ^ r)))
        = (X.G.filter fun b => !X.good y b).length * (X.G.length * (p ^ r * (X.G.length * X.G.length) ^ r)) := by
      rw [← tot_ite, tot_mul_right]
    rw [h3] at h2
    have h4 := X.good_ge hy hk hq
    have h5 := length_filter_add (X.good y) X.G
    have h6 : (p + 1) * (X.G.filter fun b => !X.good y b).length ≤ p * X.G.length := by
      have : (p + 1) * (X.G.filter (X.good y)).length + (p + 1) * (X.G.filter fun b => !X.good y b).length
          = p * X.G.length + X.G.length := by
        rw [← Nat.mul_add, h5, Nat.succ_mul]
      omega
    have h7 := Nat.mul_le_mul_left (p + 1) h2
    have h8 := Nat.mul_le_mul_right (X.G.length * (p ^ r * (X.G.length * X.G.length) ^ r)) h6
    calc (p + 1) ^ (r + 1) * (X.G.length * X.G.length) ^ (r + 1)
        = (p + 1) * (X.G.length * (X.G.length * ((p + 1) ^ r * (X.G.length * X.G.length) ^ r))) := by
          rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
      _ ≤ _ := h7
      _ = (p + 1) ^ (r + 1) * ((tuples X.D k).length * X.hits (r + 1) x y) +
          (p + 1) * (X.G.filter fun b => !X.good y b).length *
            (X.G.length * (p ^ r * (X.G.length * X.G.length) ^ r)) := by
          rw [Nat.mul_add, Nat.pow_succ]; ac_rfl
      _ ≤ (p + 1) ^ (r + 1) * ((tuples X.D k).length * X.hits (r + 1) x y) +
          p * X.G.length * (X.G.length * (p ^ r * (X.G.length * X.G.length) ^ r)) := Nat.add_le_add_left h8 _
      _ = _ := by
          congr 1
          rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl

end Letters

/-- The points `z, y z, …, y^L z`. -/
def seg (y : Perm n) : Nat → Fin n → List (Fin n)
  | 0, z => [z]
  | L + 1, z => z :: seg y L (y z)

theorem seg_of_path (y : Perm n) : ∀ (w : List (Fin n)) (z : Fin n),
    (z :: w).dropLast.map y = w → z :: w = seg y w.length z
  | [], _, _ => rfl
  | v :: w, z, h => by
    have h' : y z :: (v :: w).dropLast.map y = v :: w := h
    rw [List.cons.injEq] at h'
    rw [List.length_cons, seg, h'.1, ← seg_of_path y w v h'.2]

namespace Letters
variable (X : Letters n)

/-- The points of `D` whose cycle under `y` has more than `L` points. -/
def long (y : Perm n) (L : Nat) : List (Fin n) := X.D.filter fun z => decide (seg y L z).Nodup

theorem paths_le (y : Perm n) (L : Nat) :
    tot (tuples X.D (L + 1)) (fun p => if decide (p.dropLast.map y = p.tail) then 1 else 0) ≤ (X.long y L).length := by
  rw [tot_ite, ← List.length_map (f := some) (as := X.long y L)]
  have key : ∀ p ∈ (tuples X.D (L + 1)).filter (fun p => decide (p.dropLast.map y = p.tail)),
      ∃ z, p = seg y L z ∧ p.head? = some z ∧ z ∈ X.D ∧ p.Nodup := by
    intro p hp
    rw [List.mem_filter, decide_eq_true_iff, mem_tuples] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
    cases p with
    | nil => simp at h2
    | cons z w =>
      have h5 : w.length = L := by simpa using h2
      exact ⟨z, h5 ▸ seg_of_path y w z h4, rfl, h3 z (by simp), h1⟩
  refine length_le_of_inj ((nodup_tuples X.hD _).sublist List.filter_sublist) (fun p => p.head?) _ ?_ ?_
  · intro p hp
    obtain ⟨z, h1, h2, h3, h4⟩ := key p hp
    simp only [h2]
    refine List.mem_map_of_mem (List.mem_filter.2 ⟨h3, ?_⟩)
    rw [decide_eq_true_iff, ← h1]; exact h4
  · intro p hp p' hp' h
    obtain ⟨z, h1, h2, _, _⟩ := key p hp
    obtain ⟨z', h1', h2', _, _⟩ := key p' hp'
    rw [h2, h2', Option.some.injEq] at h
    rw [h1, h1', h]

/-- There is a product of `r` letters for which most points of `D` lie in cycles with more than `L` points. -/
theorem exists_long {L p q r : Nat} (hL : L ≤ X.D.length)
    (hq : (tuples X.D L).length ≤ (p + 1) * (tuples X.B L).length) (hr : q * p ^ r ≤ (p + 1) ^ r) :
    ∃ y ∈ X.prods r, q * (X.D.length - L) ≤ q * (X.long y L).length + (X.D.length - L) := by
  have hG : 0 < X.G.length := List.length_pos_iff.2 (List.ne_nil_of_mem X.one_mem)
  have hK : 0 < (X.G.length * X.G.length) ^ r := Nat.pow_pos (Nat.mul_pos hG hG)
  have hne : X.prods r ≠ [] := by
    rw [← List.length_pos_iff, length_prods]; exact hK
  refine exists_le (fun _ => q * (X.D.length - L)) (fun y => q * (X.long y L).length + (X.D.length - L)) _ hne ?_
  rw [tot_const, tot_add, tot_const, tot_mul, length_prods]
  -- all pairs of tuples that form a path
  have h1 : tot (tuples X.D (L + 1)) (fun w => X.hits r w.dropLast w.tail) ≤
      tot (X.prods r) (fun y => (X.long y L).length) := by
    simp only [hits]
    rw [tot_comm]
    exact tot_le fun y _ => X.paths_le y L
  have h2 : ∀ w ∈ tuples X.D (L + 1), (p + 1) ^ r * (X.G.length * X.G.length) ^ r ≤
      (p + 1) ^ r * ((tuples X.D L).length * X.hits r w.dropLast w.tail) +
        p ^ r * (X.G.length * X.G.length) ^ r := by
    intro w hw
    rw [mem_tuples] at hw
    refine X.hits_ge hL hq ?_ r _ ?_
    · rw [mem_tuples]
      exact ⟨hw.1.sublist (List.dropLast_sublist w), by simp [hw.2.1],
        fun z hz => hw.2.2 z ((List.dropLast_sublist w).subset hz)⟩
    · rw [mem_tuples]
      exact ⟨hw.1.sublist (List.tail_sublist w), by simp [hw.2.1],
        fun z hz => hw.2.2 z ((List.tail_sublist w).subset hz)⟩
  have h3 := tot_le h2
  rw [tot_const, tot_add, tot_const, tot_mul, tot_mul, length_tuples X.hD] at h3
  generalize hT : tot (tuples X.D (L + 1)) (fun w => X.hits r w.dropLast w.tail) = T at h1 h3
  generalize tot (X.prods r) (fun y => (X.long y L).length) = S at h1
  generalize hM : (X.G.length * X.G.length) ^ r = M at h3 hK
  generalize X.D.length - L = d at h3
  have hN := tuples_pos X.hD L hL
  generalize (tuples X.D L).length = N at h3 hN
  have hA : 0 < (p + 1) ^ r := Nat.pow_pos (by omega)
  generalize (p + 1) ^ r = A at h3 hr hA
  generalize p ^ r = C at h3 hr
  -- cancel N and A
  have h4 : d * (A * M) ≤ A * T + d * (C * M) := by
    refine Nat.le_of_mul_le_mul_left (c := N) ?_ hN
    calc N * (d * (A * M)) = N * d * (A * M) := by ac_rfl
      _ ≤ _ := h3
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  have h5 : A * (q * d * M) ≤ A * (q * T + d * M) := by
    calc A * (q * d * M) = q * (d * (A * M)) := by ac_rfl
      _ ≤ q * (A * T + d * (C * M)) := Nat.mul_le_mul_left _ h4
      _ = A * (q * T) + (q * C) * (d * M) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ A * (q * T) + A * (d * M) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
      _ = _ := by rw [Nat.mul_add]
  have h6 := Nat.le_of_mul_le_mul_left h5 hA
  have h7 := Nat.mul_le_mul_left q h1
  calc M * (q * d) = q * d * M := by ac_rfl
    _ ≤ q * T + d * M := h6
    _ ≤ _ := by rw [Nat.mul_comm d M]; exact Nat.add_le_add_right h7 _

end Letters

/-- A length `r` that is large enough in `exists_long`. -/
theorem bernoulli (p q : Nat) (_h : 1 ≤ q) : q * p ^ (q * (p + 1)) ≤ (p + 1) ^ (q * (p + 1)) := by
  have h1 : ∀ r, p ^ r * (p + r) ≤ (p + 1) ^ r * p := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc p ^ (r + 1) * (p + (r + 1)) ≤ p ^ r * ((p + r) * (p + 1)) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
            refine Nat.mul_le_mul_left _ ?_
            have h2 : (p + r) * (p + 1) = p * (p + (r + 1)) + r := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm r p]
              omega
            omega
        _ = (p ^ r * (p + r)) * (p + 1) := by ac_rfl
        _ ≤ ((p + 1) ^ r * p) * (p + 1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
  cases p with
  | zero =>
    have : q * (0 + 1) ≠ 0 := by omega
    rw [Nat.zero_pow (Nat.pos_of_ne_zero this)]; simp
  | succ p =>
    have h2 := h1 (q * (p + 1 + 1))
    have h3 : q * (p + 1) ≤ (p + 1) + q * (p + 1 + 1) := by
      rw [Nat.mul_add q (p + 1) 1]; omega
    refine Nat.le_of_mul_le_mul_right (c := p + 1) ?_ (by omega)
    calc q * (p + 1) ^ (q * (p + 1 + 1)) * (p + 1)
        = (p + 1) ^ (q * (p + 1 + 1)) * (q * (p + 1)) := by ac_rfl
      _ ≤ (p + 1) ^ (q * (p + 1 + 1)) * ((p + 1) + q * (p + 1 + 1)) := Nat.mul_le_mul_left _ h3
      _ ≤ _ := h2

/-! ### Products -/

theorem Products.mul {S : Perm n → Prop} : ∀ {j k : Nat} {g h : Perm n},
    Products S j g → Products S k h → Products S (j + k) (g * h)
  | 0, k, g, h, hg, hh => by
    have hg : g = 1 := hg
    rw [hg, one_mul, Nat.zero_add]; exact hh
  | j + 1, k, g, h, ⟨s, g', hs, hg', e⟩, hh => by
    rw [show j + 1 + k = (j + k) + 1 by omega]
    exact ⟨s, g' * h, hs, Products.mul hg' hh, by rw [e, mul_assoc]⟩

theorem Products.single {S : Perm n → Prop} {s : Perm n} (hs : S s) : Products S 1 s :=
  ⟨s, 1, hs, rfl, by simp⟩

theorem Products.mono {S : Perm n → Prop} (h1 : S 1) {j k : Nat} (h : j ≤ k) {g : Perm n}
    (hg : Products S j g) : Products S k g := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction i with
  | zero => exact hg
  | succ i ih => exact ⟨1, g, h1, ih, by simp⟩

theorem Products.inv {S : Perm n → Prop} (hi : ∀ s, S s → S s⁻¹) : ∀ {k : Nat} {g : Perm n},
    Products S k g → Products S k g⁻¹
  | 0, g, hg => by
    have hg : g = 1 := hg
    rw [hg]; rfl
  | k + 1, g, ⟨s, h, hs, hh, e⟩ => by
    rw [e, mul_inv_rev]
    exact Products.mul (Products.inv hi hh) (Products.single (hi s hs))

/-! ### Permutations that move few points -/

/-- All points outside a list of length `c` are fixed. -/
def Small (c : Nat) (u : Perm n) : Prop := ∃ s : List (Fin n), s.length = c ∧ ∀ i, i ∉ s → u i = i

theorem exists_moved {c : Nat} {u : Perm n} (hn : 0 < n) (h : ¬ Small c u) (s : List (Fin n)) (hs : s.length ≤ c) :
    ∃ i, i ∉ s ∧ u i ≠ i := by
  refine Classical.byContradiction fun h1 => h ⟨s ++ List.replicate (c - s.length) ⟨0, hn⟩, by simp; omega, ?_⟩
  intro i hi
  refine Classical.byContradiction fun h2 => h1 ⟨i, fun h3 => hi (by simp [h3]), h2⟩

theorem count_small {c : Nat} {l : List (Perm n)} (hl : l.Nodup) (h : ∀ u ∈ l, Small c u) :
    l.length ≤ n ^ (2 * c) := by
  classical
  let code : Perm n → List (Fin n) := fun u =>
    if h : Small c u then Classical.choose h ++ (Classical.choose h).map u else []
  refine length_le_pow (2 * c) hl code ?_ ?_
  · intro u hu
    have h1 := Classical.choose_spec (h u hu)
    simp only [code, h u hu, dite_true, List.length_append, List.length_map, h1.1]
    omega
  · intro u hu v hv e
    have h1 := Classical.choose_spec (h u hu)
    have h2 := Classical.choose_spec (h v hv)
    simp only [code, h u hu, h v hv, dite_true] at e
    generalize Classical.choose (h u hu) = s at h1 e
    generalize Classical.choose (h v hv) = t at h2 e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [h1.1, h2.1])
    subst e1
    apply Perm.ext
    intro i
    by_cases hi : i ∈ s
    · exact List.map_inj_left.1 e2 i hi
    · rw [h1.2 i hi, h2.2 i hi]

/-! ### Permutations that commute with a permutation with few cycles -/

def iter (y : Perm n) : Nat → Fin n → Fin n
  | 0, z => z
  | i + 1, z => iter y i (y z)

theorem iter_inj (y : Perm n) : ∀ i {a b : Fin n}, iter y i a = iter y i b → a = b
  | 0, _, _, h => h
  | i + 1, _, _, h => y.inj (iter_inj y i h)

theorem iter_comm {y c : Perm n} (h : c * y = y * c) : ∀ i z, c (iter y i z) = iter y i (c z)
  | 0, _ => rfl
  | i + 1, z => by
    have : c (y z) = y (c z) := congrArg (fun g : Perm n => g z) h
    rw [iter, iter, iter_comm h i, this]

theorem mem_seg (y : Perm n) : ∀ {L : Nat} {z x : Fin n}, x ∈ seg y L z → ∃ i, x = iter y i z
  | 0, z, x, h => ⟨0, by rw [seg, List.mem_singleton] at h; exact h⟩
  | L + 1, z, x, h => by
    rw [seg, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := mem_seg y h
      exact ⟨i + 1, hi⟩

theorem length_seg (y : Perm n) : ∀ (L : Nat) (z : Fin n), (seg y L z).length = L + 1
  | 0, _ => rfl
  | L + 1, z => by rw [seg, List.length_cons, length_seg y L]

theorem length_points {l : List (Fin n)} (hl : l.Nodup) : l.length ≤ n := by
  have := hl.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
  simpa using this

/-- Every point in a cycle with more than `L` points shares its cycle with one of at most `n / (L + 1)` points. -/
theorem exists_reps (y : Perm n) (L : Nat) : ∃ w : List (Fin n), w.length * (L + 1) ≤ n ∧
    ∀ z, (seg y L z).Nodup → ∃ v ∈ w, ∃ i j, iter y i z = iter y j v := by
  have h1 : ∀ w : List (Fin n), (w.flatMap (seg y L)).Nodup → w.length * (L + 1) ≤ n := by
    intro w hw
    rw [← length_flatMap_const (seg y L) (L + 1) w fun z _ => length_seg y L z]
    exact length_points hw
  refine Classical.byContradiction fun h => ?_
  have h2 : ∀ k, ∃ w : List (Fin n), w.length = k ∧ (w.flatMap (seg y L)).Nodup := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ k ih =>
      obtain ⟨w, hk, hw⟩ := ih
      refine Classical.byContradiction fun h3 => h ⟨w, h1 w hw, fun z hz => ?_⟩
      refine Classical.byContradiction fun h4 => h3 ⟨z :: w, by simp [hk], ?_⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hz, hw, ?_⟩
      intro a ha b hb e
      subst e
      obtain ⟨v, hv, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨i, hi⟩ := mem_seg y ha
      obtain ⟨j, hj⟩ := mem_seg y hb
      exact h4 ⟨v, hv, i, j, by rw [← hi, ← hj]⟩
  obtain ⟨w, hk, hw⟩ := h2 (n + 1)
  have h3 := h1 w hw
  rw [hk] at h3
  have := Nat.le_mul_of_pos_right (n + 1) (show 0 < L + 1 by omega)
  omega

theorem count_commuting {y : Perm n} {L c e : Nat} (hn : 0 < n) (he : n ≤ e * (L + 1)) {l : List (Perm n)}
    (hl : l.Nodup) (hy : ∀ a ∈ l, a * y = y * a)
    (hs : ∀ a ∈ l, ∀ b ∈ l, (∀ z, (seg y L z).Nodup → a z = b z) → Small c (a⁻¹ * b)) :
    l.length ≤ n ^ (2 * c) * n ^ e := by
  obtain ⟨w, hw, hr⟩ := exists_reps y L
  have h1 : w.length ≤ e := Nat.le_of_mul_le_mul_right (Nat.le_trans hw he) (Nat.succ_pos L)
  refine Nat.le_trans (length_le_of_fibre (n ^ (2 * c)) (fun a : Perm n => w.map a) (words n w.length) l hl
    (fun a _ => mem_words n _ _ (by simp)) ?_) ?_
  · intro b l' hl' h
    cases l' with
    | nil => simp
    | cons a0 l0 =>
      have h0 := h a0 (by simp)
      have h2 : ((a0 :: l0).map fun a => a0⁻¹ * a).Nodup := nodup_map hl' _ fun a _ b _ e => by
        have := congrArg (fun g => a0 * g) e
        simpa using this
      have h3 := count_small (c := c) h2 (by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
        have h4 := h a ha
        refine hs a0 h0.1 a h4.1 fun z hz => ?_
        obtain ⟨v, hv, i, j, hij⟩ := hr z hz
        have h5 : a0 v = a v := List.map_inj_left.1 (h0.2.trans h4.2.symm) v hv
        apply iter_inj y i
        rw [← iter_comm (hy a0 h0.1), ← iter_comm (hy a h4.1), hij, iter_comm (hy a0 h0.1), iter_comm (hy a h4.1), h5])
      simpa using h3
  · rw [length_words]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn h1)

/-- `S` moves every list of at most `m` distinct points to every other list of the same length. -/
def PlacesList (m : Nat) (S : Perm n → Prop) : Prop :=
  ∀ x y : List (Fin n), x.Nodup → y.Nodup → x.length = y.length → x.length ≤ m → ∃ s, S s ∧ x.map s = y

theorem map_eq_iff {l : List (Fin n)} {a b : Perm n} : l.map a = l.map b ↔ ∀ i ∈ l, a i = b i :=
  List.map_inj_left

theorem nodup_map_perm {l : List (Fin n)} (hl : l.Nodup) (a : Perm n) : (l.map a).Nodup :=
  nodup_map hl _ fun _ _ _ _ h => a.inj h

instance : Nonempty (Perm n) := ⟨1⟩

def pairs {α β : Type} (A : List α) (T : List β) : List (α × β) := A.flatMap fun a => T.map fun t => (a, t)

theorem mem_pairs {α β : Type} {A : List α} {T : List β} {q : α × β} : q ∈ pairs A T ↔ q.1 ∈ A ∧ q.2 ∈ T := by
  rw [pairs, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact ⟨ha, ht⟩
  · intro h
    exact ⟨q.1, h.1, List.mem_map.2 ⟨q.2, h.2, rfl⟩⟩

theorem nodup_pairs {α β : Type} {A : List α} {T : List β} (hA : A.Nodup) (hT : T.Nodup) : (pairs A T).Nodup := by
  rw [pairs, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro a _
    exact nodup_map hT _ (by intro s _ t _ h; simpa using h)
  · refine List.Pairwise.imp ?_ hA
    intro a b hab u hu v hv huv
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hu
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hv
    exact hab (congrArg Prod.fst huv)

theorem length_pairs {α β : Type} (A : List α) (T : List β) : (pairs A T).length = A.length * T.length := by
  rw [pairs, length_flatMap_const _ T.length]
  intro a _; simp

/-- The number of products grows as long as few products of the same length agree on the long cycles of `y`. -/
theorem growth {S : Perm n → Prop} {m : Nat} (hm : PlacesList m S) (hi : ∀ s, S s → S s⁻¹)
    {F : List (Fin n)} (hF : F.Nodup) (hFm : F.length ≤ m)
    {T : List (Perm n)} (hT : T.Nodup) (hTF : ∀ t ∈ T, (∀ i ∈ F, t i ∈ F) ∧ ∀ i, i ∉ F → t i = i)
    {y : Perm n} {r : Nat} (hy : Products S r y) (hyF : ∀ i ∈ F, y i = i)
    {L c e l : Nat} (hn : 0 < n) (he : n ≤ e * (L + 1))
    (H : ∀ a b, Products S l a → Products S l b → (∀ z, (seg y L z).Nodup → a z = b z) → Small c (a⁻¹ * b))
    {A A' : List (Perm n)} (hA : A.Nodup) (hA' : ∀ a ∈ A, Products S l a)
    (hB : ∀ a, Products S (1 + (((1 + l) + r + (l + 1)) + r)) a → a ∈ A') :
    A.length * T.length ≤ n ^ (2 * c) * n ^ e * A'.length := by
  classical
  -- a letter that moves the set `a F` back to `F`, chosen from the set only
  let g : (Fin n → Prop) → Perm n := fun G => Classical.epsilon fun s => S s ∧ ∀ p, s p ∈ F → G p
  have hg : ∀ a : Perm n, S (g fun p => p ∈ F.map a) ∧ ∀ p, g (fun p => p ∈ F.map a) p ∈ F → p ∈ F.map a := by
    intro a
    refine Classical.epsilon_spec (p := fun s : Perm n => S s ∧ ∀ p, s p ∈ F → p ∈ F.map a) ?_
    obtain ⟨s, hs, e⟩ := hm (F.map a) F (nodup_map_perm hF a) hF (by simp) (by simpa using hFm)
    refine ⟨s, hs, fun p hp => ?_⟩
    have h1 : F.map (s * a) = F.map (1 : Perm n) := by
      have h2 : F.map (1 : Perm n) = F := List.map_id F
      rw [h2]
      rw [List.map_map] at e
      exact e
    have h2 := map_eq_iff.1 h1 (s p) hp
    exact List.mem_map.2 ⟨s p, hp, s.inj h2⟩
  -- a letter with given values on `F`, chosen from these values only
  let σ : List (Fin n) → Perm n := fun h => Classical.epsilon fun s => S s ∧ F.map s = h
  have hσ : ∀ a : Perm n, S (σ (F.map a)) ∧ F.map (σ (F.map a)) = F.map a := by
    intro a
    exact Classical.epsilon_spec (p := fun s : Perm n => S s ∧ F.map s = F.map a)
      (hm F (F.map a) hF (nodup_map_perm hF a) (by simp) hFm)
  let x : Perm n → Perm n := fun a => g (fun p => p ∈ F.map a) * a
  let w : Perm n → Perm n := fun a => x a * y * (x a)⁻¹ * y⁻¹
  have hx : ∀ a, ∀ z ∈ F, (x a)⁻¹ z ∈ F := by
    intro a z hz
    have h1 : g (fun p => p ∈ F.map a) (a ((x a)⁻¹ z)) = z := apply_inv_self (x a) z
    have h2 := (hg a).2 (a ((x a)⁻¹ z)) (by rw [h1]; exact hz)
    obtain ⟨i, hi, e⟩ := List.mem_map.1 h2
    rw [← a.inj e]; exact hi
  have hw : ∀ a, ∀ z ∈ F, w a z = z := by
    intro a z hz
    have h1 : y⁻¹ z = z := inv_eq (hyF z hz)
    have h2 : y ((x a)⁻¹ z) = (x a)⁻¹ z := hyF _ (hx a z hz)
    show x a (y ((x a)⁻¹ (y⁻¹ z))) = z
    rw [h1, h2, apply_inv_self]
  let Φ : Perm n × Perm n → Perm n := fun q => σ (F.map (q.1 * q.2)) * w q.1
  have hΦ : ∀ q, F.map (Φ q) = F.map (q.1 * q.2) := by
    intro q
    rw [← (hσ (q.1 * q.2)).2, map_eq_iff]
    intro i hi
    show σ (F.map (q.1 * q.2)) (w q.1 i) = _
    rw [hw q.1 i hi]
  -- the image of `F` as a set
  have hset : ∀ a : Perm n, ∀ t ∈ T, (fun p => p ∈ F.map (a * t)) = fun p => p ∈ F.map a := by
    intro a t ht
    funext p
    apply propext
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      exact List.mem_map.2 ⟨t i, (hTF t ht).1 i hi, rfl⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      refine List.mem_map.2 ⟨t⁻¹ i, ?_, by simp⟩
      refine Classical.byContradiction fun h1 => ?_
      have h2 := (hTF t ht).2 _ h1
      rw [apply_inv_self] at h2
      rw [← h2] at h1; exact h1 hi
  rw [← length_pairs]
  refine length_le_of_fibre _ Φ A' _ (nodup_pairs hA hT) ?_ ?_
  · intro q hq
    have h1 := mem_pairs.1 hq
    apply hB
    have h2 : Products S (1 + l) (x q.1) := (Products.single (hg q.1).1).mul (hA' _ h1.1)
    have h3 : Products S (l + 1) (x q.1)⁻¹ := (hA' _ h1.1).inv hi |>.mul ((Products.single (hg q.1).1).inv hi)
    exact (Products.single (hσ _).1).mul (((h2.mul hy).mul h3).mul (hy.inv hi))
  · intro φ l' hl' h
    cases l' with
    | nil => simp
    | cons q0 l0 =>
      have h0 := h q0 (by simp)
      have h01 := mem_pairs.1 h0.1
      -- the data that are determined by `φ`
      have key : ∀ q ∈ q0 :: l0, F.map (q.1 * q.2) = F.map (q0.1 * q0.2) ∧
          g (fun p => p ∈ F.map q.1) = g (fun p => p ∈ F.map q0.1) ∧
          x q.1 * y * (x q.1)⁻¹ = x q0.1 * y * (x q0.1)⁻¹ := by
        intro q hq
        have h1 := h q hq
        have h11 := mem_pairs.1 h1.1
        have e1 : F.map (q.1 * q.2) = F.map (q0.1 * q0.2) := by rw [← hΦ, ← hΦ, h1.2, h0.2]
        have e2 : (fun p => p ∈ F.map q.1) = fun p => p ∈ F.map q0.1 := by
          rw [← hset q.1 q.2 h11.2, ← hset q0.1 q0.2 h01.2, e1]
        refine ⟨e1, by rw [e2], ?_⟩
        have e3 : σ (F.map (q.1 * q.2)) * w q.1 = σ (F.map (q0.1 * q0.2)) * w q0.1 := h1.2.trans h0.2.symm
        rw [e1] at e3
        have e4 : w q.1 = w q0.1 := by
          have := congrArg (fun u => (σ (F.map (q0.1 * q0.2)))⁻¹ * u) e3
          simpa using this
        have e5 := congrArg (fun u => u * y) e4
        simpa [w, mul_assoc] using e5
      have h2 : ((q0 :: l0).map fun q => q0.1⁻¹ * q.1).Nodup := by
        refine nodup_map hl' _ fun p hp q hq e => ?_
        have e1 : p.1 = q.1 := by
          have := congrArg (fun u => q0.1 * u) e
          simpa using this
        have e2 := (key p hp).1.trans (key q hq).1.symm
        rw [e1, map_eq_iff] at e2
        refine Prod.ext e1 (Perm.ext fun i => ?_)
        by_cases hi : i ∈ F
        · exact q.1.inj (e2 i hi)
        · rw [(hTF _ (mem_pairs.1 (h p hp).1).2).2 i hi, (hTF _ (mem_pairs.1 (h q hq).1).2).2 i hi]
      have h3 := count_commuting (y := y) (L := L) (c := c) hn he h2 ?_ ?_
      · simpa using h3
      · intro u hu
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
        have h4 := (key q hq).2
        have e1 : x q.1 = x q0.1 * (q0.1⁻¹ * q.1) := by
          show g _ * q.1 = g _ * q0.1 * (q0.1⁻¹ * q.1)
          rw [h4.1, mul_assoc, mul_inv_cancel_left]
        generalize q0.1⁻¹ * q.1 = u at e1
        rw [e1] at h4
        have h5 : u * y * u⁻¹ = y := by
          have := congrArg (fun v => (x q0.1)⁻¹ * v * x q0.1) h4.2
          simpa [mul_assoc] using this
        calc u * y = (u * y * u⁻¹) * u := by simp [mul_assoc]
          _ = y * u := by rw [h5]
      · intro u hu v hv huv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
        have h4 := H p.1 q.1 (hA' _ (mem_pairs.1 (h p hp).1).1) (hA' _ (mem_pairs.1 (h q hq).1).1)
          (fun z hz => q0.1⁻¹.inj (huv z hz))
        have e1 : (q0.1⁻¹ * p.1)⁻¹ * (q0.1⁻¹ * q.1) = p.1⁻¹ * q.1 := by
          rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        rw [e1]; exact h4

/-- All permutations of the points of `F`. -/
def permsOf : List (Fin n) → List (Perm n)
  | [] => [1]
  | z :: F => (z :: F).flatMap fun w => (permsOf F).map fun a => swap z w * a

theorem permsOf_spec : ∀ (F : List (Fin n)), F.Nodup → ∀ t ∈ permsOf F, (∀ i ∈ F, t i ∈ F) ∧ ∀ i, i ∉ F → t i = i
  | [], _, t, h => by
    rw [permsOf, List.mem_singleton] at h; subst h; simp
  | z :: F, hF, t, h => by
    rw [permsOf, List.mem_flatMap] at h
    obtain ⟨w, hw, h⟩ := h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    rw [List.nodup_cons] at hF
    have ih := permsOf_spec F hF.2 a ha
    have h1 : ∀ i ∈ z :: F, swap z w i ∈ z :: F := by
      intro i hi
      rw [swap_apply]
      by_cases h2 : i = z
      · rw [ite_eq_left h2]; exact hw
      · rw [ite_eq_right h2]
        by_cases h3 : i = w
        · rw [ite_eq_left h3]; simp
        · rw [ite_eq_right h3]; exact hi
    constructor
    · intro i hi
      refine h1 _ ?_
      by_cases h2 : i = z
      · subst h2; rw [ih.2 i hF.1]; simp
      · exact List.mem_cons_of_mem _ (ih.1 i ((List.mem_cons.1 hi).resolve_left h2))
    · intro i hi
      rw [mul_apply, ih.2 i fun h => hi (by simp [h])]
      exact swap_other (fun h => hi (by simp [h])) (fun h => hi (h ▸ hw))

theorem nodup_permsOf : ∀ (F : List (Fin n)), F.Nodup → (permsOf F).Nodup
  | [], _ => by simp [permsOf]
  | z :: F, hF => by
    have hF' := List.nodup_cons.1 hF
    rw [permsOf, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro w _
      refine nodup_map (nodup_permsOf F hF'.2) _ fun a _ b _ e => ?_
      have := congrArg (fun u => swap z w * u) e
      simpa [← mul_assoc] using this
    · refine List.Pairwise.imp ?_ hF
      intro v w hvw s hs t ht e
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      have h1 := congrArg (fun u : Perm n => u z) e
      simp only [mul_apply, (permsOf_spec F hF'.2 a ha).2 z hF'.1, (permsOf_spec F hF'.2 b hb).2 z hF'.1,
        swap_left] at h1
      exact hvw h1

theorem length_permsOf (z : Fin n) (F : List (Fin n)) :
    (permsOf (z :: F)).length = (F.length + 1) * (permsOf F).length := by
  rw [permsOf, length_flatMap_const _ (permsOf F).length _ (by intro w _; simp)]
  simp

theorem permsOf_pos : ∀ F : List (Fin n), 0 < (permsOf F).length
  | [] => by simp [permsOf]
  | z :: F => by rw [length_permsOf]; exact Nat.mul_pos (by omega) (permsOf_pos F)

theorem permsOf_ge (a : Nat) : ∀ (b : Nat) (F : List (Fin n)), a + b ≤ F.length → a ^ b ≤ (permsOf F).length
  | 0, F, _ => by rw [Nat.pow_zero]; exact permsOf_pos F
  | b + 1, [], h => by simp at h
  | b + 1, z :: F, h => by
    rw [List.length_cons] at h
    rw [length_permsOf, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (permsOf_ge a b F (by omega))

/-- The lengths in the iteration of `growth`. -/
def len (r : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => 1 + (((1 + len r i) + r + (len r i + 1)) + r)

theorem len_mono (r : Nat) {i j : Nat} (h : i ≤ j) : len r i ≤ len r j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [len]; omega

theorem exists_small_support {S : Perm n → Prop} {m : Nat} (hm : PlacesList m S) (h1 : S 1)
    (hi : ∀ s, S s → S s⁻¹) {F : List (Fin n)} (hF : F.Nodup) (hFm : F.length ≤ m)
    {y : Perm n} {r : Nat} (hy : Products S r y) (hyF : ∀ i ∈ F, y i = i)
    {L c e I : Nat} (hn : 2 ≤ n) (he : n ≤ e * (L + 1))
    (hT : n ^ (2 * c) * n ^ e * n ^ c ≤ (permsOf F).length) (hI : n < c * I) :
    ∃ u, Products S (len r I + len r I) u ∧ ¬ Small c u ∧ ∀ z, (seg y L z).Nodup → u z = z := by
  refine Classical.byContradiction fun hno => ?_
  -- without such an element the number of products grows too much
  have H : ∀ i, i ≤ I → ∀ a b, Products S (len r i) a → Products S (len r i) b →
      (∀ z, (seg y L z).Nodup → a z = b z) → Small c (a⁻¹ * b) := by
    intro i hiI a b ha hb hab
    refine Classical.byContradiction fun h => hno ⟨a⁻¹ * b, ?_, h, fun z hz => ?_⟩
    · exact ((ha.inv hi).mono h1 (len_mono r hiI)).mul (hb.mono h1 (len_mono r hiI))
    · rw [mul_apply, ← hab z hz, inv_apply_self]
  have key : ∀ i, i ≤ I → ∃ A : List (Perm n), A.Nodup ∧ (∀ a, a ∈ A ↔ Products S (len r i) a) ∧
      n ^ (c * i) ≤ A.length := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨A, hA, hA'⟩ := exists_perms (Products S (len r 0))
      refine ⟨A, hA, hA', ?_⟩
      have : (1 : Perm n) ∈ A := (hA' 1).2 rfl
      rw [Nat.mul_zero, Nat.pow_zero]
      exact List.length_pos_iff.2 (List.ne_nil_of_mem this)
    | succ i ih =>
      intro hiI
      obtain ⟨A, hA, hA', hl⟩ := ih (by omega)
      obtain ⟨B, hB, hB'⟩ := exists_perms (Products S (len r (i + 1)))
      refine ⟨B, hB, hB', ?_⟩
      have h2 := growth hm hi hF hFm (nodup_permsOf F hF) (permsOf_spec F hF) hy hyF (c := c) (by omega) he
        (H i (by omega)) hA (fun a ha => (hA' a).1 ha) (fun a ha => (hB' a).2 ha)
      have h3 : 0 < n ^ (2 * c) * n ^ e := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      refine Nat.le_of_mul_le_mul_left (c := n ^ (2 * c) * n ^ e) ?_ h3
      calc n ^ (2 * c) * n ^ e * n ^ (c * (i + 1))
          = n ^ (c * i) * (n ^ (2 * c) * n ^ e * n ^ c) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ac_rfl
        _ ≤ A.length * (permsOf F).length := Nat.mul_le_mul hl hT
        _ ≤ _ := h2
  obtain ⟨A, hA, _, hl⟩ := key I (Nat.le_refl _)
  have h2 := Nat.le_trans hl (length_perms hA)
  exact absurd h2 (Nat.not_le.2 (Nat.pow_lt_pow_right (by omega) hI))

/-! ### Products of transpositions -/

/-- The product of the transpositions in a list of pairs. -/
def sw : List (Fin n × Fin n) → Perm n
  | [] => 1
  | q :: P => swap q.1 q.2 * sw P

def flat (P : List (Fin n × Fin n)) : List (Fin n) := P.flatMap fun q => [q.1, q.2]

def mapPairs (a : Perm n) (P : List (Fin n × Fin n)) : List (Fin n × Fin n) := P.map fun q => (a q.1, a q.2)

theorem flat_cons (q : Fin n × Fin n) (P : List (Fin n × Fin n)) : flat (q :: P) = q.1 :: q.2 :: flat P := rfl
theorem flat_append (P Q : List (Fin n × Fin n)) : flat (P ++ Q) = flat P ++ flat Q := by
  simp [flat]
theorem flat_mapPairs (a : Perm n) : ∀ P : List (Fin n × Fin n), flat (mapPairs a P) = (flat P).map a
  | [] => rfl
  | q :: P => by
    show flat ((a q.1, a q.2) :: mapPairs a P) = _
    rw [flat_cons, flat_cons, flat_mapPairs a P]; rfl
theorem length_flat (P : List (Fin n × Fin n)) : (flat P).length = 2 * P.length := by
  rw [flat, length_flatMap_const _ 2 _ (by intro q _; rfl), Nat.mul_comm]

theorem sw_append : ∀ P Q : List (Fin n × Fin n), sw (P ++ Q) = sw P * sw Q
  | [], Q => by simp [sw]
  | q :: P, Q => by rw [List.cons_append, sw, sw, sw_append P Q, mul_assoc]

theorem sw_conj (a : Perm n) : ∀ P : List (Fin n × Fin n), a * sw P * a⁻¹ = sw (mapPairs a P)
  | [] => by simp [sw, mapPairs]
  | q :: P => by
    show _ = swap (a q.1) (a q.2) * sw (mapPairs a P)
    rw [← sw_conj a P, ← conj_swap, sw]
    simp [mul_assoc]

theorem sw_inv : ∀ P : List (Fin n × Fin n), (sw P)⁻¹ = sw P.reverse
  | [] => rfl
  | q :: P => by
    rw [sw, mul_inv_rev, swap_inv, List.reverse_cons, sw_append, sw_inv P]
    simp [sw]

theorem flat_inj : ∀ P Q : List (Fin n × Fin n), flat P = flat Q → P = Q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [flat] at h
  | _ :: _, [], h => by simp [flat] at h
  | p :: P, q :: Q, h => by
    rw [flat_cons, flat_cons, List.cons.injEq, List.cons.injEq] at h
    rw [flat_inj P Q h.2.2, Prod.ext h.1 h.2.1]

theorem exists_mapPairs {P Q : List (Fin n × Fin n)} (hP : (flat P).Nodup) (hQ : (flat Q).Nodup)
    (h : P.length = Q.length) : ∃ a : Perm n, mapPairs a P = Q := by
  obtain ⟨a, ha, _⟩ := exists_map (flat P) (flat Q) hP hQ (by rw [length_flat, length_flat, h])
  exact ⟨a, flat_inj _ _ (by rw [flat_mapPairs, ha])⟩

theorem exists_pairs : ∀ (k : Nat) (X : List (Fin n)), X.length = 2 * k →
    ∃ P : List (Fin n × Fin n), P.length = k ∧ flat P = X
  | 0, X, h => ⟨[], rfl, (List.length_eq_zero_iff.1 (by simpa using h)).symm⟩
  | k + 1, [], h => by simp at h
  | k + 1, [_], h => by simp at h; omega
  | k + 1, x :: y :: X, h => by
    obtain ⟨P, h1, h2⟩ := exists_pairs k X (by simp at h; omega)
    exact ⟨(x, y) :: P, by simp [h1], by rw [flat_cons, h2]⟩

/-- Conjugates of `g` are products of `k` letters. -/
def Conj (S : Perm n → Prop) (k : Nat) (g : Perm n) : Prop := ∀ a : Perm n, Products S k (a * g * a⁻¹)

theorem Conj.mul {S : Perm n → Prop} {j k : Nat} {g h : Perm n} (hg : Conj S j g) (hh : Conj S k h) :
    Conj S (j + k) (g * h) := fun a => by
  have := (hg a).mul (hh a)
  simpa [mul_assoc] using this
theorem Conj.conj {S : Perm n → Prop} {k : Nat} {g : Perm n} (hg : Conj S k g) (b : Perm n) :
    Conj S k (b * g * b⁻¹) := fun a => by
  have := hg (a * b)
  simpa [mul_assoc] using this
theorem Conj.self {S : Perm n → Prop} {k : Nat} {g : Perm n} (hg : Conj S k g) : Products S k g := by
  simpa using hg 1
theorem Conj.mono {S : Perm n → Prop} (h1 : S 1) {j k : Nat} (h : j ≤ k) {g : Perm n} (hg : Conj S j g) :
    Conj S k g := fun a => (hg a).mono h1 h

/-- A permutation that moves many points maps some set of `j` points to a disjoint set. -/
theorem exists_disjoint {c : Nat} {u : Perm n} (hn : 0 < n) (h : ¬ Small c u) : ∀ j, 3 * j ≤ c →
    ∃ X : List (Fin n), X.length = j ∧ X.Nodup ∧ ∀ x ∈ X, ∀ y ∈ X, u x ≠ y
  | 0, _ => ⟨[], rfl, List.nodup_nil, by simp⟩
  | j + 1, hj => by
    obtain ⟨X, h1, h2, h3⟩ := exists_disjoint hn h j (by omega)
    obtain ⟨a, ha, hu⟩ := exists_moved hn h (X ++ X.map u ++ X.map (u⁻¹ : Perm n)) (by simp [h1]; omega)
    simp only [List.mem_append, not_or] at ha
    refine ⟨a :: X, by simp [h1], List.nodup_cons.2 ⟨ha.1.1, h2⟩, ?_⟩
    intro x hx y hy e
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · rw [hx', hy'] at e; exact hu e
    · exact ha.2 (List.mem_map.2 ⟨y, hy', ((eq_inv e).symm.trans hx')⟩)
    · exact ha.1.2 (List.mem_map.2 ⟨x, hx', e.trans hy'⟩)
    · exact h3 x hx' y hy' e

/-- Products of `2 k` disjoint transpositions are products of two conjugates of `u` and `u⁻¹`. -/
theorem conj_block {S : Perm n → Prop} (hi : ∀ s, S s → S s⁻¹) {c l : Nat} {u : Perm n} (hn : 0 < n)
    (h : ¬ Small c u) (hu : Conj S l u) (k : Nat) (hk : 6 * k ≤ c) (Q : List (Fin n × Fin n))
    (hQ : (flat Q).Nodup) (hl : Q.length = 2 * k) : Conj S (l + l) (sw Q) := by
  have main : ∀ Q : List (Fin n × Fin n), (flat Q).Nodup → Q.length = 2 * k → Products S (l + l) (sw Q) := by
    intro Q hQ hl
    obtain ⟨X, h1, h2, h3⟩ := exists_disjoint hn h (2 * k) (by omega)
    obtain ⟨P, h4, h5⟩ := exists_pairs k X h1
    have h6 : (flat (mapPairs u P ++ P.reverse)).Nodup := by
      rw [flat_append, flat_mapPairs, h5, List.nodup_append]
      have h7 : (flat P.reverse).Perm X := by
        rw [← h5]; exact List.Perm.flatMap_right _ (List.reverse_perm P)
      refine ⟨nodup_map_perm h2 u, h7.symm.nodup h2, ?_⟩
      intro x hx y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact h3 z hz y (h7.subset hy)
    obtain ⟨a, ha⟩ := exists_mapPairs h6 hQ (by simp [mapPairs, h4, hl]; omega)
    have h8 := (hu a).mul ((hu (a * sw P)).inv hi)
    rw [← ha, ← sw_conj, sw_append, ← sw_conj, ← sw_inv]
    simpa [mul_assoc] using h8
  intro a
  rw [sw_conj]
  exact main _ (by rw [flat_mapPairs]; exact nodup_map_perm hQ a) (by simpa [mapPairs] using hl)

theorem flat_sublist {P Q : List (Fin n × Fin n)} (h : List.Sublist P Q) : List.Sublist (flat P) (flat Q) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih => exact (ih.cons _).cons _
  | cons_cons a _ ih => exact (ih.cons_cons _).cons_cons _

/-- Products of an even number of disjoint transpositions. -/
theorem conj_even {S : Perm n → Prop} (h1 : S 1) (hi : ∀ s, S s → S s⁻¹) {c l : Nat} {u : Perm n} (hn : 0 < n)
    (h : ¬ Small c u) (hu : Conj S l u) (k : Nat) (hk : 6 * k ≤ c) : ∀ (J : Nat) (Q : List (Fin n × Fin n)),
    (flat Q).Nodup → Q.length % 2 = 0 → Q.length ≤ 2 * k * J → Conj S (J * (l + l)) (sw Q)
  | 0, Q, _, _, h3 => by
    have : Q = [] := List.length_eq_zero_iff.1 (by simpa using h3)
    subst this
    intro a
    simp only [sw, mul_one, mul_inv, Nat.zero_mul]
    rfl
  | J + 1, Q, hQ, h2, h3 => by
    have e : Q = Q.take (2 * k) ++ Q.drop (2 * k) := (List.take_append_drop _ _).symm
    have h4 : (Q.take (2 * k)).length = 2 * (min (2 * k) Q.length / 2) := by
      rw [List.length_take]; omega
    have h5 := conj_block hi hn h hu _ (by omega) (Q.take (2 * k))
      (hQ.sublist (flat_sublist (List.take_sublist _ _))) h4
    have h6 := conj_even h1 hi hn h hu k hk J (Q.drop (2 * k))
      (hQ.sublist (flat_sublist (List.drop_sublist _ _))) (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; rw [Nat.mul_succ] at h3; omega)
    rw [e, sw_append, Nat.succ_mul, Nat.add_comm]
    exact h5.mul h6

theorem iter_add (g : Perm n) (i : Nat) : ∀ (j : Nat) (z : Fin n), iter g (i + j) z = iter g i (iter g j z)
  | 0, _ => rfl
  | j + 1, z => iter_add g i j (g z)
theorem iter_iter (g : Perm n) (i j : Nat) (z : Fin n) : iter g i (iter g j z) = iter g j (iter g i z) := by
  rw [← iter_add, ← iter_add, Nat.add_comm]
theorem iter_surj (g : Perm n) : ∀ (j : Nat) (z : Fin n), ∃ w, iter g j w = z
  | 0, z => ⟨z, rfl⟩
  | j + 1, z => by
    obtain ⟨w, hw⟩ := iter_surj g j z
    exact ⟨g⁻¹ w, by rw [iter, apply_inv_self, hw]⟩

/-- Every permutation is a product of two involutions. -/
theorem exists_involutions (g : Perm n) : ∃ a b : Perm n, a * a = 1 ∧ b * b = 1 ∧ g = a * b := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, 1, by simp, by simp, Perm.ext fun i => i.elim0⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let Same : Fin n → Fin n → Prop := fun x z => ∃ i j, iter g i x = iter g j z
  have symm : ∀ {x z}, Same x z → Same z x := fun ⟨i, j, h⟩ => ⟨j, i, h.symm⟩
  have trans : ∀ {x z w}, Same x z → Same z w → Same x w := by
    rintro x z w ⟨i, j, h⟩ ⟨i', j', h'⟩
    exact ⟨i' + i, j + j', by rw [iter_add, h, iter_iter, h', iter_add]⟩
  let r : Fin n → Fin n := fun x => Classical.epsilon (Same x)
  have hr : ∀ x, Same x (r x) := fun x => Classical.epsilon_spec (p := Same x) ⟨x, 0, 0, rfl⟩
  have hr' : ∀ x z, Same x z → r x = r z := by
    intro x z h
    have : Same x = Same z := funext fun w => propext ⟨fun h' => trans (symm h) h', fun h' => trans h h'⟩
    show Classical.epsilon (Same x) = Classical.epsilon (Same z)
    rw [this]
  let B : Fin n → Fin n → Prop := fun x w => ∃ i j, iter g i x = iter g j (r x) ∧ iter g j w = iter g i (r x)
  have exB : ∀ x, ∃ w, B x w := by
    intro x
    obtain ⟨i, j, h⟩ := hr x
    obtain ⟨w, hw⟩ := iter_surj g j (iter g i (r x))
    exact ⟨w, i, j, h, hw⟩
  have uniq : ∀ {x w w'}, B x w → B x w' → w = w' := by
    rintro x w w' ⟨i, j, h1, h2⟩ ⟨i', j', h3, h4⟩
    apply iter_inj g (j' + j)
    rw [iter_add, h2, iter_iter, ← h3, iter_iter, h1, iter_iter, ← h4, ← iter_add, Nat.add_comm j j']
  have hB : ∀ {x w}, B x w → r w = r x := by
    rintro x w ⟨i, j, _, h2⟩
    rw [hr' w (r x) ⟨j, i, h2⟩, ← hr' x (r x) (hr x)]
  have symB : ∀ {x w}, B x w → B w x := by
    intro x w h
    have h0 := hB h
    obtain ⟨i, j, h1, h2⟩ := h
    exact ⟨j, i, by rw [h0]; exact h2, by rw [h0]; exact h1⟩
  let f : Fin n → Fin n := fun x => Classical.choose (exB x)
  have hf : ∀ x, B x (f x) := fun x => Classical.choose_spec (exB x)
  have hff : ∀ x, f (f x) = x := fun x => uniq (hf (f x)) (symB (hf x))
  let b : Perm n := ⟨f, f, hff, hff⟩
  have hb : b * b = 1 := Perm.ext hff
  refine ⟨g * b, b, ?_, hb, ?_⟩
  · apply Perm.ext
    intro x
    show g (f (g (f x))) = x
    have h0 := hB (hf x)
    have h1 : B (g (f x)) (g⁻¹ x) := by
      have h2 : r (g (f x)) = r x := by
        rw [← h0]; exact hr' _ _ ⟨0, 1, rfl⟩
      obtain ⟨i, j, h3, h4⟩ := hf x
      refine ⟨j, i + 1, ?_, ?_⟩
      · rw [h2, ← iter_comm (y := g) (c := g) rfl, h4, iter_comm (y := g) (c := g) rfl]; rfl
      · rw [h2, iter, apply_inv_self]; exact h3
    rw [uniq (hf _) h1, apply_inv_self]
  · rw [mul_assoc, hb, mul_one]

/-- Every involution is a product of disjoint transpositions. -/
theorem involution_eq_sw : ∀ (k : Nat) (s : List (Fin n)), s.length ≤ k → ∀ b : Perm n, b * b = 1 →
    (∀ i, b i ≠ i → i ∈ s) → ∃ P, (flat P).Nodup ∧ (∀ p ∈ flat P, b p ≠ p) ∧ b = sw P := by
  intro k
  induction k with
  | zero =>
    intro s hs b _ h
    refine ⟨[], List.nodup_nil, by simp [flat], Perm.ext fun i => ?_⟩
    refine Classical.byContradiction fun h1 => ?_
    have := h i h1
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hs)] at this
    simp at this
  | succ k ih =>
    intro s hs b hb h
    by_cases hx : ∃ x, b x ≠ x
    · obtain ⟨x, hx⟩ := hx
      have hbb : ∀ i, b (b i) = i := fun i => congrArg (fun u : Perm n => u i) hb
      have h1 : ∀ i, i ≠ x → i ≠ b x → (swap x (b x) * b) i = b i := by
        intro i h2 h3
        refine swap_other (fun e => h3 ?_) (fun e => h2 (b.inj e))
        rw [← e, hbb]
      have h2 : (swap x (b x) * b) x = x := swap_right x (b x)
      have h3 : (swap x (b x) * b) (b x) = b x := by
        rw [mul_apply, hbb, swap_left]
      have h4 : ∀ i, (swap x (b x) * b) i ≠ i → i ≠ x ∧ i ≠ b x := fun i hi =>
        ⟨fun e => hi (by rw [e]; exact h2), fun e => hi (by rw [e]; exact h3)⟩
      obtain ⟨P, h5, h6, h7⟩ := ih (s.erase x) (by
          rw [List.length_erase_of_mem (h x hx)]; omega) (swap x (b x) * b) (by
          apply Perm.ext
          intro i
          rw [mul_apply (swap x (b x) * b), one_apply]
          by_cases e1 : i = x
          · rw [e1, h2, h2]
          · by_cases e2 : i = b x
            · rw [e2, h3, h3]
            · rw [h1 i e1 e2, h1 (b i) (fun e => e2 (by rw [← e, hbb])) (fun e => e1 (b.inj e)), hbb]) (by
          intro i hi
          have h8 := h4 i hi
          rw [h1 i h8.1 h8.2] at hi
          exact (List.mem_erase_of_ne h8.1).2 (h i hi))
      refine ⟨(x, b x) :: P, ?_, ?_, ?_⟩
      · rw [flat_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, fun h8 => (h4 _ (h6 _ h8)).2 rfl, h5⟩
        rw [List.mem_cons]
        rintro (h8 | h8)
        · exact hx h8.symm
        · exact (h4 _ (h6 _ h8)).1 rfl
      · intro p hp
        rw [flat_cons, List.mem_cons, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hx
        · show b (b x) ≠ b x
          rw [hbb]; exact fun e => hx e.symm
        · have h8 := h4 p (h6 p hp)
          rw [← h1 p h8.1 h8.2]; exact h6 p hp
      · show b = swap x (b x) * sw P
        rw [← h7, ← mul_assoc, swap_mul_self, one_mul]
    · refine ⟨[], List.nodup_nil, by simp [flat], Perm.ext fun i => ?_⟩
      exact Classical.byContradiction fun h1 => hx ⟨i, h1⟩

/-- If the conjugates of a permutation that moves enough points are short products, then all products are short.
No sign of permutations is used. -/
theorem bounded_of_conj {S : Perm n → Prop} (h1 : S 1) (hi : ∀ s, S s → S s⁻¹) {c l : Nat} {u : Perm n} (hn : 0 < n)
    (h : ¬ Small c u) (hu : Conj S l u) {k J : Nat} (hk : 6 * k ≤ c) (hk0 : 1 ≤ k) (hJ : n ≤ 2 * k * J) :
    ∀ j g, Products S j g → Products S (24 * (J * (l + l)) + 1) g := by
  have even := conj_even h1 hi hn h hu k hk J
  generalize J * (l + l) = M at even
  have hJ0 : 2 ≤ 2 * k * J := by
    cases J with
    | zero => simp at hJ; omega
    | succ J => rw [Nat.mul_succ]; omega
  -- a fixed transposition
  obtain ⟨p0, _, hp0⟩ := exists_moved hn h [] (by simp)
  generalize u p0 = q0 at hp0
  have two : ∀ p q p' q' : Fin n, [p, q, p', q'].Nodup → Conj S M (swap p q * swap p' q') := by
    intro p q p' q' hd
    have := even [(p, q), (p', q')] hd (by simp) (by simpa using hJ0)
    simpa [sw] using this
  have single : ∀ p q : Fin n, p ≠ q → Conj S (M + M) (swap p q * swap p0 q0) := by
    intro p q hpq
    obtain ⟨p1, hp1, _⟩ := exists_moved hn h [p, q, p0, q0] (by simp; omega)
    obtain ⟨q1, hq1, _⟩ := exists_moved hn h [p1, p, q, p0, q0] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp1 hq1
    have e : swap p q * swap p0 q0 = (swap p q * swap p1 q1) * (swap p1 q1 * swap p0 q0) := by
      rw [mul_assoc, ← mul_assoc (swap p1 q1), swap_mul_self, one_mul]
    rw [e]
    refine (two p q p1 q1 ?_).mul (two p1 q1 p0 q0 ?_)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨hpq, fun e => hp1.1 e.symm, fun e => hq1.2.1 e.symm⟩,
        ⟨fun e => hp1.2.1 e.symm, fun e => hq1.2.2.1 e.symm⟩, fun e => hq1.1 e.symm⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨fun e => hq1.1 e.symm, hp1.2.2.1, hp1.2.2.2⟩, ⟨hq1.2.2.2.1, hq1.2.2.2.2⟩, fun e => hp0 e.symm⟩
  have hτ := swap_mul_self p0 q0
  generalize swap p0 q0 = τ at single hτ
  have hττ : ∀ g : Perm n, g * τ * τ = g := fun g => by rw [mul_assoc, hτ, mul_one]
  have hτi : τ⁻¹ = τ := by
    have := congrArg (fun g => τ⁻¹ * g) hτ
    simpa using this.symm
  -- involutions
  have inv : ∀ b : Perm n, b * b = 1 → Conj S (3 * M) b ∨ Conj S (3 * M) (b * τ) := by
    intro b hb
    obtain ⟨P, hP, _, rfl⟩ := involution_eq_sw n (List.finRange n) (by simp) b hb fun i _ => List.mem_finRange i
    have hlen : 2 * P.length ≤ n := by rw [← length_flat]; exact length_points hP
    rcases Nat.mod_two_eq_zero_or_one P.length with h2 | h2
    · exact Or.inl ((even P hP h2 (by omega)).mono h1 (by omega))
    · right
      cases P with
      | nil => simp at h2
      | cons q P =>
        rw [flat_cons, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hP
        rw [List.length_cons] at h2 hlen
        have h3 := (single q.1 q.2 hP.1.1).mul ((even P hP.2.2 (by omega) (by omega)).conj τ)
        have e : sw (q :: P) * τ = swap q.1 q.2 * τ * (τ * sw P * τ⁻¹) := by
          rw [hτi, sw, ← mul_assoc, ← mul_assoc, hττ]
        rw [e]
        exact h3.mono h1 (by omega)
  -- all permutations
  have good : ∀ g : Perm n, Conj S (6 * M) g ∨ Conj S (6 * M) (g * τ) := by
    intro g
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_involutions g
    have h6 : 3 * M + 3 * M ≤ 6 * M := by omega
    rcases inv a ha with ha | ha <;> rcases inv b hb with hb | hb
    · exact Or.inl ((ha.mul hb).mono h1 h6)
    · right
      rw [mul_assoc]
      exact (ha.mul hb).mono h1 h6
    · right
      have e : a * b * τ = a * τ * (τ * b * τ⁻¹) := by
        rw [hτi, ← mul_assoc, ← mul_assoc, hττ]
      rw [e]
      exact (ha.mul (hb.conj τ)).mono h1 h6
    · left
      have e : a * b = a * τ * (τ * (b * τ) * τ⁻¹) := by
        rw [hτi, ← mul_assoc, ← mul_assoc, ← mul_assoc, hττ, hττ]
      rw [e]
      exact (ha.mul (hb.conj τ)).mono h1 h6
  -- either the transposition is short, or all products avoid it
  by_cases hA : Products S (18 * M + 1) τ
  · intro j g _
    rcases good g with hg | hg
    · exact hg.self.mono h1 (by omega)
    · have := (hg.self.mul hA).mono h1 (show 6 * M + (18 * M + 1) ≤ 24 * M + 1 by omega)
      rwa [hττ] at this
  · have key : ∀ j g, Products S j g → Conj S (6 * M) g := by
      intro j
      induction j with
      | zero =>
        intro g hg a
        have hg : g = 1 := hg
        rw [hg, mul_one, mul_inv]
        exact Products.mono h1 (Nat.zero_le _) (rfl : Products S 0 1)
      | succ j ih =>
        rintro g ⟨s, g', hs, hg', rfl⟩
        have h2 := ih g' hg'
        have h3 : Conj S (6 * M) s := by
          refine (good s).resolve_right fun h4 => hA ?_
          have h5 := ((Products.single (hi s hs)).mul h4.self).mono h1 (show 1 + 6 * M ≤ 18 * M + 1 by omega)
          rwa [inv_mul_cancel_left] at h5
        refine (good (s * g')).resolve_right fun h4 => hA ?_
        have h5 := ((h3.mul h2).self.inv hi).mul h4.self
        rw [inv_mul_cancel_left] at h5
        exact h5.mono h1 (by omega)
    intro j g hg
    exact (key j g hg).self.mono h1 (by omega)

/-! ### Small `n` -/

/-- Every product has at most `n ^ n` factors if `1` is allowed. -/
theorem bounded_small {S : Perm n → Prop} (h1 : S 1) : ∀ j g, Products S j g → Products S (n ^ n) g := by
  have h2 : ∃ k, k ≤ n ^ n ∧ ∀ g, Products S (k + 1) g → Products S k g := by
    refine Classical.byContradiction fun h => ?_
    have h3 : ∀ k, ∃ g : Perm n, k ≤ n ^ n → Products S (k + 1) g ∧ ¬ Products S k g := by
      intro k
      refine Classical.byContradiction fun h4 => h ⟨k, ?_, fun g hg => ?_⟩
      · exact Classical.byContradiction fun h5 => h4 ⟨1, fun h6 => absurd h6 h5⟩
      · exact Classical.byContradiction fun h5 => h4 ⟨g, fun _ => ⟨hg, h5⟩⟩
    let f : Nat → Perm n := fun k => Classical.choose (h3 k)
    have hf : ∀ k, k ≤ n ^ n → Products S (k + 1) (f k) ∧ ¬ Products S k (f k) := fun k =>
      Classical.choose_spec (h3 k)
    have h4 : ∀ i j, i < j → j ≤ n ^ n → f i ≠ f j := by
      intro i j hij hj e
      exact (hf j hj).2 (e ▸ (hf i (by omega)).1.mono h1 hij)
    have h5 : ((List.range (n ^ n + 1)).map f).Nodup := by
      refine nodup_map List.nodup_range f fun i hi j hj e => ?_
      rw [List.mem_range] at hi hj
      rcases Nat.lt_trichotomy i j with h6 | h6 | h6
      · exact absurd e (h4 i j h6 (by omega))
      · exact h6
      · exact absurd e.symm (h4 j i h6 (by omega))
    have h6 := length_perms h5
    rw [List.length_map, List.length_range] at h6
    omega
  obtain ⟨k, hk, hs⟩ := h2
  intro j
  have h3 : ∀ j g, Products S j g → Products S k g := by
    intro j
    induction j with
    | zero => exact fun g hg => Products.mono h1 (Nat.zero_le _) hg
    | succ j ih =>
      rintro g ⟨s, h, hs', hh, rfl⟩
      exact hs _ ⟨s, h, hs', ih h hh, rfl⟩
  exact fun g hg => (h3 j g hg).mono h1 hk

/-! ### Large `n` -/

theorem len_eq (r : Nat) : ∀ i, len r i + (2 * r + 3) = 2 ^ i * (2 * r + 3)
  | 0 => by simp [len]
  | i + 1 => by
    have := len_eq r i
    rw [Nat.pow_succ, Nat.mul_right_comm, ← this, len]
    omega

/-- A permutation that is the identity on `E` commutes with one that is the identity outside `E`. -/
theorem commute_of_disjoint {E : List (Fin n)} {u v : Perm n} (hu : ∀ i, i ∉ E → u i = i) (hv : ∀ i ∈ E, v i = i) :
    v * u = u * v := by
  apply Perm.ext
  intro i
  rw [mul_apply, mul_apply]
  by_cases hi : i ∈ E
  · rw [hv i hi]
    refine hv _ (Classical.byContradiction fun h => h ?_)
    have := u.inj (hu _ h)
    rw [this]; exact hi
  · rw [hu i hi]
    refine (hu _ fun h => hi ?_).symm
    have := v.inj (hv _ h)
    rw [← this]; exact h

theorem estimate {a : Nat} (ha : 128 ≤ a) :
    24 * (6 * a * ((len (a ^ a) (a + 1) + len (a ^ a) (a + 1) + 2) + (len (a ^ a) (a + 1) + len (a ^ a) (a + 1) + 2))) + 1
      ≤ (2 * a) ^ (a + 3) := by
  have h1 := len_eq (a ^ a) (a + 1)
  have h2 : a ≤ a ^ a := by
    calc a = a ^ 1 := (Nat.pow_one a).symm
      _ ≤ a ^ a := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (a + 1) * (2 * a ^ a + 3) ≤ 6 * (2 * a) ^ a := by
    calc 2 ^ (a + 1) * (2 * a ^ a + 3) ≤ 2 ^ (a + 1) * (3 * a ^ a) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * 3) * (2 ^ a * a ^ a) := by rw [Nat.pow_succ]; ac_rfl
      _ = _ := by rw [Nat.mul_pow]
  have h4 : 0 < (2 * a) ^ a := Nat.pow_pos (by omega)
  rw [Nat.pow_add, show (2 * a) ^ 3 = 8 * (a * a) * a by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl]
  generalize len (a ^ a) (a + 1) = X at *
  generalize (2 * a) ^ a = W at *
  have h5 : a * (X + X + 2 + (X + X + 2)) ≤ a * (28 * W) := Nat.mul_le_mul_left _ (by omega)
  have h6 : 128 * 128 ≤ a * a := Nat.mul_le_mul ha ha
  have h7 : 1 ≤ a * W := Nat.mul_pos (by omega) h4
  calc 24 * (6 * a * (X + X + 2 + (X + X + 2))) + 1 = 144 * (a * (X + X + 2 + (X + X + 2))) + 1 := by
        rw [Nat.mul_assoc 6, ← Nat.mul_assoc 24]
    _ ≤ 144 * (a * (28 * W)) + 1 := by omega
    _ = 4032 * (a * W) + 1 := by rw [Nat.mul_left_comm a 28 W, ← Nat.mul_assoc]
    _ ≤ (8 * (a * a)) * (a * W) := by
        have : 4033 * (a * W) ≤ (8 * (a * a)) * (a * W) := Nat.mul_le_mul_right _ (by omega)
        omega
    _ = W * (8 * (a * a) * a) := by ac_rfl

theorem bounded_large {S : Perm n → Prop} {m t : Nat} (hm : PlacesList m S) (h1 : S 1) (hi : ∀ s, S s → S s⁻¹)
    (ht : 1 ≤ t) (hmt : 8192 * t ≤ m) (hmn : m ≤ n) (hn : n ≤ t * m) :
    ∀ j g, Products S j g → Products S ((256 * t) ^ (128 * t + 3)) g := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = 128 * t := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = m / 64 := ⟨_, rfl⟩
  have hga : a ≤ g := by omega
  have hng : n ≤ g * a := by
    calc n ≤ t * m := hn
      _ ≤ t * (128 * g) := Nat.mul_le_mul_left _ (by omega)
      _ = g * a := by rw [ha]; ac_rfl
  have hfin : (List.finRange n).Nodup := List.nodup_finRange n
  obtain ⟨F, hFdef⟩ : ∃ F, F = (List.finRange n).drop (n - 16 * g) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = (List.finRange n).take (n - 16 * g) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (List.finRange n).take (m - 16 * g) := ⟨_, rfl⟩
  have hDF : D ++ F = List.finRange n := by rw [hDdef, hFdef]; exact List.take_append_drop _ _
  have hDFn : (D ++ F).Nodup := by rw [hDF]; exact hfin
  have hF : F.Nodup := (List.nodup_append.1 hDFn).2.1
  have hD : D.Nodup := (List.nodup_append.1 hDFn).1
  have hB : B.Nodup := by rw [hBdef]; exact hfin.sublist (List.take_sublist _ _)
  have hdisj : ∀ i, i ∈ D → i ∉ F := fun i h h' => (List.nodup_append.1 hDFn).2.2 i h i h' rfl
  have hcover : ∀ i, i ∉ D → i ∈ F := by
    intro i hi
    have : i ∈ D ++ F := by rw [hDF]; exact List.mem_finRange i
    exact (List.mem_append.1 this).resolve_left hi
  have hsub : ∀ i ∈ B, i ∈ D := by
    intro i h
    rw [hBdef, show m - 16 * g = min (m - 16 * g) (n - 16 * g) by omega, ← List.take_take] at h
    rw [hDdef]; exact List.mem_of_mem_take h
  have hlF : F.length = 16 * g := by rw [hFdef]; simp; omega
  have hlD : D.length = n - 16 * g := by rw [hDdef]; simp
  have hlB : B.length = m - 16 * g := by rw [hBdef]; simp; omega
  obtain ⟨G, hG, hG'⟩ := exists_perms fun a : Perm n => ∀ i, i ∉ D → a i = i
  -- the letters
  have hs : ∀ a b : Perm n, ∃ s, S s ∧ ∀ i, i ∈ B ∨ i ∉ D → s (a i) = b i := by
    intro a b
    have hBF : (B ++ F).Nodup := List.nodup_append.2 ⟨hB, hF, fun i h j h' e => hdisj i (hsub i h) (e ▸ h')⟩
    obtain ⟨s, h2, h3⟩ := hm ((B ++ F).map a) ((B ++ F).map b) (nodup_map_perm hBF a) (nodup_map_perm hBF b)
      (by simp) (by simp [hlB, hlF]; omega)
    refine ⟨s, h2, fun i h4 => ?_⟩
    rw [List.map_map] at h3
    have h5 : (B ++ F).map (s * a) = (B ++ F).map b := h3
    refine map_eq_iff.1 h5 i (List.mem_append.2 ?_)
    rcases h4 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (hcover i h4)
  let X : Letters n :=
    { D := D, B := B, G := G, s := fun a b => Classical.choose (hs a b), hD := hD, hB := hB, sub := hsub,
      hG := hG, mem := hG', val := fun a _ b _ => (Classical.choose_spec (hs a b)).2 }
  -- a short product with long cycles
  obtain ⟨L, hL⟩ : ∃ L, L + 1 = a := ⟨a - 1, by omega⟩
  have hq := tuples_ratio (D := D) (B := B) hD hB a L (by
    intro i h2
    rw [hlD, hlB]
    calc n - 16 * g - i ≤ a * g := by rw [Nat.mul_comm] at hng; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega))
  obtain ⟨p, hp⟩ : ∃ p, p + 1 = a ^ L :=
    ⟨a ^ L - 1, by have : 0 < a ^ L := Nat.pow_pos (by omega); omega⟩
  rw [← hp] at hq
  obtain ⟨y, hy, hlong⟩ := X.exists_long (L := L) (p := p) (q := a) (r := a * (p + 1))
    (show L ≤ D.length by omega) hq (bernoulli p a (by omega))
  have hyS := X.prods_products (S := S) (fun a _ b _ => (Classical.choose_spec (hs a b)).1) _ y hy
  have hyF : ∀ i ∈ F, y i = i := fun i h => (hG' y).1 (X.prods_mem _ y hy) i fun h' => hdisj i h' h
  have hr : a * (p + 1) = a ^ a := by rw [hp, ← hL, Nat.pow_succ, Nat.mul_comm]
  rw [hr] at hyS
  -- the element with small support
  have hgg : n ≤ (8 * g) ^ 2 := by
    calc n ≤ g * a := hng
      _ ≤ g * g := Nat.mul_le_mul_left _ hga
      _ ≤ (8 * g) * (8 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := (Nat.pow_two _).symm
  have hT : n ^ (2 * g) * n ^ g * n ^ g ≤ (permsOf F).length := by
    calc n ^ (2 * g) * n ^ g * n ^ g = n ^ (4 * g) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      _ ≤ ((8 * g) ^ 2) ^ (4 * g) := Nat.pow_le_pow_left hgg _
      _ = (8 * g) ^ (8 * g) := by rw [← Nat.pow_mul]; congr 1; omega
      _ ≤ _ := permsOf_ge _ _ F (by omega)
  obtain ⟨u, hu, hsmall, hfix⟩ := exists_small_support (I := a + 1) hm h1 hi hF (by omega) hyS hyF (by omega)
    (show n ≤ g * (L + 1) by rw [hL]; exact hng) hT (by rw [Nat.mul_succ]; omega)
  -- the points that `u` may move
  obtain ⟨E, hE⟩ : ∃ E, E = F ++ D.filter fun z => !decide (seg y L z).Nodup := ⟨_, rfl⟩
  have hEn : E.Nodup := by
    rw [hE, List.nodup_append]
    exact ⟨hF, hD.sublist List.filter_sublist, fun i h j h' e =>
      hdisj j (List.mem_filter.1 h').1 (e ▸ h)⟩
  have hEl : E.length ≤ m := by
    have h2 := length_filter_add (fun z => decide (seg y L z).Nodup) D
    have h3 : (X.long y L).length = (D.filter fun z => decide (seg y L z).Nodup).length := rfl
    have h4 : X.D.length = n - 16 * g := hlD
    rw [h3, h4] at hlong
    rw [hE, List.length_append, hlF]
    rw [hlD] at h2
    generalize (D.filter fun z => decide (seg y L z).Nodup).length = x at h2 hlong
    generalize (D.filter fun z => !decide (seg y L z).Nodup).length = z at h2
    have h5 : z ≤ L + g := by
      refine Classical.byContradiction fun h6 => ?_
      have h7 : a * (n - 16 * g - L) = a * x + a * (z - L) := by rw [← Nat.mul_add]; congr 1; omega
      have h8 : a * (g + 1) ≤ a * (z - L) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ, Nat.mul_comm a g] at h8
      omega
    omega
  have huE : ∀ i, i ∉ E → u i = i := by
    intro i h2
    rw [hE, List.mem_append, not_or, List.mem_filter, not_and] at h2
    refine hfix i ?_
    have h3 := h2.2 (Classical.byContradiction fun h => h2.1 (hcover i h))
    simpa using h3
  have hconj : Conj S (len (a ^ a) (a + 1) + len (a ^ a) (a + 1) + 2) u := by
    intro b
    obtain ⟨s, h2, h3⟩ := hm E (E.map b) hEn (nodup_map_perm hEn b) (by simp) hEl
    have h4 : (s⁻¹ * b) * u = u * (s⁻¹ * b) := commute_of_disjoint huE fun i h =>
      inv_eq (map_eq_iff.1 h3 i h)
    have h5 : b * u * b⁻¹ = s * (u * s⁻¹) := by
      have h6 := congrArg (fun v => s * v * b⁻¹) h4
      simpa [mul_assoc] using h6
    rw [h5]
    exact ((Products.single h2).mul (hu.mul ((Products.single h2).inv hi))).mono h1 (by omega)
  -- everything is short
  have hfinal := bounded_of_conj h1 hi (by omega) hsmall hconj (k := g / 6) (J := 6 * a) (by omega) (by omega) (by
    calc n ≤ g * a := hng
      _ ≤ (2 * (g / 6) * 6) * a := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl)
  intro j v hv
  refine (hfinal j v hv).mono h1 ?_
  rw [show 256 * t = 2 * a by omega, ← ha]
  exact estimate (by omega)

/-! ### The theorems -/

/-- Any `m` points can be moved to any `m` different targets by an element of `S`. -/
def Places (m : Nat) (S : Perm n → Prop) : Prop :=
  ∀ a b : Fin m → Fin n, (∀ i j, a i = a j → i = j) → (∀ i j, b i = b j → i = j) →
    ∃ s, S s ∧ ∀ i, s (a i) = b i

def prod : List (Perm n) → Perm n
  | [] => 1
  | s :: l => s * prod l

theorem Places.list {m : Nat} {S : Perm n → Prop} (hmn : m ≤ n) (h : Places m S) : PlacesList m S := by
  intro x y hx hy hxy hxm
  have ext : ∀ x : List (Fin n), x.Nodup → x.length ≤ m → ∃ z : List (Fin n), (x ++ z).Nodup ∧ (x ++ z).length = m := by
    intro x hx hxm
    refine ⟨((List.finRange n).filter fun i => !decide (i ∈ x)).take (m - x.length), ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hx, ((List.nodup_finRange n).sublist List.filter_sublist).sublist (List.take_sublist _ _), ?_⟩
      intro i hi j hj e
      have := (List.mem_filter.1 (List.mem_of_mem_take hj)).2
      rw [← e] at this
      simp [hi] at this
    · have := length_filter_mem (List.nodup_finRange n) hx fun i _ => List.mem_finRange i
      rw [List.length_append, List.length_take, this, List.length_finRange]
      omega
  obtain ⟨z, hz, hzl⟩ := ext x hx hxm
  obtain ⟨w, hw, hwl⟩ := ext y hy (hxy ▸ hxm)
  obtain ⟨s, hs, hsz⟩ := h (fun i => (x ++ z)[i.1]'(by rw [hzl]; exact i.2))
    (fun i => (y ++ w)[i.1]'(by rw [hwl]; exact i.2))
    (fun i j e => Fin.ext ((List.Nodup.getElem_inj hz).1 e)) (fun i j e => Fin.ext ((List.Nodup.getElem_inj hw).1 e))
  refine ⟨s, hs, ?_⟩
  have h1 : (x ++ z).map s = y ++ w := by
    refine List.ext_getElem (by rw [List.length_map, hzl, hwl]) fun i hi hi' => ?_
    rw [List.getElem_map]
    exact hsz ⟨i, hwl ▸ hi'⟩
  rw [List.map_append] at h1
  exact (List.append_inj h1 (by simpa using hxy)).1

/-- `S` together with `1` and all inverses. -/
def Sym (S : Perm n → Prop) (s : Perm n) : Prop := s = 1 ∨ S s ∨ S s⁻¹

theorem products_of_list {S : Perm n → Prop} : ∀ l : List (Perm n), (∀ s ∈ l, S s ∨ S s⁻¹) →
    Products (Sym S) l.length (prod l)
  | [], _ => rfl
  | s :: l, h => ⟨s, prod l, Or.inr (h s (by simp)), products_of_list l fun s' h' => h s' (by simp [h']), rfl⟩

theorem list_of_products {S : Perm n → Prop} : ∀ (k : Nat) (g : Perm n), Products (Sym S) k g →
    ∃ l : List (Perm n), l.length ≤ k ∧ (∀ s ∈ l, S s ∨ S s⁻¹) ∧ prod l = g
  | 0, g, h => ⟨[], Nat.le_refl _, by simp, (show g = 1 from h).symm⟩
  | k + 1, g, ⟨s, h, hs, hh, e⟩ => by
    obtain ⟨l, h1, h2, h3⟩ := list_of_products k h hh
    rcases hs with rfl | hs
    · exact ⟨l, by omega, h2, by rw [h3, e, one_mul]⟩
    · refine ⟨s :: l, by simp; omega, ?_, by rw [prod, h3, e]⟩
      intro s' hs'
      rcases List.mem_cons.1 hs' with rfl | hs'
      · exact hs
      · exact h2 s' hs'

theorem Places.sym {m : Nat} {S : Perm n → Prop} (h : PlacesList m S) : PlacesList m (Sym S) := by
  intro x y hx hy h1 h2
  obtain ⟨s, hs, e⟩ := h x y hx hy h1 h2
  exact ⟨s, Or.inr (Or.inl hs), e⟩

theorem Sym.inv {S : Perm n → Prop} (s : Perm n) (h : Sym S s) : Sym S s⁻¹ := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- **Theorem.** Let `n ≤ t m` and `8192 t ≤ m ≤ n`. If any `m` of `n` points can be moved to any `m` different targets
by an element of `S`, then every product of elements of `S` and their inverses is a product of at most
`(256 t) ^ (128 t + 3)` such elements. -/
theorem short_products {n m t : Nat} (ht : 1 ≤ t) (hmt : 8192 * t ≤ m) (hmn : m ≤ n) (hn : n ≤ t * m)
    {S : Perm n → Prop} (hS : Places m S) (l : List (Perm n)) (hl : ∀ s ∈ l, S s ∨ S s⁻¹) :
    ∃ l' : List (Perm n), l'.length ≤ (256 * t) ^ (128 * t + 3) ∧ (∀ s ∈ l', S s ∨ S s⁻¹) ∧ prod l' = prod l :=
  list_of_products _ _ (bounded_large (Places.sym (hS.list hmn)) (Or.inl rfl) Sym.inv ht hmt hmn hn _ _
    (products_of_list l hl))

/-- **Theorem.** For every `t` there is a number `C` such that for all `m ≤ n ≤ t m` and all sets `S` of permutations
of `n` points that can move any `m` points to any `m` different targets, every product of elements of `S`
and their inverses is a product of at most `C` such elements. -/
theorem bounded_products (t : Nat) : ∃ C : Nat, ∀ n m : Nat, m ≤ n → n ≤ t * m → ∀ S : Perm n → Prop, Places m S →
    ∀ l : List (Perm n), (∀ s ∈ l, S s ∨ S s⁻¹) →
      ∃ l' : List (Perm n), l'.length ≤ C ∧ (∀ s ∈ l', S s ∨ S s⁻¹) ∧ prod l' = prod l := by
  refine ⟨(256 * t) ^ (128 * t + 3) + (t * (8192 * t) + 1) ^ (t * (8192 * t) + 1), ?_⟩
  intro n m hmn hn S hS l hl
  by_cases hmt : 1 ≤ t ∧ 8192 * t ≤ m
  · obtain ⟨l', h1, h2, h3⟩ := short_products hmt.1 hmt.2 hmn hn hS l hl
    exact ⟨l', by omega, h2, h3⟩
  · obtain ⟨l', h1, h2, h3⟩ := list_of_products _ _
      (bounded_small (S := Sym S) (Or.inl rfl) _ _ (products_of_list l hl))
    refine ⟨l', Nat.le_trans h1 (Nat.le_trans ?_ (Nat.le_add_left _ _)), h2, h3⟩
    have h4 : n ≤ t * (8192 * t) := by
      refine Nat.le_trans hn ?_
      by_cases h0 : t = 0
      · subst h0; simp
      · exact Nat.mul_le_mul_left _ (by omega)
    calc n ^ n ≤ (t * (8192 * t) + 1) ^ n := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Placing

#print axioms Placing.short_products
#print axioms Placing.bounded_products
