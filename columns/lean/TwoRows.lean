/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

Two rows: the generating function of the difference between even and odd numbers of descents.

`D N` is the number of fillings of two rows and `N` columns with an even number of descents minus
the number of those with an odd number, with the definitions of `Columns.lean`.

Main statements, at the end of the file:
* `series`: `∑ choose (2 N) (2 k) * 2 ^ k * (1 - k) * D (N - k) = 2 ^ N` for every `N`. This is the
  identity `(∑ D N * t ^ (2 N) / (2 N)!) * (cosh x - (x / 2) * sinh x) = cosh x`, `x = √2 * t`,
  between formal power series in `t`.
* `values`: `D 0, …, D 7`.

The proof inserts the two cells of the first column into a filling of the others. `Q` is the sum over
the two places, and `Q_arc` is its effect on the elementary symmetric functions.

Core Lean only.
-/
import Columns

namespace TwoRows

open Columns

/-! ### Sums over lists -/

/-- The sum of the values of `f` on the members of a list. -/
def S {α : Type} (l : List α) (f : α → Int) : Int := (l.map f).sum

theorem S_nil {α : Type} (f : α → Int) : S [] f = 0 := rfl

theorem S_cons {α : Type} (a : α) (l : List α) (f : α → Int) : S (a :: l) f = f a + S l f := rfl

theorem S_append {α : Type} (l m : List α) (f : α → Int) : S (l ++ m) f = S l f + S m f := by
  induction l with
  | nil => simp [S_nil]
  | cons a l ih => rw [List.cons_append, S_cons, S_cons, ih]; omega

theorem S_map {α β : Type} (g : α → β) (l : List α) (f : β → Int) :
    S (l.map g) f = S l fun a => f (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, S_cons, S_cons, ih]

theorem S_flatMap {α β : Type} (g : α → List β) (l : List α) (f : β → Int) :
    S (l.flatMap g) f = S l fun a => S (g a) f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, S_append, S_cons, ih]

theorem S_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ a ∈ l, f a = g a) :
    S l f = S l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [S_cons, S_cons, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem S_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    S l (fun a => c * f a) = c * S l f := by
  induction l with
  | nil => simp [S_nil]
  | cons a l ih => rw [S_cons, S_cons, ih, Int.mul_add]

theorem S_add {α : Type} (l : List α) (f g : α → Int) :
    S l (fun a => f a + g a) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [S_cons, S_cons, S_cons, ih]; omega

/-! ### From fillings to words -/

theorem insertions_map {α β : Type} (g : α → β) (a : α) (t : List α) :
    (insertions a t).map (List.map g) = insertions (g a) (t.map g) := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    simp only [insertions, List.map_cons, List.map_map, ← ih]
    congr 1

theorem orders_map {α β : Type} (g : α → β) (l : List α) :
    (orders l).map (List.map g) = orders (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [orders, List.map_cons, ← ih, List.map_flatMap, List.flatMap_map, insertions_map]

/-- `-1` for each letter `a + 1`. -/
def eta (a : Nat) : List Nat → Int
  | [] => 1
  | x :: t => (if x = a + 1 then -1 else 1) * eta a t

/-- The sign of a word: `-1` for each pair in which a letter `a` precedes a letter `a + 1`. -/
def sn : List Nat → Int
  | [] => 1
  | a :: t => eta a t * sn t

theorem eta_eq (a : Nat) (t : List Nat) : eta a t = (-1) ^ t.countP fun x => x == a + 1 := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    rw [eta, ih, List.countP_cons]
    by_cases c : x = a + 1
    · simp only [c, ite_true, beq_self_eq_true, Int.pow_succ]; omega
    · simp only [c, ite_false, beq_eq_false_iff_ne.2 c, Nat.add_zero, Bool.false_eq_true]; omega

theorem sn_descents (l : List Cell) : sn (l.map column) = (-1) ^ descents column l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, sn, ih, eta_eq, descents, List.countP_map, Int.pow_add]
    rfl

theorem pow_parity (n : Nat) : (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih]; split <;> split <;> omega

/-- The even total minus the odd total is the sum of the signs. -/
theorem sum_sign (L : List (List Cell)) :
    ((L.countP fun l => descents column l % 2 == 0 : Nat) : Int)
      - (L.countP fun l => descents column l % 2 == 1 : Nat)
      = S L fun l => sn (l.map column) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [S_cons, ← ih, sn_descents, pow_parity, List.countP_cons, List.countP_cons]
    rcases Nat.mod_two_eq_zero_or_one (descents column l) with e | e <;>
      simp only [e, beq_self_eq_true, ite_true] <;> simp <;> omega

/-- The word `c, c, c + 1, c + 1, …` with `m` different letters. -/
def base (c : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => c :: c :: base (c + 1) m

theorem base_last (c m : Nat) : base c (m + 1) = base c m ++ [c + m, c + m] := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    rw [base, ih, base, List.cons_append, List.cons_append]
    rw [show c + 1 + m = c + (m + 1) by omega]

theorem cells_base (N : Nat) : (cells 2 N).map column = base 0 N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [cells, List.map_append, ih, base_last, Nat.zero_add]
    rfl

/-- Number of fillings of two rows and `N` columns with an even number of descents minus the number
of those with an odd number. -/
def D (N : Nat) : Int := evens 2 N - odds 2 N

theorem D_eq (N : Nat) : D N = S (orders (base 0 N)) sn := by
  rw [D, evens, odds, sum_sign, Columns.fillings, ← cells_base, ← orders_map, S_map]

/-! ### Inserting two equal letters -/

/-- The product of the numbers of a list at the places of the letter `c`. -/
def wt (c : Nat) : List Int → List Nat → Int
  | s :: σ, x :: l => (if x = c then s else 1) * wt c σ l
  | _, _ => 1

/-- Sum over the places `q` of the number at `q` times the value of `φ` at the list in which the
entries before `q` are `-1` and those after `q` are 1. -/
def Q1 : List Int → (List Int → Int) → Int
  | [], _ => 0
  | s :: σ, φ => s * φ (List.replicate σ.length 1) + Q1 σ fun τ => φ (-1 :: τ)

/-- Sum over the places `p < q` of the product of the two numbers there times the value of `φ` at the
list in which the entries between `p` and `q` are `-1` and the others are 1. -/
def Q : List Int → (List Int → Int) → Int
  | [], _ => 0
  | s :: σ, φ => s * Q1 σ φ + Q σ fun τ => φ (1 :: τ)

theorem Q1_mul (σ : List Int) (c : Int) (φ : List Int → Int) :
    Q1 σ (fun τ => c * φ τ) = c * Q1 σ φ := by
  induction σ generalizing φ with
  | nil => simp [Q1]
  | cons s σ ih => rw [Q1, Q1, ih fun τ => φ (-1 :: τ)]; grind

theorem Q1_add (σ : List Int) (φ ψ : List Int → Int) :
    Q1 σ (fun τ => φ τ + ψ τ) = Q1 σ φ + Q1 σ ψ := by
  induction σ generalizing φ ψ with
  | nil => rfl
  | cons s σ ih =>
    rw [Q1, Q1, Q1, ih (fun τ => φ (-1 :: τ)) fun τ => ψ (-1 :: τ)]; grind

theorem Q_mul (σ : List Int) (c : Int) (φ : List Int → Int) :
    Q σ (fun τ => c * φ τ) = c * Q σ φ := by
  induction σ generalizing φ with
  | nil => simp [Q]
  | cons s σ ih => rw [Q, Q, Q1_mul, ih fun τ => φ (1 :: τ)]; grind

theorem Q_add (σ : List Int) (φ ψ : List Int → Int) :
    Q σ (fun τ => φ τ + ψ τ) = Q σ φ + Q σ ψ := by
  induction σ generalizing φ ψ with
  | nil => rfl
  | cons s σ ih =>
    rw [Q, Q, Q, Q1_add, ih (fun τ => φ (1 :: τ)) fun τ => ψ (1 :: τ)]; grind

theorem Q_zero (σ : List Int) : Q σ (fun _ => 0) = 0 := by
  have := Q_mul σ 0 (fun _ => 0)
  simpa using this

theorem Q_sum {α : Type} (T : List α) (σ : List Int) (φ : α → List Int → Int) :
    Q σ (fun τ => S T fun t => φ t τ) = S T fun t => Q σ (φ t) := by
  induction T with
  | nil => exact Q_zero σ
  | cons t T ih =>
    rw [S_cons, ← ih, ← Q_add]; rfl

theorem wt_ones (c n : Nat) (l : List Nat) : wt c (List.replicate n 1) l = 1 := by
  induction n generalizing l with
  | zero => rw [List.replicate_zero, wt]; simp
  | succ n ih =>
    cases l with
    | nil => rw [wt]; simp
    | cons x l => rw [List.replicate_succ, wt, ih]; split <;> rfl

theorem wt_absent (c : Nat) (σ : List Int) (l : List Nat) (h : ∀ x ∈ l, c < x) : wt c σ l = 1 := by
  induction l generalizing σ with
  | nil => cases σ <;> rw [wt] <;> simp
  | cons x l ih =>
    cases σ with
    | nil => rw [wt]; simp
    | cons s σ =>
      have := h x (List.mem_cons_self ..)
      rw [wt, ih σ fun y hy => h y (List.mem_cons_of_mem _ hy), ite_eq_right (by omega)]; rfl

theorem eta_perm (a : Nat) {l m : List Nat} (h : l.Perm m) : eta a l = eta a m := by
  rw [eta_eq, eta_eq, h.countP_eq]

/-- A letter in front of which only the letter `c` is inserted keeps its sign. -/
theorem eta_insert (a c : Nat) (h : c < a) {l t : List Nat} (m : l ∈ insertions c t) :
    eta a l = eta a t := by
  obtain ⟨u, v, rfl, rfl⟩ := mem_insertions.1 m
  rw [eta_perm a List.perm_middle, eta, ite_eq_right (by omega), Int.one_mul]

theorem eta_insert_self (c : Nat) {l t : List Nat} (m : l ∈ insertions c t) :
    eta c l = eta c t := by
  obtain ⟨u, v, rfl, rfl⟩ := mem_insertions.1 m
  rw [eta_perm c List.perm_middle, eta, ite_eq_right (by omega), Int.one_mul]

theorem eta_sq (a : Nat) (t : List Nat) : eta a t * eta a t = 1 := by
  induction t with
  | nil => rfl
  | cons x t ih => rw [eta]; split <;> grind

/-- One letter `c` is inserted into a word with larger letters. -/
theorem insert_one (c : Nat) (t : List Nat) (h : ∀ x ∈ t, c < x) (σ : List Int)
    (l : σ.length = t.length + 1) :
    eta c t * S (insertions c t) (fun u => wt c σ u * sn u)
      = sn t * Q1 σ fun τ => wt (c + 1) τ t := by
  induction t generalizing σ with
  | nil =>
    match σ, l with
    | [s], _ => simp [insertions, S_cons, S_nil, wt, sn, eta, Q1]
  | cons x t ih =>
    match σ, l with
    | s :: σ, l =>
      have hx := h x (List.mem_cons_self ..)
      have ht : ∀ y ∈ t, c < y := fun y hy => h y (List.mem_cons_of_mem _ hy)
      have i := ih ht σ (by simpa using l)
      have e₁ : S ((insertions c t).map (x :: ·)) (fun u => wt c (s :: σ) u * sn u)
          = eta x t * S (insertions c t) (fun u => wt c σ u * sn u) := by
        rw [S_map, ← S_mul]
        apply S_congr
        intro u hu
        rw [wt, sn, eta_insert x c hx hu, ite_eq_right (by omega)]; grind
      have e₂ : Q1 (s :: σ) (fun τ => wt (c + 1) τ (x :: t))
          = s + (if x = c + 1 then -1 else 1) * Q1 σ fun τ => wt (c + 1) τ t := by
        rw [Q1, wt_ones, ← Q1_mul, Int.mul_one]; rfl
      rw [insertions, S_cons, e₁, e₂, wt, sn, sn, wt_absent c σ (x :: t) h, ite_eq_left rfl]
      have q := eta_sq c (x :: t)
      have d : eta c (x :: t) = (if x = c + 1 then -1 else 1) * eta c t := rfl
      generalize S (insertions c t) (fun u => wt c σ u * sn u) = X at i ⊢
      generalize Q1 σ (fun τ => wt (c + 1) τ t) = Y at i ⊢
      calc eta c (x :: t) * (s * 1 * (eta c (x :: t) * (eta x t * sn t)) + eta x t * X)
          = (eta c (x :: t) * eta c (x :: t)) * (s * (eta x t * sn t))
            + eta x t * (eta c (x :: t) * X) := by grind
        _ = s * (eta x t * sn t) + eta x t * ((if x = c + 1 then -1 else 1) * (eta c t * X)) := by
            rw [q, d]; grind
        _ = _ := by rw [i]; grind

/-- Two letters `c` are inserted into a word with larger letters. -/
theorem insert_two (c : Nat) (t : List Nat) (h : ∀ x ∈ t, c < x) (σ : List Int)
    (l : σ.length = t.length + 2) :
    S (insertions c t) (fun v => S (insertions c v) fun u => wt c σ u * sn u)
      = 2 * (sn t * Q σ fun τ => wt (c + 1) τ t) := by
  induction t generalizing σ with
  | nil =>
    match σ, l with
    | [s, s'], _ => simp [insertions, S_cons, S_nil, wt, sn, eta, Q1, Q]; grind
  | cons x t ih =>
    match σ, l with
    | s :: σ, l =>
      have hx := h x (List.mem_cons_self ..)
      have ht : ∀ y ∈ t, c < y := fun y hy => h y (List.mem_cons_of_mem _ hy)
      have i := ih ht σ (by simpa using l)
      have o := insert_one c (x :: t) h σ (by simpa using l)
      -- the letter in front is `c`
      have front : ∀ v ∈ insertions c (x :: t), wt c (s :: σ) (c :: v) * sn (c :: v)
          = s * (eta c (x :: t) * (wt c σ v * sn v)) := by
        intro v hv
        rw [wt, sn, ite_eq_left rfl, eta_insert_self c hv]; grind
      have f₁ : S (insertions c (x :: t)) (fun v => wt c (s :: σ) (c :: v) * sn (c :: v))
          = s * (sn (x :: t) * Q1 σ fun τ => wt (c + 1) τ (x :: t)) := by
        rw [S_congr front, S_mul, S_mul, o]
      -- the letter in front is `x`
      have f₂ : S (insertions c t) (fun v => S (insertions c v)
            fun u => wt c (s :: σ) (x :: u) * sn (x :: u))
          = eta x t * (2 * (sn t * Q σ fun τ => wt (c + 1) τ t)) := by
        rw [← i, ← S_mul]
        apply S_congr
        intro v hv
        rw [← S_mul]
        apply S_congr
        intro u hu
        rw [wt, sn, eta_insert x c hx hu, eta_insert x c hx hv, ite_eq_right (by omega)]; grind
      have q : Q (s :: σ) (fun τ => wt (c + 1) τ (x :: t))
          = s * Q1 σ (fun τ => wt (c + 1) τ (x :: t)) + Q σ fun τ => wt (c + 1) τ t := by
        rw [Q]
        congr 2
        funext τ
        rw [wt]; split <;> simp
      -- all pairs of places
      have whole : S (insertions c (x :: t)) (fun v => S (insertions c v)
            fun u => wt c (s :: σ) u * sn u)
          = 2 * S (insertions c (x :: t)) (fun v => wt c (s :: σ) (c :: v) * sn (c :: v))
            + S (insertions c t) (fun v => S (insertions c v)
                fun u => wt c (s :: σ) (x :: u) * sn (x :: u)) := by
        simp only [insertions, S_cons, S_map, S_add]
        omega
      rw [whole, f₁, f₂, q, sn]
      grind

/-! ### Sums over the choices of `r` places -/

/-- Binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- The sum of the values of `f` on the sublists with `r` members, one for each choice of places. -/
def sub : List Int → Nat → (List Int → Int) → Int
  | _, 0, f => f []
  | [], _ + 1, _ => 0
  | s :: σ, r + 1, f => sub σ (r + 1) f + sub σ r fun τ => f (s :: τ)

theorem sub_zero (σ : List Int) (f : List Int → Int) : sub σ 0 f = f [] := by
  cases σ <;> rfl

theorem sub_mul (σ : List Int) (r : Nat) (c : Int) (f : List Int → Int) :
    sub σ r (fun τ => c * f τ) = c * sub σ r f := by
  induction σ generalizing r f with
  | nil => cases r <;> simp [sub]
  | cons s σ ih =>
    cases r with
    | zero => rfl
    | succ r => rw [sub, sub, ih, ih r fun τ => f (s :: τ), Int.mul_add]

theorem sub_add (σ : List Int) (r : Nat) (f f' : List Int → Int) :
    sub σ r (fun τ => f τ + f' τ) = sub σ r f + sub σ r f' := by
  induction σ generalizing r f f' with
  | nil => cases r <;> simp [sub]
  | cons s σ ih =>
    cases r with
    | zero => rfl
    | succ r => rw [sub, sub, sub, ih, ih r (fun τ => f (s :: τ)) fun τ => f' (s :: τ)]; omega

theorem sub_congr {σ : List Int} {r : Nat} {f f' : List Int → Int}
    (h : ∀ τ, τ.Sublist σ → τ.length = r → f τ = f' τ) : sub σ r f = sub σ r f' := by
  induction σ generalizing r f f' with
  | nil =>
    cases r with
    | zero => exact h [] (List.Sublist.refl _) rfl
    | succ r => rfl
  | cons s σ ih =>
    cases r with
    | zero => exact h [] (List.nil_sublist _) rfl
    | succ r =>
      rw [sub, sub, ih fun τ m l => h τ (m.cons s) l,
        ih fun τ m l => h (s :: τ) (m.cons_cons s) (by simp [l])]

theorem sub_one (σ : List Int) (r : Nat) : sub σ r (fun _ => 1) = choose σ.length r := by
  induction σ generalizing r with
  | nil => cases r <;> rfl
  | cons s σ ih =>
    cases r with
    | zero => rfl
    | succ r => rw [sub, ih, ih, List.length_cons, choose]; omega

def prod : List Int → Int
  | [] => 1
  | s :: σ => s * prod σ

/-- The elementary symmetric function of degree `r`. -/
def e (r : Nat) (σ : List Int) : Int := sub σ r prod

theorem e_zero (σ : List Int) : e 0 σ = 1 := sub_zero σ prod

theorem e_succ (r : Nat) (s : Int) (σ : List Int) :
    e (r + 1) (s :: σ) = e (r + 1) σ + s * e r σ := by
  have : (fun τ => prod (s :: τ)) = fun τ => s * prod τ := rfl
  rw [e, sub, this, sub_mul]; rfl

theorem e_ones (r n : Nat) : e r (List.replicate n 1) = choose n r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r => rw [List.replicate_succ, e_succ, ih, ih, choose]; omega

/-- The alternating sum `s₁ - s₂ + s₃ - …`. -/
def alt : List Int → Int
  | [] => 0
  | s :: σ => s - alt σ

/-- The sum of `(-1) ^ (q - p - 1) * s_p * s_q` over `p < q`. -/
def pairSum : List Int → Int
  | [] => 0
  | s :: σ => s * alt σ + pairSum σ

theorem Q1_e (σ : List Int) (r : Nat) : Q1 σ (e r) = sub σ (r + 1) alt := by
  induction σ generalizing r with
  | nil => rfl
  | cons s σ ih =>
    have split : sub σ r (fun τ => alt (s :: τ)) = s * choose σ.length r - sub σ r alt := by
      have : (fun τ => alt (s :: τ)) = fun τ => s * (fun _ => (1 : Int)) τ + (-1) * alt τ := by
        funext τ; show s - alt τ = s * 1 + (-1) * alt τ; omega
      rw [this, sub_add, sub_mul, sub_mul, sub_one]; omega
    rw [Q1, sub, split, e_ones]
    cases r with
    | zero =>
      have : (fun τ => e 0 (-1 :: τ)) = e 0 := by funext τ; rw [e_zero, e_zero]
      rw [this, ih, sub_zero]; simp only [alt]; omega
    | succ r =>
      have : (fun τ => e (r + 1) (-1 :: τ)) = fun τ => e (r + 1) τ + (-1) * e r τ := by
        funext τ; rw [e_succ]
      rw [this, Q1_add, Q1_mul, ih, ih]; omega

theorem sub_pairSum_one (σ : List Int) : sub σ 1 pairSum = 0 := by
  have : sub σ 1 pairSum = sub σ 1 (fun _ => 0 * 1) := by
    apply sub_congr
    intro τ _ l
    match τ, l with
    | [s], _ => simp [pairSum, alt]
  rw [this, sub_mul, Int.zero_mul]

theorem Q_e (σ : List Int) (r : Nat) : Q σ (e r) = sub σ (r + 2) pairSum := by
  induction σ generalizing r with
  | nil => rfl
  | cons s σ ih =>
    have split : sub σ (r + 1) (fun τ => pairSum (s :: τ))
        = s * sub σ (r + 1) alt + sub σ (r + 1) pairSum := by
      rw [← sub_mul, ← sub_add]; rfl
    rw [Q, sub, split, Q1_e]
    cases r with
    | zero =>
      have : (fun τ => e 0 (1 :: τ)) = e 0 := by funext τ; rw [e_zero, e_zero]
      rw [this, ih, sub_pairSum_one, Int.add_zero, Int.add_comm]
    | succ r =>
      have : (fun τ => e (r + 1) (1 :: τ)) = fun τ => e (r + 1) τ + e r τ := by
        funext τ; rw [e_succ, Int.one_mul]
      rw [this, Q_add, ih, ih]
      show _ = sub σ (r + 1 + 2) pairSum + (_ + sub σ (r + 2) pairSum)
      omega

/-! ### Arcs -/

/-- All numbers are 1. -/
def Ones : List Int → Prop
  | [] => True
  | s :: σ => s = 1 ∧ Ones σ

/-- Numbers `-1` and then numbers 1. -/
def Arc1 : List Int → Prop
  | [] => True
  | s :: σ => s = -1 ∧ Arc1 σ ∨ s = 1 ∧ Ones σ

/-- Numbers 1, then numbers `-1`, then numbers 1. -/
def Arc : List Int → Prop
  | [] => True
  | s :: σ => s = 1 ∧ Arc σ ∨ s = -1 ∧ Arc1 σ

theorem ones_arc1 {σ : List Int} (h : Ones σ) : Arc1 σ := by
  cases σ with
  | nil => trivial
  | cons s σ => exact .inr h

theorem arc1_arc {σ : List Int} (h : Arc1 σ) : Arc σ := by
  induction σ with
  | nil => trivial
  | cons s σ ih =>
    rcases h with h | ⟨a, b⟩
    · exact .inr h
    · exact .inl ⟨a, ih (ones_arc1 b)⟩

theorem ones_sublist {σ τ : List Int} (m : τ.Sublist σ) (h : Ones σ) : Ones τ := by
  induction m with
  | slnil => trivial
  | cons a _ ih => exact ih h.2
  | cons_cons a _ ih => exact ⟨h.1, ih h.2⟩

theorem arc1_sublist {σ τ : List Int} (m : τ.Sublist σ) (h : Arc1 σ) : Arc1 τ := by
  induction m with
  | slnil => trivial
  | cons a _ ih =>
    rcases h with h | h
    · exact ih h.2
    · exact ih (ones_arc1 h.2)
  | cons_cons a m ih =>
    rcases h with h | h
    · exact .inl ⟨h.1, ih h.2⟩
    · exact .inr ⟨h.1, ones_sublist m h.2⟩

theorem arc_sublist {σ τ : List Int} (m : τ.Sublist σ) (h : Arc σ) : Arc τ := by
  induction m with
  | slnil => trivial
  | cons a _ ih =>
    rcases h with h | h
    · exact ih h.2
    · exact ih (arc1_arc h.2)
  | cons_cons a m ih =>
    rcases h with h | h
    · exact .inl ⟨h.1, ih h.2⟩
    · exact .inr ⟨h.1, arc1_sublist m h.2⟩

theorem ones_replicate (n : Nat) : Ones (List.replicate n 1) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih⟩

theorem ones_alt {σ : List Int} (h : Ones σ) : prod σ = 1 ∧ alt σ = (σ.length % 2 : Nat) := by
  induction σ with
  | nil => exact ⟨rfl, rfl⟩
  | cons s σ ih =>
    obtain ⟨rfl, h⟩ := h
    have ⟨a, b⟩ := ih h
    rw [prod, alt, a, b, List.length_cons]; omega

theorem arc1_alt {σ : List Int} (h : Arc1 σ) :
    (prod σ = 1 ∧ alt σ = (σ.length % 2 : Nat)) ∨
      (prod σ = -1 ∧ alt σ = (σ.length % 2 : Nat) - 2) := by
  induction σ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons s σ ih =>
    rcases h with ⟨rfl, h⟩ | h
    · rw [prod, alt, List.length_cons]
      rcases ih h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> omega
    · exact .inl (ones_alt h)

theorem arc_alt {σ : List Int} (h : Arc σ) :
    (prod σ = 1 ∧ alt σ = (σ.length % 2 : Nat)) ∨
      (prod σ = -1 ∧ (alt σ = (σ.length % 2 : Nat) - 2 ∨ alt σ = (σ.length % 2 : Nat) + 2)) := by
  induction σ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons s σ ih =>
    rcases h with ⟨rfl, h⟩ | h
    · rw [prod, alt, List.length_cons]
      rcases ih h with ⟨a, b⟩ | ⟨a, b | b⟩ <;> rw [a, b] <;> omega
    · have k : Arc1 (s :: σ) := Or.inl h
      rcases arc1_alt k with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨a, b⟩
      · exact .inr ⟨a, .inl b⟩

theorem arc_signs {σ : List Int} (h : Arc σ) : ∀ s ∈ σ, s = 1 ∨ s = -1 := by
  intro s m
  have := arc_sublist (List.singleton_sublist.2 m) h
  rcases this with ⟨a, _⟩ | ⟨a, _⟩
  · exact .inl a
  · exact .inr a

theorem pairSum_eq {σ : List Int} (h : ∀ s ∈ σ, s = 1 ∨ s = -1) :
    2 * pairSum σ = σ.length - alt σ * alt σ := by
  induction σ with
  | nil => rfl
  | cons s σ ih =>
    have i := ih fun t m => h t (List.mem_cons_of_mem _ m)
    rw [pairSum, alt, List.length_cons]
    rcases h s (List.mem_cons_self ..) with rfl | rfl <;> grind

theorem pairSum_arc {τ : List Int} (h : Arc τ) (k : Nat) (l : τ.length = 2 * k + 2) :
    pairSum τ = k + prod τ := by
  have a := pairSum_eq (arc_signs h)
  have b := arc_alt h
  have z : τ.length % 2 = 0 := by omega
  rw [z] at b
  rcases b with ⟨p, q⟩ | ⟨p, q | q⟩ <;> rw [q] at a <;> rw [p] <;> omega

/-- The operator maps the symmetric function of degree `2 k` to the one of degree `2 k + 2` plus a
constant. -/
theorem Q_arc {σ : List Int} (h : Arc σ) (k : Nat) :
    Q σ (e (2 * k)) = e (2 * k + 2) σ + k * choose σ.length (2 * k + 2) := by
  rw [Q_e, ← sub_one, e, ← sub_mul, ← sub_add]
  apply sub_congr
  intro τ m l
  rw [pairSum_arc (arc_sublist m h) k l]; omega

theorem Q1_congr {σ : List Int} {φ ψ : List Int → Int}
    (h : ∀ τ, Arc1 τ → τ.length + 1 = σ.length → φ τ = ψ τ) : Q1 σ φ = Q1 σ ψ := by
  induction σ generalizing φ ψ with
  | nil => rfl
  | cons s σ ih =>
    rw [Q1, Q1, h _ (ones_arc1 (ones_replicate _)) (by simp),
      ih fun τ a l => h (-1 :: τ) (.inl ⟨rfl, a⟩) (by simp [l])]

theorem Q_congr {σ : List Int} {φ ψ : List Int → Int}
    (h : ∀ τ, Arc τ → τ.length + 2 = σ.length → φ τ = ψ τ) : Q σ φ = Q σ ψ := by
  induction σ generalizing φ ψ with
  | nil => rfl
  | cons s σ ih =>
    rw [Q, Q, Q1_congr fun τ a l => h τ (arc1_arc a) (by simp [← l]),
      ih fun τ a l => h (1 :: τ) (.inl ⟨rfl, a⟩) (by simp [← l])]

/-! ### The numbers for all columns -/

/-- The sum of the products `x_k * f k`. -/
def dot : List Int → (Nat → Int) → Int
  | [], _ => 0
  | x :: l, f => x * f 0 + dot l fun k => f (k + 1)

theorem dot_add (l : List Int) (f g : Nat → Int) :
    dot l (fun k => f k + g k) = dot l f + dot l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih => rw [dot, dot, dot, ih (fun k => f (k + 1)) fun k => g (k + 1)]; grind

theorem dot_mul (l : List Int) (c : Int) (f : Nat → Int) :
    dot l (fun k => c * f k) = c * dot l f := by
  induction l generalizing f with
  | nil => simp [dot]
  | cons x l ih => rw [dot, dot, ih fun k => f (k + 1)]; grind

theorem Q_dot (l : List Int) (σ : List Int) (f : Nat → List Int → Int) :
    Q σ (fun τ => dot l fun k => f k τ) = dot l fun k => Q σ (f k) := by
  induction l generalizing f with
  | nil => exact Q_zero σ
  | cons x l ih =>
    have : (fun τ => dot (x :: l) fun k => f k τ)
        = fun τ => x * f 0 τ + dot l fun k => f (k + 1) τ := rfl
    rw [this, Q_add, Q_mul, ih fun k => f (k + 1), dot]

/-- The list `a m, a (m - 1), …, a 0` with `a 0 = 1` and
`a (m + 1) = ∑ k * choose (2 m + 2) (2 k + 2) * a (m - k)`. -/
def seq : Nat → List Int
  | 0 => [1]
  | m + 1 => dot (seq m) (fun k => k * choose (2 * m + 2) (2 * k + 2)) :: seq m

theorem mem_base {c m x : Nat} (h : x ∈ base c m) : c ≤ x := by
  induction m generalizing c with
  | zero => cases h
  | succ m ih =>
    simp only [base, List.mem_cons] at h
    rcases h with h | h | h
    · omega
    · omega
    · have := ih h; omega

theorem length_base (c m : Nat) : (base c m).length = 2 * m := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => simp only [base, List.length_cons, ih]; omega

/-- The signed sum over the fillings with `m` columns, where a further column in front contributes
the signs `σ`. -/
theorem value (m c : Nat) (σ : List Int) (a : Arc σ) (l : σ.length = 2 * m) :
    S (orders (base c m)) (fun u => wt c σ u * sn u) = 2 ^ m * dot (seq m) fun k => e (2 * k) σ := by
  induction m generalizing c σ with
  | zero =>
    match σ, l with
    | [], _ => rfl
  | succ m ih =>
    have x : S (orders (base c (m + 1))) (fun u => wt c σ u * sn u)
        = S (orders (base (c + 1) m)) fun t => 2 * (Q σ fun τ => wt (c + 1) τ t * sn t) := by
      rw [base, orders, orders, S_flatMap, S_flatMap]
      apply S_congr
      intro t ht
      have p := mem_orders.1 ht
      rw [insert_two c t (fun x hx => by have := mem_base (p.mem_iff.1 hx); omega) σ
        (by rw [p.length_eq, length_base, l]; omega), ← Q_mul]
      congr 2; funext τ; exact Int.mul_comm _ _
    have y : Q σ (fun τ => S (orders (base (c + 1) m)) fun t => wt (c + 1) τ t * sn t)
        = Q σ fun τ => 2 ^ m * dot (seq m) fun k => e (2 * k) τ :=
      Q_congr fun τ b k => ih (c + 1) τ b (by omega)
    rw [x, S_mul, ← Q_sum, y, Q_mul, Q_dot]
    have z : (fun k => Q σ (e (2 * k)))
        = fun k => e (2 * (k + 1)) σ + (k : Int) * choose (2 * m + 2) (2 * k + 2) := by
      funext k
      rw [Q_arc a, l]; rfl
    rw [z, dot_add, seq, dot, e_zero, Int.pow_succ]
    grind

/-- The number `D N` for two rows. -/
theorem D_closed (N : Nat) : D N = 2 ^ N * dot (seq N) fun k => choose (2 * N) (2 * k) := by
  have v := value N 0 (List.replicate (2 * N) 1) (arc1_arc (ones_arc1 (ones_replicate _)))
    (by simp)
  simp only [wt_ones, Int.one_mul, e_ones] at v
  rw [D_eq]; exact v

example : (List.range 8).map (fun N => 2 ^ N * dot (seq N) fun k => choose (2 * N) (2 * k))
    = [1, 2, 8, 144, 3200, 152320, 8672256, 785483776] := by decide +kernel

/-! ### Binomial coefficients -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem choose_lt : ∀ n k : Nat, n < k → choose n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by rw [choose, choose_lt n k (by omega), choose_lt n (k + 1) (by omega)]

theorem choose_fact : ∀ n a b : Nat, a + b = n → choose n a * (fact a * fact b) = fact n
  | 0, a, b, h => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rfl
  | n + 1, 0, b, h => by
    obtain rfl : b = n + 1 := by omega
    rw [choose, fact, Nat.one_mul, Nat.one_mul]
  | n + 1, a + 1, 0, h => by
    obtain rfl : a = n := by omega
    have := choose_fact a a 0 rfl
    rw [choose, choose_lt a (a + 1) (Nat.lt_succ_self a), Nat.add_zero,
      show fact (a + 1) = (a + 1) * fact a from rfl, Nat.mul_assoc, Nat.mul_left_comm, this]
  | n + 1, a + 1, b + 1, h => by
    have x := choose_fact n a (b + 1) (by omega)
    have y := choose_fact n (a + 1) b (by omega)
    calc choose (n + 1) (a + 1) * (fact (a + 1) * fact (b + 1))
        = (a + 1) * (choose n a * (fact a * fact (b + 1)))
          + (b + 1) * (choose n (a + 1) * (fact (a + 1) * fact b)) := by
          rw [choose, show fact (b + 1) = (b + 1) * fact b from rfl,
            show fact (a + 1) = (a + 1) * fact a from rfl]
          grind
      _ = (a + 1 + (b + 1)) * fact n := by rw [x, y, ← Nat.add_mul]
      _ = fact (n + 1) := by rw [show a + 1 + (b + 1) = n + 1 by omega]; rfl

/-- Choosing `a` and then `b` of `a + b + c` things, or the other way round. -/
theorem choose_swap (a b c : Nat) :
    choose (a + b + c) a * choose (b + c) b = choose (a + b + c) b * choose (a + c) a := by
  have x₁ := choose_fact (a + b + c) a (b + c) (by omega)
  have x₂ := choose_fact (b + c) b c rfl
  have y₁ := choose_fact (a + b + c) b (a + c) (by omega)
  have y₂ := choose_fact (a + c) a c rfl
  have p : 0 < fact a * fact b * fact c :=
    Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos c)
  apply Nat.eq_of_mul_eq_mul_right p
  rw [← x₂] at x₁
  rw [← y₂] at y₁
  calc choose (a + b + c) a * choose (b + c) b * (fact a * fact b * fact c)
      = choose (a + b + c) a * (fact a * (choose (b + c) b * (fact b * fact c))) := by ac_rfl
    _ = choose (a + b + c) b * (fact b * (choose (a + c) a * (fact a * fact c))) := by rw [x₁, y₁]
    _ = _ := by ac_rfl

/-! ### Sums over ranges -/

theorem range_left (n : Nat) (f : Nat → Int) :
    S (List.range (n + 1)) f = f 0 + S (List.range n) fun k => f (k + 1) := by
  rw [List.range_succ_eq_map, S_cons, S_map]

theorem range_right (n : Nat) (f : Nat → Int) :
    S (List.range (n + 1)) f = S (List.range n) f + f n := by
  rw [List.range_succ, S_append, S_cons, S_nil, Int.add_zero]

/-- A sum over a triangle, by rows and by columns. -/
theorem triangle (n : Nat) (F : Nat → Nat → Int) :
    S (List.range (n + 1)) (fun k => S (List.range (n - k + 1)) fun j => F k j)
      = S (List.range (n + 1)) fun j => S (List.range (n - j + 1)) fun k => F k j := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    have x : S (List.range (n + 2)) (fun j => S (List.range (n + 1 - j + 1)) fun k => F k j)
        = S (List.range (n + 2)) (fun j => F 0 j)
          + S (List.range (n + 2)) fun j => S (List.range (n + 1 - j)) fun k => F (k + 1) j := by
      rw [← S_add]
      apply S_congr
      intro j _
      rw [range_left]
    have y : S (List.range (n + 2)) (fun j => S (List.range (n + 1 - j)) fun k => F (k + 1) j)
        = S (List.range (n + 1)) fun j => S (List.range (n - j + 1)) fun k => F (k + 1) j := by
      rw [range_right, Nat.sub_self, List.range_zero, S_nil, Int.add_zero]
      apply S_congr
      intro j hj
      rw [show n + 1 - j = n - j + 1 by have := List.mem_range.1 hj; omega]
    rw [x, y, ← ih fun k j => F (k + 1) j, range_left]
    congr 1
    apply S_congr
    intro k _
    rw [show n + 1 - (k + 1) = n - k by omega]

/-- The numbers `a 0 = 1` and `a (m + 1) = ∑ k * choose (2 m + 2) (2 k + 2) * a (m - k)`. -/
def a : Nat → Int
  | 0 => 1
  | m + 1 => dot (seq m) fun k => k * choose (2 * m + 2) (2 * k + 2)

theorem dot_seq (m : Nat) (f : Nat → Int) :
    dot (seq m) f = S (List.range (m + 1)) fun j => a (m - j) * f j := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    show a (m + 1) * f 0 + dot (seq m) (fun k => f (k + 1)) = _
    rw [ih fun k => f (k + 1), range_left (m + 1)]
    congr 1
    apply S_congr
    intro j _
    rw [show m + 1 - (j + 1) = m - j by omega]

/-- The recursion for `a` in one formula. -/
theorem a_sum (m : Nat) : S (List.range (m + 1)) (fun k =>
    a (m - k) * ((1 - k) * choose (2 * m) (2 * k))) = if m = 0 then 1 else 0 := by
  rw [← dot_seq m fun k => (1 - (k : Int)) * choose (2 * m) (2 * k)]
  cases m with
  | zero => rfl
  | succ m =>
    rw [seq, dot, ite_eq_right (Nat.succ_ne_zero m)]
    have : (fun k : Nat => (1 - ((k + 1 : Nat) : Int)) * choose (2 * (m + 1)) (2 * (k + 1)))
        = fun k : Nat => (-1) * ((k : Int) * choose (2 * m + 2) (2 * k + 2)) := by
      funext k
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
      grind
    rw [this, dot_mul]
    simp only [Nat.mul_zero, choose]
    omega

/-- **Two rows.** For every `N`
`∑ choose (2 N) (2 k) * 2 ^ k * (1 - k) * D (N - k) = 2 ^ N`, where `k` runs from 0 to `N`.
Divided by `(2 N)!` this is the coefficient of `t ^ (2 N)` in
`(∑ D N * t ^ (2 N) / (2 N)!) * (cosh x - (x / 2) * sinh x) = cosh x` with `x = √2 * t`. -/
theorem series (N : Nat) : ((List.range (N + 1)).map fun k =>
    (choose (2 * N) (2 * k) : Int) * 2 ^ k * (1 - k) * D (N - k)).sum = 2 ^ N := by
  show S (List.range (N + 1)) (fun k =>
    (choose (2 * N) (2 * k) : Int) * 2 ^ k * (1 - k) * D (N - k)) = 2 ^ N
  let F : Nat → Nat → Int := fun k j =>
    choose (2 * N) (2 * j) * (a (N - j - k) * ((1 - k) * choose (2 * (N - j)) (2 * k)))
  have x : S (List.range (N + 1)) (fun k =>
      (choose (2 * N) (2 * k) : Int) * 2 ^ k * (1 - k) * D (N - k))
      = 2 ^ N * S (List.range (N + 1)) fun k => S (List.range (N - k + 1)) fun j => F k j := by
    rw [← S_mul]
    apply S_congr
    intro k hk
    have hk := List.mem_range.1 hk
    rw [D_closed, dot_seq]
    have p : (2 : Int) ^ N = 2 ^ k * 2 ^ (N - k) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [show (choose (2 * N) (2 * k) : Int) * 2 ^ k * (1 - k) * (2 ^ (N - k) *
        S (List.range (N - k + 1)) fun j => a (N - k - j) * choose (2 * (N - k)) (2 * j))
      = 2 ^ N * ((choose (2 * N) (2 * k) * (1 - k)) *
        S (List.range (N - k + 1)) fun j => a (N - k - j) * choose (2 * (N - k)) (2 * j)) by
      rw [p]; grind, ← S_mul]
    congr 1
    apply S_congr
    intro j hj
    have hj := List.mem_range.1 hj
    have w := choose_swap (2 * k) (2 * j) (2 * (N - k - j))
    rw [show 2 * k + 2 * j + 2 * (N - k - j) = 2 * N by omega,
      show 2 * j + 2 * (N - k - j) = 2 * (N - k) by omega,
      show 2 * k + 2 * (N - k - j) = 2 * (N - j) by omega] at w
    have w' : (choose (2 * N) (2 * k) : Int) * choose (2 * (N - k)) (2 * j)
        = choose (2 * N) (2 * j) * choose (2 * (N - j)) (2 * k) := by exact_mod_cast w
    show _ = (choose (2 * N) (2 * j) : Int) *
      (a (N - j - k) * ((1 - k) * choose (2 * (N - j)) (2 * k)))
    rw [show N - j - k = N - k - j by omega]
    calc (choose (2 * N) (2 * k) : Int) * (1 - k) * (a (N - k - j) * choose (2 * (N - k)) (2 * j))
        = (1 - k) * a (N - k - j) * (choose (2 * N) (2 * k) * choose (2 * (N - k)) (2 * j)) := by
          grind
      _ = _ := by rw [w']; grind
  rw [x, triangle]
  have y : ∀ j ∈ List.range (N + 1), S (List.range (N - j + 1)) (fun k => F k j)
      = if N - j = 0 then (1 : Int) else 0 := by
    intro j _
    rw [S_mul, a_sum]
    split
    · rename_i z
      have := choose_fact (2 * N) (2 * N) 0 rfl
      have q : choose (2 * N) (2 * j) = 1 := by
        rw [show 2 * j = 2 * N by have := List.mem_range.1 ‹_›; omega]
        apply Nat.eq_of_mul_eq_mul_right (fact_pos (2 * N))
        rw [Nat.one_mul]; simpa [fact] using this
      rw [q]; rfl
    · exact Int.mul_zero _
  rw [S_congr y, range_right]
  have z : S (List.range N) (fun j => if N - j = 0 then (1 : Int) else 0)
      = S (List.range N) fun _ => 0 * 1 := by
    apply S_congr
    intro j hj
    rw [ite_eq_right (by have := List.mem_range.1 hj; omega)]; rfl
  rw [z, S_mul, Nat.sub_self]; simp

/-- The first values. -/
theorem values : (List.range 8).map D = [1, 2, 8, 144, 3200, 152320, 8672256, 785483776] := by
  have : D = fun N => 2 ^ N * dot (seq N) fun k => choose (2 * N) (2 * k) := funext D_closed
  rw [this]; decide +kernel

end TwoRows

#print axioms TwoRows.series
#print axioms TwoRows.values
