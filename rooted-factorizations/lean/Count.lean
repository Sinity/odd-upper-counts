/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

The number of rooted factorizations if the roots form one cycle.

Let `π` be a permutation of a finite set with `n` roots and `m` other elements such that the roots form one cycle of `π`. `number`
gives the number of all pairs of permutations with the product `π` in which every cycle contains exactly one root. It is the formula
with a Legendre polynomial, together with the condition for a positive number and the value in the smallest case.
`integral_unique` shows that the integral in the formula does not depend on the coefficients that are used to describe the
polynomial.

The proof is by induction on `m`. Let `S` be the set of the elements that are not roots. In each factorization `(s, t)` the
permutation `t` maps every root into `S`, except in the case `n = 1`, `m = 0`. So there are exactly `m - n` elements `u` of `S` such
that the element `b` with `t b = u` is in `S`, too (`Fac.inner`). If `u` is taken out of both permutations, there remains a
factorization of the permutation `cut π u b`, and all of them arise in this way (`fac_move`). In `cut π u b` a cycle is split or two
cycles are joined. This gives a recursion for `m ≠ n`. For `m = n` the factorizations are described directly (`known_equal`).

To solve the recursion, let `App μ g p q` be the value of a linear functional `g` at the polynomial `x ^ p * y ^ q` times the
product of all `x ^ k - y ^ k`, where `k` runs over the lengths `μ` of the cycles. `split_join` and `select_dual` are the sums over all
`b` and `u`. They need only the relation `x = y + 1` and the differential equation of the Legendre polynomials, `power_dual`.

Lean core library only.
-/

import Rooted

namespace Factor

/-! ### Functionals on polynomials -/

/-- Let `g p q` be the value of a linear functional at the polynomial `x ^ p * y ^ q`. Then `App μ g p q` is its value at
`x ^ p * y ^ q * ∏ (x ^ k - y ^ k)`, where `k` runs over the list `μ`. -/
def App : List Nat → (Nat → Nat → Rat) → Nat → Nat → Rat
  | [], g, p, q => g p q
  | k :: μ, g, p, q => App μ g (p + k) q - App μ g p (q + k)

/-- The functional respects the relation `x = y + 1`. -/
def Shift (g : Nat → Nat → Rat) : Prop := ∀ p q, g (p + 1) q = g p (q + 1) + g p q

theorem App_append (ν : List Nat) (g : Nat → Nat → Rat) : ∀ (μ : List Nat) (p q : Nat), App (μ ++ ν) g p q = App μ (App ν g) p q
  | [], _, _ => rfl
  | k :: μ, p, q => by
    show App (μ ++ ν) g (p + k) q - App (μ ++ ν) g p (q + k) = App μ (App ν g) (p + k) q - App μ (App ν g) p (q + k)
    rw [App_append ν g μ, App_append ν g μ]

theorem App_perm (g : Nat → Nat → Rat) {μ ν : List Nat} (h : μ.Perm ν) : ∀ p q, App μ g p q = App ν g p q := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons k _ ih => intro p q; show App _ g _ _ - App _ g _ _ = App _ g _ _ - App _ g _ _; rw [ih, ih]
  | swap a b l =>
    intro p q
    show (App l g (p + b + a) q - App l g (p + b) (q + a)) - (App l g (p + a) (q + b) - App l g p (q + b + a)) =
      (App l g (p + a + b) q - App l g (p + a) (q + b)) - (App l g (p + b) (q + a) - App l g p (q + a + b))
    rw [Nat.add_right_comm p b a, Nat.add_right_comm q b a]; grind
  | trans _ _ ih ih' => intro p q; rw [ih, ih']

theorem App_shift {g : Nat → Nat → Rat} (h : Shift g) : ∀ μ : List Nat, Shift (App μ g)
  | [] => h
  | k :: μ => by
    have ih := App_shift h μ
    intro p q
    show App μ g (p + 1 + k) q - App μ g (p + 1) (q + k) = (App μ g (p + k) (q + 1) - App μ g p (q + 1 + k)) +
      (App μ g (p + k) q - App μ g p (q + k))
    rw [Nat.add_right_comm p 1 k, Nat.add_right_comm q 1 k, ih, ih]; grind

theorem App_linear (c : Rat) (g h : Nat → Nat → Rat) : ∀ (μ : List Nat) (p q : Nat),
    App μ (fun p q => c * g p q + h p q) p q = c * App μ g p q + App μ h p q
  | [], _, _ => rfl
  | k :: μ, p, q => by
    show App μ _ _ _ - App μ _ _ _ = c * (App μ g _ _ - App μ g _ _) + (App μ h _ _ - App μ h _ _)
    rw [App_linear c g h μ, App_linear c g h μ]; grind

/-- The sum of `w (i + 1) (j - 1)`, `w (i + 2) (j - 2)`, …, `w (i + j) 0`. -/
def splits (w : Nat → Nat → Rat) : Nat → Nat → Rat
  | _, 0 => 0
  | i, j + 1 => w (i + 1) j + splits w (i + 1) j

theorem splits_sub (w w' : Nat → Nat → Rat) : ∀ j i, splits (fun a b => w a b - w' a b) i j = splits w i j - splits w' i j
  | 0, _ => by show (0 : Rat) = 0 - 0; grind
  | j + 1, i => by
    show _ - _ + splits _ _ _ = (_ + splits _ _ _) - (_ + splits _ _ _)
    rw [splits_sub w w' j]; grind

theorem splits_congr {w w' : Nat → Nat → Rat} (h : ∀ i j, w i j = w' i j) (i j : Nat) : splits w i j = splits w' i j := by
  rw [show w = w' from funext fun a => funext fun b => h a b]

theorem splits_eq {g : Nat → Nat → Rat} (h : Shift g) (p q : Nat) : ∀ j i, splits (fun i j => App [i, j] g p q) i j =
    j * (g (p + i + j) q + g p (q + i + j)) - (g (p + i + j + 1) q - g (p + i + 1) (q + j)) - (g (p + j) (q + i + 1) - g p (q + i + j + 1))
  | 0, i => by show (0 : Rat) = _; simp only [Nat.add_zero]; grind
  | j + 1, i => by
    show ((g (p + (i + 1) + j) q - g (p + (i + 1)) (q + j)) - (g (p + j) (q + (i + 1)) - g p (q + (i + 1) + j))) + splits _ (i + 1) j = _
    rw [splits_eq h p q j (i + 1)]
    have e1 := h (p + i + 1) (q + j)
    have e2 := h (p + j) (q + i + 1)
    have a1 : p + (i + 1) + j = p + i + (j + 1) := by omega
    have a2 : q + (i + 1) + j = q + i + (j + 1) := by omega
    have a3 : p + (i + 1) = p + i + 1 := rfl
    have a4 : q + (i + 1) = q + i + 1 := rfl
    have a5 : p + (j + 1) = p + j + 1 := rfl
    have a6 : q + (j + 1) = q + j + 1 := rfl
    rw [a1, a2, a3, a4, a5, a6]
    grind

/-- One entry `l` is taken out of the list, multiplied by `l`, and replaced by the operation `Q l`. The sum over all entries. -/
def Sel (Q : Nat → Nat → Nat → Rat) : List Nat → Nat → Nat → Rat
  | [], _, _ => 0
  | l :: ν, p, q => l * App ν (Q l) p q + Sel Q ν (p + l) q - Sel Q ν p (q + l)

/-- The functional `f ↦ g ((x y f)')`. -/
def Dual (g : Nat → Nat → Rat) (p q : Nat) : Rat := (p + 1) * g p (q + 1) + (q + 1) * g (p + 1) q

/-- The sum over all ways to split the cycle of length `a + 1` or to join it with another one. -/
theorem split_join {g : Nat → Nat → Rat} (h : Shift g) (a : Nat) : ∀ (ν : List Nat) (p q : Nat),
    splits (fun i j => App (i :: j :: ν) g p q) 0 a + Sel (fun l => App [a + l] g) ν p q =
      (ν.sum + a) * App ((a + 1) :: ν) g p q - App (a :: ν) (Dual g) p q +
        p * App (a :: ν) g p (q + 1) + q * App (a :: ν) g (p + 1) q
  | [], p, q => by
    have e := splits_eq h p q a 0
    have e1 := h (p + a) q
    have e2 := h p (q + a)
    have a1 : p + 1 + a = p + a + 1 := by omega
    have a2 : q + 1 + a = q + a + 1 := by omega
    show splits (fun i j => App [i, j] g p q) 0 a + 0 = (([] : List Nat).sum + a) * (g (p + (a + 1)) q - g p (q + (a + 1))) -
      (Dual g (p + a) q - Dual g p (q + a)) + p * (g (p + a) (q + 1) - g p (q + 1 + a)) + q * (g (p + 1 + a) q - g (p + 1) (q + a))
    rw [e]; simp only [Dual, List.sum_nil, Nat.add_zero, a1, a2]
    rw [show p + (a + 1) = p + a + 1 from rfl, show q + (a + 1) = q + a + 1 from rfl]
    grind
  | l :: ν, p, q => by
    have ih1 := split_join h a ν (p + l) q
    have ih2 := split_join h a ν p (q + l)
    have s : splits (fun i j => App (i :: j :: l :: ν) g p q) 0 a =
        splits (fun i j => App (i :: j :: ν) g (p + l) q) 0 a - splits (fun i j => App (i :: j :: ν) g p (q + l)) 0 a := by
      rw [← splits_sub]
      refine splits_congr (fun i j => ?_) 0 a
      have : (i :: j :: l :: ν).Perm (l :: i :: j :: ν) := ((List.Perm.swap l j ν).cons i).trans (.swap l i _)
      exact App_perm g this p q
    have c : ∀ (k : Nat) (f : Nat → Nat → Rat) (p q : Nat), App (k :: l :: ν) f p q = App (k :: ν) f (p + l) q - App (k :: ν) f p (q + l) :=
      fun k f p q => App_perm f (.swap l k ν) p q
    have hs := App_shift h ν
    show splits _ 0 a + (l * App ν (App [a + l] g) p q + Sel _ ν (p + l) q - Sel _ ν p (q + l)) = _
    have j1 : App ν (App [a + l] g) p q = App ν g (p + (a + l)) q - App ν g p (q + (a + l)) := by
      rw [← App_append]; exact App_perm g (List.perm_append_comm (l₁ := ν) (l₂ := [a + l])) p q
    rw [s, j1, c, c, c, c]
    have d1 : App (a :: ν) g (p + l) (q + 1) = App ν g (p + l + a) (q + 1) - App ν g (p + l) (q + 1 + a) := rfl
    have d2 : App (a :: ν) g (p + 1) (q + l) = App ν g (p + 1 + a) (q + l) - App ν g (p + 1) (q + l + a) := rfl
    have d3 : App ((a + 1) :: ν) g (p + l) q = App ν g (p + l + (a + 1)) q - App ν g (p + l) (q + (a + 1)) := rfl
    have d4 : App ((a + 1) :: ν) g p (q + l) = App ν g (p + (a + 1)) (q + l) - App ν g p (q + l + (a + 1)) := rfl
    have t1 := hs (p + l + a) q
    have t2 := hs p (q + l + a)
    have b1 : p + (a + l) = p + l + a := by omega
    have b2 : q + (a + l) = q + l + a := by omega
    have b3 : q + 1 + a = q + (a + 1) := by omega
    have b4 : p + 1 + a = p + (a + 1) := by omega
    have b5 : p + l + 1 = p + 1 + l := by omega
    have b6 : q + l + 1 = q + 1 + l := by omega
    have b7 : p + l + (a + 1) = p + l + a + 1 := rfl
    have b8 : q + l + (a + 1) = q + l + a + 1 := rfl
    rw [b5] at ih1; rw [b6] at ih2
    rw [b1, b2]
    rw [b3] at d1; rw [b4] at d2; rw [b7] at d3; rw [b8] at d4
    simp only [List.sum_cons]
    grind

/-! ### Moments of the Legendre polynomials -/

/-- The integral of `P (2 x - 1) * x ^ j` over `[0, 1]`, where `P` is the Legendre polynomial of degree `k`, see `moment_spec`. -/
def moment : Nat → Nat → Rat
  | 0, j => 1 / (j + 1)
  | k + 1, j => moment k j * (j - k) / (j + k + 2)

theorem moment_step (k j : Nat) : moment (k + 1) j * (j + k + 2) = moment k j * (j - k) := by
  show moment k j * (j - k) / (j + k + 2) * (j + k + 2) = _
  have : (j : Rat) + k + 2 ≠ 0 := by grind
  grind

theorem moment_diag : ∀ k j : Nat, (j + k + 2) * (j + k + 3) * moment (k + 1) (j + 1) = (j + 1) * (j + 1) * moment k j
  | 0, j => by
    have h := moment_step 0 (j + 1)
    have h0 : moment 0 (j + 1) = 1 / ((j + 1 : Nat) + 1) := rfl
    have h1 : moment 0 j = 1 / (j + 1) := rfl
    have a : (j : Rat) + 1 ≠ 0 := by grind
    have b : (j : Rat) + 2 ≠ 0 := by grind
    rw [Rat.natCast_add] at h h0
    grind
  | k + 1, j => by
    have ih := moment_diag k j
    have h1 := moment_step (k + 1) (j + 1)
    have h2 := moment_step k j
    have a : (j : Rat) + k + 2 ≠ 0 := by grind
    have b : (j : Rat) + k + 3 ≠ 0 := by grind
    rw [Rat.natCast_add, Rat.natCast_add] at h1
    rw [Rat.natCast_add]
    grind

/-- The recursion in the exponent. -/
theorem moment_succ (k j : Nat) : ((j : Rat) + 1 - k) * (j + k + 2) * moment k (j + 1) = (j + 1) * (j + 1) * moment k j := by
  have h1 := moment_diag k j
  have h2 := moment_step k (j + 1)
  rw [Rat.natCast_add] at h2
  have b : (j : Rat) + k + 3 ≠ 0 := by grind
  grind

/-- The recursion of Bonnet. -/
theorem moment_bonnet (k j : Nat) : (k + 2) * moment (k + 2) j =
    (2 * k + 3) * (2 * moment (k + 1) (j + 1) - moment (k + 1) j) - (k + 1) * moment k j := by
  have h1 := moment_diag k j
  have h2 := moment_step k j
  have h3 := moment_step (k + 1) j
  rw [Rat.natCast_add] at h3
  have a : (j : Rat) + k + 2 ≠ 0 := by grind
  have b : (j : Rat) + k + 3 ≠ 0 := by grind
  grind

theorem moment_low : ∀ k j : Nat, j < k → moment k j = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j, h => by
    have h1 := moment_step k j
    have a : (j : Rat) + k + 2 ≠ 0 := by grind
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h' | h'
    · rw [moment_low k j h'] at h1; grind
    · subst h'; grind

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem moment_first : ∀ k : Nat, (fact (2 * k + 1) : Rat) * moment k k = fact k * fact k
  | 0 => by show ((1 : Nat) : Rat) * (1 / ((0 : Nat) + 1)) = ((1 : Nat) : Rat) * ((1 : Nat) : Rat); grind
  | k + 1 => by
    have ih := moment_first k
    have h := moment_diag k k
    have e : fact (2 * (k + 1) + 1) = (2 * k + 3) * ((2 * k + 2) * fact (2 * k + 1)) := rfl
    have e' : fact (k + 1) = (k + 1) * fact k := rfl
    rw [e, e']
    simp only [Rat.natCast_mul, Rat.natCast_add]
    grind

/-- The values at `x ^ p * (x - 1) ^ q`. -/
def power (u : Nat → Rat) (p : Nat) : Nat → Rat
  | 0 => u p
  | q + 1 => power u (p + 1) q - power u p q

theorem power_shift (u : Nat → Rat) : Shift (power u) := fun p q => by
  show _ = (power u (p + 1) q - power u p q) + power u p q; grind

/-- The differential equation of the Legendre polynomials. -/
theorem power_dual (k : Nat) : ∀ q p : Nat, p * Dual (power (moment k)) (p - 1) q + q * Dual (power (moment k)) p (q - 1) =
    k * (k + 1) * power (moment k) p q
  | 0, 0 => by
    show ((0 : Nat) : Rat) * _ + ((0 : Nat) : Rat) * _ = k * (k + 1) * moment k 0
    cases k with
    | zero => grind
    | succ k => rw [moment_low (k + 1) 0 (Nat.succ_pos k)]; grind
  | 0, p + 1 => by
    have h := moment_succ k p
    show ((p + 1 : Nat) : Rat) * ((p + 1) * (moment k (p + 1) - moment k p) + (((0 : Nat) : Rat) + 1) * moment k (p + 1)) + ((0 : Nat) : Rat) * _ =
      k * (k + 1) * moment k (p + 1)
    grind
  | q + 1, p => by
    have h1 := power_dual k q (p + 1)
    have h2 := power_dual k q p
    have t := power_shift (moment k)
    generalize power (moment k) = g at h1 h2 t
    have t0 := t p q
    have e : k * (k + 1) * g p (q + 1) = ((p + 1 : Nat) : Rat) * Dual g (p + 1 - 1) q +
        q * Dual g (p + 1) (q - 1) - (p * Dual g (p - 1) q + q * Dual g p (q - 1)) := by
      rw [h1, h2]; grind
    rw [e]
    simp only [Dual, Nat.add_sub_cancel]
    cases p with
    | zero =>
      cases q with
      | zero => have t1 := t 0 1; simp only [Nat.zero_sub]; grind
      | succ q => have t1 := t 0 (q + 1 + 1); have t2 := t 1 q; have t3 := t 0 q; simp only [Nat.add_sub_cancel, Nat.zero_sub]; grind
    | succ p =>
      cases q with
      | zero => have t1 := t p 1; simp only [Nat.add_sub_cancel, Nat.zero_sub]; grind
      | succ q => have t1 := t p (q + 1 + 1); have t2 := t (p + 1 + 1) q; have t3 := t (p + 1) q; simp only [Nat.add_sub_cancel]; grind

/-- The sum of the entries of the list, each multiplied by the value with the derivative of its factor. -/
theorem select_dual {g : Nat → Nat → Rat} {c : Rat} (h : ∀ q p : Nat, p * Dual g (p - 1) q + q * Dual g p (q - 1) = c * g p q) :
    ∀ (μ : List Nat), (∀ k ∈ μ, 0 < k) → ∀ p q : Nat, Sel (fun l => App [l - 1] (Dual g)) μ p q +
      p * App μ (Dual g) (p - 1) q + q * App μ (Dual g) p (q - 1) = c * App μ g p q
  | [], _, p, q => by show 0 + _ * Dual g _ _ + _ * Dual g _ _ = _ * g _ _; rw [← h q p]; grind
  | l :: ν, hl, p, q => by
    have ih1 := select_dual h ν (fun k hk => hl k (.tail _ hk)) (p + l) q
    have ih2 := select_dual h ν (fun k hk => hl k (.tail _ hk)) p (q + l)
    have l0 := hl l (.head _)
    obtain ⟨a, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
    have j1 : App ν (App [a + 1 - 1] (Dual g)) p q = App ν (Dual g) (p + a) q - App ν (Dual g) p (q + a) := by
      rw [← App_append]; exact App_perm (Dual g) (List.perm_append_comm (l₁ := ν) (l₂ := [a + 1 - 1])) p q
    show ((a + 1 : Nat) : Rat) * App ν (App [a + 1 - 1] (Dual g)) p q + Sel _ ν (p + (a + 1)) q - Sel _ ν p (q + (a + 1)) +
      p * (App ν (Dual g) (p - 1 + (a + 1)) q - App ν (Dual g) (p - 1) (q + (a + 1))) +
      q * (App ν (Dual g) (p + (a + 1)) (q - 1) - App ν (Dual g) p (q - 1 + (a + 1))) = c * (App ν g (p + (a + 1)) q - App ν g p (q + (a + 1)))
    rw [j1]
    have b1 : p + (a + 1) - 1 = p + a := rfl
    have b2 : q + (a + 1) - 1 = q + a := rfl
    rw [b1] at ih1; rw [b2] at ih2
    have c1 : (p : Rat) * App ν (Dual g) (p - 1 + (a + 1)) q = p * App ν (Dual g) (p + a) q := by
      cases p with
      | zero => grind
      | succ p => rw [show p + 1 - 1 + (a + 1) = p + 1 + a by omega]
    have c2 : (q : Rat) * App ν (Dual g) p (q - 1 + (a + 1)) = q * App ν (Dual g) p (q + a) := by
      cases q with
      | zero => grind
      | succ q => rw [show q + 1 - 1 + (a + 1) = q + 1 + a by omega]
    grind

/-- If `g` has the value `c` at all polynomials of the degree `p + q + j`, then its value at `x ^ (j + 1) - y ^ (j + 1)` is `(j + 1) c`. -/
theorem telescope {g : Nat → Nat → Rat} (h : Shift g) {c : Rat} : ∀ j p q : Nat, (∀ p' q', p' + q' = p + q + j → g p' q' = c) →
    g (p + (j + 1)) q - g p (q + (j + 1)) = (j + 1) * c
  | 0, p, q, hc => by
    have := h p q
    have := hc p q rfl
    show g (p + 1) q - g p (q + 1) = _
    grind
  | j + 1, p, q, hc => by
    have ih := telescope h j p (q + 1) (fun p' q' e => hc p' q' (by omega))
    have e1 := h (p + (j + 1)) q
    have e2 := hc (p + (j + 1)) q (by omega)
    rw [show q + 1 + (j + 1) = q + (j + 1 + 1) by omega] at ih
    show g (p + (j + 1) + 1) q - _ = _
    grind

theorem App_degree {g : Nat → Nat → Rat} (h : Shift g) {c : Rat} : ∀ μ : List Nat, (∀ k ∈ μ, 0 < k) → ∀ p q : Nat,
    (∀ p' q', p' + q' = p + q + down μ → g p' q' = c) → App μ g p q = c * μ.prod
  | [], _, p, q, hc => by show g p q = c * ((1 : Nat) : Rat); rw [hc p q rfl]; grind
  | l :: ν, hl, p, q, hc => by
    have l0 := hl l (.head _)
    obtain ⟨a, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
    have := telescope (App_shift h ν) (c := c * ν.prod) a p q (fun p' q' e => App_degree h ν (fun k hk => hl k (.tail _ hk)) p' q'
      (fun p'' q'' e' => hc p'' q'' (by rw [down_cons]; omega)))
    show App ν g (p + (a + 1)) q - App ν g p (q + (a + 1)) = c * (((a + 1) :: ν).prod : Nat)
    rw [this, List.prod_cons, Rat.natCast_mul]; grind

theorem power_const {u : Nat → Rat} {k : Nat} {c : Rat} (h : ∀ j, j < k → u j = 0) (h' : u k = c) : ∀ q p : Nat,
    (p + q < k → power u p q = 0) ∧ (p + q = k → power u p q = c)
  | 0, p => ⟨fun a => h p a, fun a => by have a : p = k := a; subst a; exact h'⟩
  | q + 1, p => by
    have h1 := power_const h h' q (p + 1)
    have h2 := power_const h h' q p
    refine ⟨fun a => ?_, fun a => ?_⟩
    · show power u (p + 1) q - power u p q = 0; rw [h1.1 (by omega), h2.1 (by omega)]; grind
    · show power u (p + 1) q - power u p q = c; rw [h1.2 (by omega), h2.1 (by omega)]; grind

/-! ### Polynomials and integrals -/

/-- The value at `x` of the polynomial with the coefficients `c`, beginning with the constant term. -/
def eval : List Rat → Rat → Rat
  | [], _ => 0
  | a :: c, x => a + x * eval c x

/-- A linear functional on polynomials. The value at `x ^ i` is `u i`. -/
def app : (Nat → Rat) → List Rat → Rat
  | _, [] => 0
  | u, a :: c => a * u 0 + app (fun i => u (i + 1)) c

/-- The integral of the polynomial over `[0, 1]`. -/
def integral (c : List Rat) : Rat := app (fun i => 1 / (i + 1)) c

def padd : List Rat → List Rat → List Rat
  | [], d => d
  | c, [] => c
  | a :: c, b :: d => (a + b) :: padd c d

def smul (a : Rat) (c : List Rat) : List Rat := c.map (a * ·)

def pmul : List Rat → List Rat → List Rat
  | [], _ => []
  | a :: c, d => padd (smul a d) (0 :: pmul c d)

theorem eval_padd (x : Rat) : ∀ c d, eval (padd c d) x = eval c x + eval d x
  | [], d => by simp only [padd, eval]; grind
  | a :: c, [] => by simp only [padd, eval]; grind
  | a :: c, b :: d => by simp only [padd, eval]; rw [eval_padd x c d]; grind

theorem eval_smul (a x : Rat) : ∀ c, eval (smul a c) x = a * eval c x
  | [] => by show (0 : Rat) = a * 0; grind
  | b :: c => by show a * b + x * eval (smul a c) x = a * (b + x * eval c x); rw [eval_smul a x c]; grind

theorem eval_pmul (x : Rat) (d : List Rat) : ∀ c, eval (pmul c d) x = eval c x * eval d x
  | [] => by show (0 : Rat) = 0 * _; grind
  | a :: c => by simp only [pmul, eval]; rw [eval_padd, eval_smul]; simp only [eval]; rw [eval_pmul x d c]; grind

theorem app_padd : ∀ (u : Nat → Rat) (c d : List Rat), app u (padd c d) = app u c + app u d
  | u, [], d => by simp only [padd, app]; grind
  | u, a :: c, [] => by simp only [padd, app]; grind
  | u, a :: c, b :: d => by simp only [padd, app]; rw [app_padd _ c d]; grind

theorem app_smul (a : Rat) : ∀ (u : Nat → Rat) (c : List Rat), app u (smul a c) = a * app u c
  | u, [] => by show (0 : Rat) = a * 0; grind
  | u, b :: c => by show a * b * u 0 + app _ (smul a c) = a * (b * u 0 + app _ c); rw [app_smul a _ c]; grind

theorem app_linear (a : Rat) : ∀ (c : List Rat) (u v : Nat → Rat), app (fun i => a * u i + v i) c = a * app u c + app v c
  | [], u, v => by show (0 : Rat) = a * 0 + 0; grind
  | b :: c, u, v => by
    show b * (a * u 0 + v 0) + app (fun i => a * u (i + 1) + v (i + 1)) c = a * (b * u 0 + app _ c) + (b * v 0 + app _ c)
    rw [app_linear a c]; grind

theorem app_zero : ∀ (c : List Rat), app (fun _ => 0) c = 0
  | [] => rfl
  | b :: c => by show b * 0 + app (fun _ => 0) c = 0; rw [app_zero c]; grind

/-- Multiplication by `c` as an operation on functionals. -/
theorem app_pmul : ∀ (c d : List Rat) (u : Nat → Rat), app u (pmul c d) = app (fun j => app (fun i => u (i + j)) c) d
  | [], d, u => (app_zero d).symm
  | a :: c, d, u => by
    show app u (padd (smul a d) (0 :: pmul c d)) = app (fun j => a * u (0 + j) + app (fun i => u (i + 1 + j)) c) d
    rw [app_padd, app_smul, app_linear a d (fun j => u (0 + j)) (fun j => app (fun i => u (i + 1 + j)) c)]
    show _ + (0 * u 0 + app (fun i => u (i + 1)) (pmul c d)) = _
    rw [app_pmul c d]
    have e1 : (fun j => u (0 + j)) = u := funext fun j => by rw [Nat.zero_add]
    have e2 : (fun j => app (fun i => u (i + j + 1)) c) = fun j => app (fun i => u (i + 1 + j)) c :=
      funext fun j => congrArg (fun v => app v c) (funext fun i => by rw [Nat.add_right_comm])
    rw [e1, e2]; grind

theorem eval_bound : ∀ c : List Rat, ∃ B : Rat, 0 ≤ B ∧ ∀ x, 0 ≤ x → x ≤ 1 → -B ≤ eval c x ∧ eval c x ≤ B
  | [] => ⟨0, by grind, fun x _ _ => by show -0 ≤ (0 : Rat) ∧ (0 : Rat) ≤ 0; grind⟩
  | a :: c => by
    obtain ⟨B, h0, h⟩ := eval_bound c
    refine ⟨(if 0 ≤ a then a else -a) + B, by split <;> grind, fun x h1 h2 => ?_⟩
    obtain ⟨h3, h4⟩ := h x h1 h2
    have h5 : x * -B ≤ x * eval c x := Rat.mul_le_mul_of_nonneg_left h3 h1
    have h6 : x * eval c x ≤ x * B := Rat.mul_le_mul_of_nonneg_left h4 h1
    have h7 : x * B ≤ 1 * B := Rat.mul_le_mul_of_nonneg_right h2 h0
    show _ ≤ a + x * eval c x ∧ a + x * eval c x ≤ _
    split <;> grind

/-- A polynomial that is zero on the unit interval has only zero coefficients. -/
theorem zero_of_eval : ∀ c : List Rat, (∀ x, 0 < x → x ≤ 1 → eval c x = 0) → ∀ a ∈ c, a = 0
  | [], _, _, h => by cases h
  | b :: c, h, a, ha => by
    have hb : b = 0 := by
      apply Classical.byContradiction
      intro hb
      obtain ⟨B, h0, hB⟩ := eval_bound c
      let s : Rat := if 0 ≤ b then b else -b
      have s0 : 0 < s := by show 0 < (if 0 ≤ b then b else -b); split <;> grind
      have t0 : 0 < s + B + 1 := by grind
      have x0 : 0 < s / (s + B + 1) := by rw [Rat.div_def]; exact Rat.mul_pos s0 (Rat.inv_pos.mpr t0)
      have xs : s / (s + B + 1) * (s + B + 1) = s := by have : s + B + 1 ≠ 0 := by grind
                                                        grind
      generalize s / (s + B + 1) = x at x0 xs
      have x1 : x ≤ 1 := by
        apply Classical.byContradiction
        intro hx
        have : 1 * (s + B + 1) ≤ x * (s + B + 1) := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
        grind
      obtain ⟨h3, h4⟩ := hB x (by grind) x1
      have h5 : x * -B ≤ x * eval c x := Rat.mul_le_mul_of_nonneg_left h3 (by grind)
      have h6 : x * eval c x ≤ x * B := Rat.mul_le_mul_of_nonneg_left h4 (by grind)
      have h7 : 0 < x * (s + 1) := Rat.mul_pos x0 (by grind)
      have h8 : b + x * eval c x = 0 := h x x0 x1
      have h9 : s = b ∨ s = -b := by show (if 0 ≤ b then b else -b) = b ∨ (if 0 ≤ b then b else -b) = -b; split <;> grind
      grind
    rcases List.mem_cons.mp ha with h' | h'
    · rw [h', hb]
    · refine zero_of_eval c (fun x h1 h2 => ?_) a h'
      have : b + x * eval c x = 0 := h x h1 h2
      have : x * eval c x = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h3 | h3
      · grind
      · exact h3

theorem app_eq_zero : ∀ (c : List Rat) (u : Nat → Rat), (∀ a ∈ c, a = 0) → app u c = 0
  | [], _, _ => rfl
  | a :: c, u, h => by
    show a * u 0 + app _ c = 0
    rw [app_eq_zero c _ (fun b hb => h b (.tail _ hb)), h a (.head _)]; grind

/-- Two lists that describe the same polynomial give the same value. -/
theorem app_unique {c d : List Rat} (h : ∀ x, eval c x = eval d x) (u : Nat → Rat) : app u c = app u d := by
  have := app_eq_zero (padd c (smul (-1) d)) u (zero_of_eval _ (fun x _ _ => by rw [eval_padd, eval_smul, h]; grind))
  rw [app_padd, app_smul] at this; grind

/-! ### Legendre polynomials -/

/-- The Legendre polynomials, by the recursion of Bonnet. -/
def legendre : Nat → Rat → Rat
  | 0, _ => 1
  | 1, t => t
  | k + 2, t => ((2 * k + 3) * t * legendre (k + 1) t - (k + 1) * legendre k t) / (k + 2)

/-- The coefficients of `legendre k (2 * x - 1)` as a polynomial in `x`. -/
def legendreList : Nat → List Rat
  | 0 => [1]
  | 1 => [-1, 2]
  | k + 2 => smul (1 / (k + 2)) (padd (smul (2 * k + 3) (pmul [-1, 2] (legendreList (k + 1)))) (smul (-(k + 1)) (legendreList k)))

theorem eval_legendreList (x : Rat) : ∀ k, eval (legendreList k) x = legendre k (2 * x - 1)
  | 0 => by simp only [legendreList, eval, legendre]; grind
  | 1 => by simp only [legendreList, eval, legendre]; grind
  | k + 2 => by
    simp only [legendreList, legendre]
    rw [eval_smul, eval_padd, eval_smul, eval_smul, eval_pmul, eval_legendreList x (k + 1), eval_legendreList x k]
    simp only [eval]
    have : (k : Rat) + 2 ≠ 0 := by grind
    grind

/-- The numbers `moment k j` are the integrals of `legendre k (2 * x - 1) * x ^ j` over `[0, 1]`. -/
theorem moment_spec : ∀ k j : Nat, app (fun i => 1 / (((i + j : Nat) : Rat) + 1)) (legendreList k) = moment k j
  | 0, j => by
    show 1 * (1 / (((0 + j : Nat) : Rat) + 1)) + 0 = 1 / ((j : Rat) + 1)
    rw [Nat.zero_add]; grind
  | 1, j => by
    show -1 * (1 / (((0 + j : Nat) : Rat) + 1)) + (2 * (1 / (((0 + 1 + j : Nat) : Rat) + 1)) + 0) =
      1 / ((j : Rat) + 1) * (j - ((0 : Nat) : Rat)) / (j + ((0 : Nat) : Rat) + 2)
    have a : (j : Rat) + 1 ≠ 0 := by grind
    have b : (j : Rat) + 2 ≠ 0 := by grind
    rw [Nat.zero_add, Nat.zero_add, Rat.natCast_add]
    grind
  | k + 2, j => by
    simp only [legendreList]
    rw [app_smul, app_padd, app_smul, app_smul, app_pmul, moment_spec k j]
    have e : (fun j' => app (fun i => (fun i => 1 / (((i + j : Nat) : Rat) + 1)) (i + j')) [-1, 2]) =
        fun j' => 2 * (1 / (((j' + (j + 1) : Nat) : Rat) + 1)) + (-1 * (1 / (((j' + j : Nat) : Rat) + 1)) + 0) := by
      funext j'
      show -1 * (1 / (((0 + j' + j : Nat) : Rat) + 1)) + (2 * (1 / (((0 + 1 + j' + j : Nat) : Rat) + 1)) + 0) = _
      rw [show 0 + j' + j = j' + j by omega, show 0 + 1 + j' + j = j' + (j + 1) by omega]; grind
    rw [e, app_linear, app_linear, app_zero, moment_spec (k + 1) (j + 1), moment_spec (k + 1) j]
    have h := moment_bonnet k j
    have : (k : Rat) + 2 ≠ 0 := by grind
    have : moment (k + 2) j = (1 / ((k : Rat) + 2)) * ((k + 2) * moment (k + 2) j) := by grind
    rw [this, h]; grind

/-- Multiplication by `x ^ k`. -/
def timesX : Nat → List Rat → List Rat
  | 0, c => c
  | k + 1, c => 0 :: timesX k c

/-- Multiplication by `(x - 1) ^ k`. -/
def timesY : Nat → List Rat → List Rat
  | 0, c => c
  | k + 1, c => padd (0 :: timesY k c) (smul (-1) (timesY k c))

theorem eval_timesX (x : Rat) (c : List Rat) : ∀ k, eval (timesX k c) x = x ^ k * eval c x
  | 0 => by show eval c x = _; rw [Rat.pow_zero]; grind
  | k + 1 => by show 0 + x * eval (timesX k c) x = _; rw [eval_timesX x c k, Rat.pow_succ]; grind

theorem eval_timesY (x : Rat) (c : List Rat) : ∀ k, eval (timesY k c) x = (x - 1) ^ k * eval c x
  | 0 => by show eval c x = _; rw [Rat.pow_zero]; grind
  | k + 1 => by
    show eval (padd _ _) x = _
    rw [eval_padd, eval_smul, eval_timesY x c k, Rat.pow_succ]
    show 0 + x * eval (timesY k c) x + _ = _
    rw [eval_timesY x c k]; grind

theorem app_timesX (c : List Rat) : ∀ (k : Nat) (u : Nat → Rat), app u (timesX k c) = app (fun i => u (i + k)) c
  | 0, _ => rfl
  | k + 1, u => by
    show 0 * u 0 + app (fun i => u (i + 1)) (timesX k c) = _
    rw [app_timesX c k]
    have : (fun i => (fun i => u (i + 1)) (i + k)) = fun i => u (i + (k + 1)) := rfl
    rw [this]; grind

theorem power_succ (u : Nat → Rat) : ∀ q p, power (fun i => u (i + 1)) p q = power u (p + 1) q
  | 0, _ => rfl
  | q + 1, p => by show power _ (p + 1) q - power _ p q = _ - _; rw [power_succ u q, power_succ u q]

theorem app_timesY (c : List Rat) : ∀ (k : Nat) (u : Nat → Rat), app u (timesY k c) = app (fun i => power u i k) c
  | 0, _ => rfl
  | k + 1, u => by
    show app u (padd _ _) = app (fun i => power u (i + 1) k - power u i k) c
    rw [app_padd, app_smul]
    show 0 * u 0 + app (fun i => u (i + 1)) (timesY k c) + -1 * app u (timesY k c) = _
    rw [app_timesY c k, app_timesY c k]
    have e : (fun i => power u (i + 1) k - power u i k) = fun i => -1 * power u i k + power (fun i => u (i + 1)) i k := by
      funext i; rw [power_succ]; grind
    rw [e, app_linear]; grind

/-- Multiplication by the product of all `x ^ k - (x - 1) ^ k`, where `k` runs over the list. -/
def factors : List Nat → List Rat → List Rat
  | [], c => c
  | k :: μ, c => padd (timesX k (factors μ c)) (smul (-1) (timesY k (factors μ c)))

theorem eval_factors (x : Rat) (c : List Rat) : ∀ μ : List Nat, eval (factors μ c) x = (μ.map (fun k => x ^ k - (x - 1) ^ k)).prod * eval c x
  | [] => by show eval c x = 1 * eval c x; grind
  | k :: μ => by
    show eval (padd _ _) x = ((x ^ k - (x - 1) ^ k) * (μ.map (fun k => x ^ k - (x - 1) ^ k)).prod) * eval c x
    rw [eval_padd, eval_smul, eval_timesX, eval_timesY, eval_factors x c μ]; grind

theorem power_power (u : Nat → Rat) (p q i : Nat) : ∀ k, power (fun i => power u (p + i) q) i k = power u (p + i) (q + k)
  | 0 => rfl
  | k + 1 => by
    show power (fun i => power u (p + i) q) (i + 1) k - power (fun i => power u (p + i) q) i k = power u (p + i + 1) (q + k) - power u (p + i) (q + k)
    rw [power_power u p q (i + 1) k, power_power u p q i k]; rfl

theorem app_factors (u : Nat → Rat) (c : List Rat) : ∀ (μ : List Nat) (p q : Nat),
    app (fun i => power u (p + i) q) (factors μ c) = App μ (fun p q => app (fun i => power u (p + i) q) c) p q
  | [], _, _ => rfl
  | k :: μ, p, q => by
    show app _ (padd _ _) = App μ _ (p + k) q - App μ _ p (q + k)
    rw [app_padd, app_smul, app_timesX, app_timesY, ← app_factors u c μ, ← app_factors u c μ]
    have e1 : (fun i => (fun i => power u (p + i) q) (i + k)) = fun i => power u (p + k + i) q := by
      funext i; show power u (p + (i + k)) q = _; rw [show p + (i + k) = p + k + i by omega]
    have e2 : (fun i => power (fun i => power u (p + i) q) i k) = fun i => power u (p + i) (q + k) :=
      funext fun i => power_power u p q i k
    rw [e1, e2]; grind

theorem power_app (u : Nat → Rat) (c : List Rat) : ∀ q p, power (fun j => app (fun i => u (i + j)) c) p q = app (fun i => power u (p + i) q) c
  | 0, p => congrArg (fun v => app v c) (funext fun i => by show u (i + p) = u (p + i); rw [Nat.add_comm])
  | q + 1, p => by
    show power _ (p + 1) q - power _ p q = app (fun i => power u (p + i + 1) q - power u (p + i) q) c
    rw [power_app u c q, power_app u c q]
    have e : (fun i => power u (p + i + 1) q - power u (p + i) q) = fun i => -1 * power u (p + i) q + power u (p + 1 + i) q := by
      funext i; rw [show p + 1 + i = p + i + 1 by omega]; grind
    rw [e, app_linear]; grind

/-- The integral of the theorem as a value of `App`. -/
theorem integral_factors (k : Nat) (μ : List Nat) : integral (factors μ (legendreList k)) = App μ (power (moment k)) 0 0 := by
  have h := app_factors (fun i => 1 / ((i : Rat) + 1)) (legendreList k) μ 0 0
  have e1 : (fun i => power (fun i => 1 / ((i : Rat) + 1)) (0 + i) 0) = fun i : Nat => 1 / ((i : Rat) + 1) := by
    funext i; show 1 / (((0 + i : Nat) : Rat) + 1) = _; rw [Nat.zero_add]
  have e2 : (fun p q => app (fun i => power (fun i => 1 / ((i : Rat) + 1)) (p + i) q) (legendreList k)) = power (moment k) := by
    funext p q
    rw [← power_app]
    exact congrArg (fun u => power u p q) (funext fun j => moment_spec k j)
  rw [e1, e2] at h
  exact h

theorem integral_spec {k : Nat} {μ : List Nat} {c : List Rat}
    (h : ∀ x, eval c x = legendre k (2 * x - 1) * (μ.map (fun k => x ^ k - (x - 1) ^ k)).prod) :
    integral c = App μ (power (moment k)) 0 0 := by
  rw [← integral_factors]
  exact app_unique (fun x => by rw [h, eval_factors, eval_legendreList, Rat.mul_comm]) _

open Classical

variable {V : Type}

/-! ### Sums over lists -/

def total {A : Type} (f : A → Rat) : List A → Rat
  | [] => 0
  | x :: l => f x + total f l

theorem total_append {A : Type} (f : A → Rat) (l' : List A) : ∀ l, total f (l ++ l') = total f l + total f l'
  | [] => by show _ = 0 + _; grind
  | x :: l => by show f x + total f (l ++ l') = f x + total f l + total f l'; rw [total_append f l' l]; grind

theorem total_perm {A : Type} (f : A → Rat) {l l' : List A} (h : l.Perm l') : total f l = total f l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => show _ + _ = _ + _; rw [ih]
  | swap x y l => show _ + (_ + _) = _ + (_ + _); grind
  | trans _ _ ih ih' => rw [ih, ih']

theorem total_congr {A : Type} {f g : A → Rat} : ∀ {l : List A}, (∀ x ∈ l, f x = g x) → total f l = total g l
  | [], _ => rfl
  | x :: l, h => by show _ + _ = _ + _; rw [h x (.head _), total_congr (fun y hy => h y (.tail _ hy))]

theorem total_linear {A : Type} (c : Rat) (f g : A → Rat) : ∀ l, total (fun x => c * f x + g x) l = c * total f l + total g l
  | [] => by show (0 : Rat) = c * 0 + 0; grind
  | x :: l => by show c * f x + g x + total _ l = c * (f x + _) + (g x + _); rw [total_linear c f g l]; grind

theorem total_const {A : Type} (c : Rat) : ∀ l : List A, total (fun _ => c) l = l.length * c
  | [] => by show (0 : Rat) = ((0 : Nat) : Rat) * c; grind
  | x :: l => by show c + total _ l = ((l.length + 1 : Nat) : Rat) * c; rw [total_const c l]; grind

theorem total_zero {A : Type} {f : A → Rat} {l : List A} (h : ∀ x ∈ l, f x = 0) : total f l = 0 := by
  rw [total_congr h, total_const]; grind

theorem total_comm {A B : Type} (f : A → B → Rat) (l' : List B) : ∀ l : List A,
    total (fun x => total (f x) l') l = total (fun y => total (fun x => f x y) l) l'
  | [] => (total_zero (l := l') (fun _ _ => rfl)).symm
  | x :: l => by
    show total (f x) l' + total _ l = total (fun y => f x y + total (fun x => f x y) l) l'
    rw [total_comm f l' l]
    have := total_linear 1 (f x) (fun y => total (fun x => f x y) l) l'
    rw [show (fun y => f x y + total (fun x => f x y) l) = fun y => 1 * f x y + total (fun x => f x y) l from
      funext fun y => by rw [Rat.one_mul], this, Rat.one_mul]

theorem total_nonneg {A : Type} {f : A → Rat} : ∀ {l : List A}, (∀ x ∈ l, 0 ≤ f x) → 0 ≤ total f l
  | [], _ => by show (0 : Rat) ≤ 0; grind
  | x :: l, h => by
    have h1 := h x (.head _)
    have h2 := total_nonneg (fun y hy => h y (.tail _ hy))
    show 0 ≤ f x + total f l; grind

theorem total_eq_zero {A : Type} {f : A → Rat} : ∀ {l : List A}, (∀ x ∈ l, 0 ≤ f x) → total f l = 0 → ∀ x ∈ l, f x = 0
  | [], _, _, _, hx => by cases hx
  | y :: l, h, h0, x, hx => by
    have h1 := h y (.head _)
    have h2 := total_nonneg (fun y hy => h y (.tail _ hy))
    have h3 : f y + total f l = 0 := h0
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; grind
    · exact total_eq_zero (fun y hy => h y (.tail _ hy)) (by grind) x e

/-- The value 1 if the statement is true, and 0 otherwise. -/
noncomputable def ind (p : Prop) : Rat := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> grind

theorem total_one {S : List V} : S.Nodup → ∀ {a : V}, a ∈ S → total (fun u => ind (a = u)) S = 1 := by
  induction S with
  | nil => intro _ a h; cases h
  | cons x S ih =>
    intro hn a ha
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    show ind (a = x) + total _ S = 1
    by_cases h : a = x
    · subst h
      have : total (fun u => ind (a = u)) S = 0 := total_zero (fun u hu => ind_false (fun e : a = u => h1 (by rw [e]; exact hu)))
      rw [ind_true rfl, this]; grind
    · rw [ind_false h, ih h2 ((List.mem_cons.mp ha).resolve_left h)]; grind

theorem total_filter {A : Type} (p : A → Prop) : ∀ l : List A, total (fun x => ind (p x)) l = (l.filter (fun x => decide (p x))).length
  | [] => rfl
  | x :: l => by
    show ind (p x) + total _ l = _
    rw [total_filter p l, List.filter_cons]
    by_cases h : p x
    · rw [ind_true h, ite_eq_left (decide_eq_true h), List.length_cons, Rat.natCast_add]; grind
    · rw [ind_false h, ite_eq_right (by simp [h])]; grind

/-! ### The number of elements with a property -/

/-- There are exactly `k` elements with the property `P`. -/
def Card {A : Type} (P : A → Prop) (k : Nat) : Prop := ∃ X : List A, X.Nodup ∧ (∀ a, a ∈ X ↔ P a) ∧ X.length = k

theorem Card.unique {A : Type} {P : A → Prop} {k k' : Nat} (h : Card P k) (h' : Card P k') : k = k' := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  rw [← h3, ← h3']
  exact ((List.perm_ext_iff_of_nodup h1 h1').mpr (fun a => (h2 a).trans (h2' a).symm)).length_eq

theorem finite_list {A : Type} {P : A → Prop} (X : List A) (h : ∀ a, P a → a ∈ X) : ∃ F : List A, F.Nodup ∧ ∀ a, a ∈ F ↔ P a := by
  obtain ⟨K, h1, h2⟩ := exists_dedup (X.filter (fun a => decide (P a)))
  refine ⟨K, h1, fun a => (h2 a).trans ?_⟩
  rw [List.mem_filter]
  exact ⟨fun b => of_decide_eq_true b.2, fun b => ⟨h a b, decide_eq_true b⟩⟩

/-! ### Rooted permutations -/

theorem Permutation.ext {s t : Permutation V} (h : ∀ x, s x = t x) : s = t := by
  have h1 : s.to = t.to := funext h
  have h2 : s.inv = t.inv := funext fun x => by
    apply s.inj; rw [s.to_inv, h]; exact (t.to_inv x).symm
  cases s; cases t; cases h1; cases h2; rfl

/-- There are only finitely many rooted permutations. -/
theorem rooted_list (L : List V) : ∀ S : List V, (L ++ S).Nodup → ∃ X : List (Permutation V), ∀ t, RootedOn (· ∈ L) (· ∈ S) t → t ∈ X
  | [], _ => ⟨[one], fun t h => by
      have : t = one := Permutation.ext (fun x => rooted_none h x)
      rw [this]; exact .head _⟩
  | u :: S, hn => by
    have hn' : (u :: (L ++ S)).Nodup := List.perm_middle.nodup_iff.mp hn
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn'
    have hu : u ∉ L := fun a => h1 (List.mem_append_left _ a)
    have hu' : u ∉ S := fun a => h1 (List.mem_append_right _ a)
    obtain ⟨X, hX⟩ := rooted_list L S h2
    refine ⟨X.flatMap (fun t => (L ++ u :: S).map (fun w => t.mul (swap u w))), fun t ht => ?_⟩
    have ht' : RootedOn (· ∈ L) (fun y => y = u ∨ y ∈ S) t := ht.congr (fun _ => Iff.rfl) (fun x => List.mem_cons)
    refine List.mem_flatMap.mpr ⟨_, hX _ (ht'.delete hu hu').2, List.mem_map.mpr ⟨t.inv u, ?_, ?_⟩⟩
    · exact List.mem_append.mpr (ht.act_inv (.inr (.head _)))
    · refine Permutation.ext (fun x => ?_)
      rw [mul_apply, mul_apply, swap_apply, swap_apply, sw_sw]

/-- The pair `t` consists of rooted permutations with the product `f`. The roots are the elements of `L`, the other elements in use
are those of `S`. -/
structure Fac (L S : List V) (f : V → V) (t : Permutation V × Permutation V) : Prop where
  left : RootedOn (· ∈ L) (· ∈ S) t.1
  right : RootedOn (· ∈ L) (· ∈ S) t.2
  eq : ∀ x, t.1 (t.2 x) = f x

theorem Fac.congr {L S S' : List V} {f : V → V} (hS : ∀ x, x ∈ S ↔ x ∈ S') (t : Permutation V × Permutation V) : Fac L S f t ↔ Fac L S' f t :=
  ⟨fun h => ⟨h.left.congr (fun _ => Iff.rfl) hS, h.right.congr (fun _ => Iff.rfl) hS, h.eq⟩,
   fun h => ⟨h.left.congr (fun _ => Iff.rfl) (fun x => (hS x).symm), h.right.congr (fun _ => Iff.rfl) (fun x => (hS x).symm), h.eq⟩⟩

theorem fac_list (L S : List V) (hn : (L ++ S).Nodup) (f : V → V) :
    ∃ F : List (Permutation V × Permutation V), F.Nodup ∧ ∀ t, t ∈ F ↔ Fac L S f t := by
  obtain ⟨X, hX⟩ := rooted_list L S hn
  refine finite_list (X.flatMap (fun a => X.map (fun b => (a, b)))) (fun t ht => ?_)
  exact List.mem_flatMap.mpr ⟨t.1, hX _ ht.left, List.mem_map.mpr ⟨t.2, hX _ ht.right, rfl⟩⟩

/-- Both permutations are changed by a transposition. -/
noncomputable def move (u p b : V) (t : Permutation V × Permutation V) : Permutation V × Permutation V :=
  ((swap u p).mul t.1, t.2.mul (swap u b))

theorem move_move (u p b : V) (t : Permutation V × Permutation V) : move u p b (move u p b t) = t := by
  refine Prod.ext (Permutation.ext fun x => ?_) (Permutation.ext fun x => ?_)
  · show sw u p (sw u p (t.1 x)) = t.1 x; rw [sw_sw]
  · show t.2 (sw u b (sw u b x)) = t.2 x; rw [sw_sw]

/-- The product after `u` is taken out. -/
noncomputable def cut (f : V → V) (u b x : V) : V := sw u (f b) (f (sw u b x))

/-- The factorizations of `f` in which the second permutation maps `b` to `u` correspond to the factorizations of `cut f u b`. -/
theorem fac_move {L S : List V} {f : V → V} {u b : V} (hn : (L ++ u :: S).Nodup) (hb : b ∈ S) (hp : f b ∈ S) (t : Permutation V × Permutation V) :
    (Fac L (u :: S) f t ∧ t.2 b = u) ↔ Fac L S (cut f u b) (move u (f b) b t) := by
  have hn' : (u :: (L ++ S)).Nodup := List.perm_middle.nodup_iff.mp hn
  obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn'
  have hu : u ∉ L := fun a => h1 (List.mem_append_left _ a)
  have hu' : u ∉ S := fun a => h1 (List.mem_append_right _ a)
  constructor
  · rintro ⟨h, e⟩
    have e1 : t.2.inv u = b := by rw [← e, t.2.inv_to]
    have e2 : t.1 u = f b := by rw [← h.eq, e]
    have a1 := ((h.right.congr (fun _ => Iff.rfl) (fun x => List.mem_cons)).delete (U := (· ∈ S)) hu hu').2
    have a2 := ((h.left.congr (fun _ => Iff.rfl) (fun x => List.mem_cons)).delete (U := (· ∈ S)) hu hu').1
    rw [e1] at a1
    rw [e2] at a2
    exact ⟨a2, a1, fun x => by show sw u (f b) (t.1 (t.2 (sw u b x))) = _; rw [h.eq]; rfl⟩
  · intro h
    obtain ⟨s, hs⟩ : ∃ s, s = move u (f b) b t := ⟨_, rfl⟩
    have ht : t = move u (f b) b s := by rw [hs, move_move]
    rw [← hs] at h
    subst ht
    have u1 : s.1 u = u := h.left.fix u hu hu'
    have u2 : s.2 u = u := h.right.fix u hu hu'
    have a1 := (h.right.insert hu hu' (.inr hb)).congr (M' := (· ∈ L)) (U' := (· ∈ u :: S)) (fun _ => Iff.rfl) (fun x => List.mem_cons.symm)
    have a2 := (h.left.insert hu hu' (h.left.act_inv (.inr hp))).congr (M' := (· ∈ L)) (U' := (· ∈ u :: S)) (fun _ => Iff.rfl)
      (fun x => List.mem_cons.symm)
    have e : s.1.mul (swap u (s.1.inv (f b))) = (swap u (f b)).mul s.1 := Permutation.ext fun x => by
      show s.1 (sw u (s.1.inv (f b)) x) = sw u (f b) (s.1 x)
      by_cases h3 : x = u
      · rw [h3, sw_left, u1, sw_left, s.1.to_inv]
      · by_cases h4 : x = s.1.inv (f b)
        · rw [h4, sw_right, s.1.to_inv, sw_right, u1]
        · rw [sw_other h3 h4, sw_other (fun a => h3 (s.1.inj (a.trans u1.symm))) (fun a => h4 (by rw [← a, s.1.inv_to]))]
    rw [e] at a2
    refine ⟨⟨a2, a1, fun x => ?_⟩, ?_⟩
    · show sw u (f b) (s.1 (s.2 (sw u b x))) = f x
      rw [h.eq]
      show sw u (f b) (sw u (f b) (f (sw u b (sw u b x)))) = f x
      rw [sw_sw, sw_sw]
    · show s.2 (sw u b b) = u
      rw [sw_right, u2]

/-- The number of these factorizations. -/
theorem count_move {L S : List V} {f : V → V} {u b : V} (hn : (L ++ u :: S).Nodup) (hb : b ∈ S) (hp : f b ∈ S)
    {F : List (Permutation V × Permutation V)} (hF : F.Nodup) (hF' : ∀ t, t ∈ F ↔ Fac L (u :: S) f t)
    {k : Nat} (hk : Card (Fac L S (cut f u b)) k) : total (fun t => ind (t.2 b = u)) F = k := by
  rw [total_filter]
  have : Card (Fac L S (cut f u b)) (F.filter (fun t => decide (t.2 b = u))).length := by
    refine ⟨(F.filter (fun t => decide (t.2 b = u))).map (move u (f b) b), ?_, fun s => ?_, List.length_map _⟩
    · refine List.Pairwise.map _ (fun s t h e => h ?_) (hF.filter _)
      rw [← move_move u (f b) b s, e, move_move]
    · constructor
      · intro h
        obtain ⟨t, h1, h2⟩ := List.mem_map.mp h
        obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
        rw [← h2]
        exact (fac_move hn hb hp t).mp ⟨(hF' t).mp h3, of_decide_eq_true h4⟩
      · intro h
        rw [← move_move u (f b) b s] at h
        obtain ⟨h1, h2⟩ := (fac_move hn hb hp _).mpr h
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨(hF' _).mpr h1, decide_eq_true h2⟩, move_move u (f b) b s⟩
  rw [this.unique hk]

/-! ### Roots are mapped to other elements -/

/-- A cycle with a fixed point has length one. -/
theorem cycle_fixed {f : V → V} {L : List V} (h : Cycle f L) (hn : L.Nodup) {r : V} (hr : r ∈ L) (hf : f r = r) : L = [r] := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hr
  have h' := cycle_rotate h
  have hn' : (r :: (B ++ A)).Nodup := (List.perm_middle.trans (List.perm_append_comm.cons r)).nodup_iff.mp hn
  cases hBA : B ++ A with
  | nil => obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hBA; rfl
  | cons c X =>
    rw [hBA] at h' hn'
    have : f r = c := h'.1
    exact absurd (by rw [← hf, this]; exact .head _) (List.nodup_cons.mp hn').1

theorem fixed_down {r : V} {t : Permutation V} (h : t r = r) {x : V} (d : Down (· ∈ [r]) t x) : x = r := by
  induction d with
  | mark a => exact List.mem_singleton.mp a
  | step _ ih => exact t.inj (ih.trans h.symm)

theorem Fac.out {L S : List V} {f : V → V} {t : Permutation V × Permutation V} (h : Fac L S f t) (hL : Cycle f L) (hn : (L ++ S).Nodup)
    (hne : ¬ (L.length = 1 ∧ S = [])) {r : V} (hr : r ∈ L) : t.2 r ∈ S := by
  apply byContradiction
  intro h'
  have h1 : t.2 r ∈ L := (h.right.act (.inl hr)).resolve_right h'
  obtain ⟨ρ, r1, r2⟩ := h.right.root
  have e1 : t.2 r = r := by rw [← r2 _ h1, r1, r2 _ hr]
  have e2 : t.1 r = f r := by have := h.eq r; rwa [e1] at this
  obtain ⟨ρ', r1', r2'⟩ := h.left.root
  have h2 : t.1 r ∈ L := by rw [e2]; exact cycle_mem hL hr
  have e3 : f r = r := by rw [← e2, ← r2' _ h2, r1', r2' _ hr]
  have hL' := cycle_fixed hL (List.nodup_append.mp hn).1 hr e3
  subst hL'
  refine hne ⟨rfl, ?_⟩
  cases S with
  | nil => rfl
  | cons s S =>
    have := fixed_down e1 (h.right.down s (.inr (.head _)))
    subst this
    exact absurd rfl ((List.nodup_append.mp hn).2.2 s (.head _) s (.head _))

/-- In every factorization there are `S.length - L.length` pairs of elements in `S` such that the second permutation maps the one to
the other. -/
theorem Fac.inner {L S : List V} {f : V → V} {t : Permutation V × Permutation V} (h : Fac L S f t) (hL : Cycle f L) (hn : (L ++ S).Nodup)
    (hne : ¬ (L.length = 1 ∧ S = [])) : total (fun u => total (fun b => ind (t.2 b = u)) S) S = S.length - L.length := by
  obtain ⟨nL, nS, _⟩ := List.nodup_append.mp hn
  have h1 : ∀ u ∈ S, total (fun b => ind (t.2 b = u)) S = -1 * total (fun b => ind (t.2 b = u)) L + 1 := by
    intro u hu
    have h2 : total (fun b => ind (t.2 b = u)) (L ++ S) = 1 := by
      rw [← total_one hn (List.mem_append.mpr (h.right.act_inv (.inr hu)))]
      refine total_congr (fun b _ => ?_)
      have : t.2 b = u ↔ t.2.inv u = b := ⟨fun e => by rw [← e, t.2.inv_to], fun e => by rw [← e, t.2.to_inv]⟩
      rw [propext this]
    rw [total_append] at h2; grind
  rw [total_congr h1, total_linear, total_const, total_comm]
  have h3 : total (fun b => total (fun u => ind (t.2 b = u)) S) L = L.length * 1 := by
    rw [← total_const]
    exact total_congr (fun b hb => total_one nS (h.out hL hn hne hb))
  rw [h3]; grind

/-- Counting all these pairs. -/
theorem count_inner {L S : List V} {f : V → V} (hL : Cycle f L) (hn : (L ++ S).Nodup) (hne : ¬ (L.length = 1 ∧ S = []))
    {F : List (Permutation V × Permutation V)} (hF : ∀ t ∈ F, Fac L S f t) :
    total (fun u => total (fun b => total (fun t => ind (t.2 b = u)) F) S) S = F.length * ((S.length : Rat) - L.length) := by
  rw [← total_const, ← total_congr (fun t ht => (hF t ht).inner hL hn hne),
    total_comm (fun (t : Permutation V × Permutation V) u => total (fun b => ind (t.2 b = u)) S) S F]
  exact total_congr (fun u _ => (total_comm (fun (t : Permutation V × Permutation V) b => ind (t.2 b = u)) S F).symm)

/-! ### The cycles after an element is taken out -/

theorem cut_spec {f : V → V} (hf : ∀ x y, f x = f y → x = y) {u b : V} (h : b ≠ u) (h' : f b ≠ u) : Cut f (cut f u b) u (f b) b where
  pu := h'
  qu := h
  im := rfl
  at_q e := by show sw u (f b) (f (sw u b b)) = f u; rw [sw_right, sw_other e (fun a => h (hf _ _ a).symm)]
  at_q' e := by show sw u (f b) (f (sw u b b)) = f b; rw [sw_right, e, sw_left]
  pre z h1 h2 e := by show sw u (f b) (f (sw u b z)) = f b; rw [sw_other h1 h2, e, sw_left]
  other z h1 h2 e := by show sw u (f b) (f (sw u b z)) = f z; rw [sw_other h1 h2, sw_other e (fun a => h2 (hf _ _ a))]

theorem cut_inj {f : V → V} (hf : ∀ x y, f x = f y → x = y) (u b : V) : ∀ x y, cut f u b x = cut f u b y → x = y := by
  have sw_inj : ∀ (a b x y : V), sw a b x = sw a b y → x = y := fun a b x y e => by rw [← sw_sw a b x, e, sw_sw]
  exact fun x y e => sw_inj _ _ _ _ (hf _ _ (sw_inj _ _ _ _ e))

/-- The data of a permutation `f` with the cycle `L` of roots and the other cycles `D`. -/
structure Data (L : List V) (D : List (List V)) (f : V → V) : Prop where
  nodup : (L ++ D.flatten).Nodup
  roots : Cycle f L
  cycles : ∀ l ∈ D, Cycle f l
  fix : ∀ x, x ∉ L → x ∉ D.flatten → f x = x
  inj : ∀ x y, f x = f y → x = y

theorem Data.perm {L : List V} {D D' : List (List V)} {f : V → V} (h : Data L D f) (hf : D'.flatten.Perm D.flatten) (hc : ∀ l ∈ D', Cycle f l) :
    Data L D' f where
  nodup := (List.Perm.append_left L hf).nodup_iff.mpr h.nodup
  roots := h.roots
  cycles := hc
  fix x h1 h2 := h.fix x h1 (fun a => h2 (hf.mem_iff.mpr a))
  inj := h.inj

/-- The result of taking out `u`, if the new cycles are known. -/
theorem Data.cut {L : List V} {D D' : List (List V)} {f : V → V} (h : Data L D f) {u b : V} (hu : u ∉ L) (hb : b ∈ D.flatten) (hbu : b ≠ u)
    (hp : f b ≠ u) (hf : D.flatten.Perm (u :: D'.flatten)) (hc : ∀ l ∈ D', Cycle (cut f u b) l) : Data L D' (Factor.cut f u b) := by
  have c := cut_spec h.inj hbu hp
  have n1 : (u :: (L ++ D'.flatten)).Nodup :=
    List.perm_middle.nodup_iff.mp ((List.Perm.append_left L hf).nodup_iff.mp h.nodup)
  have nd := List.nodup_append.mp h.nodup
  have hbL : b ∉ L := fun a => nd.2.2 b a b hb rfl
  refine ⟨(List.nodup_cons.mp n1).2, c.cycle h.roots hu hbL, hc, fun x h1 h2 => ?_, cut_inj h.inj u b⟩
  by_cases hx : x = u
  · show sw u (f b) (f (sw u b x)) = x
    rw [hx, sw_left, sw_right]
  · have h3 : x ∉ D.flatten := fun a => (List.mem_cons.mp (hf.mem_iff.mp a)).elim hx h2
    have h4 := h.fix x h1 h3
    rw [c.other x hx (fun e => h3 (e ▸ hb)) (by rw [h4]; exact hx), h4]

theorem Data.mem {L : List V} {D : List (List V)} {f : V → V} (h : Data L D f) {x : V} (hx : x ∈ D.flatten) : f x ∈ D.flatten := by
  obtain ⟨l, h1, h2⟩ := List.mem_flatten.mp hx
  exact List.mem_flatten.mpr ⟨l, h1, cycle_mem (h.cycles l h1) h2⟩

/-- The factorizations are counted correctly by `c` for all permutations with `m` elements that are not roots. The value `c μ` depends
on the lengths `μ` of the cycles. -/
def Known (L : List V) (c : List Nat → Rat) (m : Nat) : Prop := ∀ (D : List (List V)) (f : V → V), D.flatten.length = m → Data L D f →
  ∃ k, Card (Fac L D.flatten f) k ∧ (k : Rat) = c (D.map List.length)

/-- The number of factorizations in which `b` is mapped to `u`. -/
theorem count_cut {L : List V} {c : List Nat → Rat} {m : Nat} (hc : Known L c m) {D D' : List (List V)} {f : V → V} (h : Data L D f)
    (hm : D.flatten.length = m + 1) {F : List (Permutation V × Permutation V)} (hF : F.Nodup) (hF' : ∀ t, t ∈ F ↔ Fac L D.flatten f t)
    {u b : V} (hu : u ∈ D.flatten) (hb : b ∈ D.flatten) (hbu : b ≠ u) (hp : f b ≠ u) (hf : D.flatten.Perm (u :: D'.flatten))
    (hc' : ∀ l ∈ D', Cycle (cut f u b) l) : total (fun t => ind (t.2 b = u)) F = c (D'.map List.length) := by
  have nd := List.nodup_append.mp h.nodup
  have huL : u ∉ L := fun a => nd.2.2 u a u hu rfl
  have h' := h.cut huL hb hbu hp hf hc'
  have hm' : D'.flatten.length = m := by have := hf.length_eq; rw [hm, List.length_cons] at this; omega
  obtain ⟨k, h1, h2⟩ := hc D' _ hm' h'
  have n1 : (L ++ u :: D'.flatten).Nodup := (List.Perm.append_left L hf).nodup_iff.mp h.nodup
  have m1 : ∀ x, x ∈ D.flatten → x ≠ u → x ∈ D'.flatten := fun x a a' => (List.mem_cons.mp (hf.mem_iff.mp a)).resolve_left a'
  rw [← h2]
  exact count_move n1 (m1 b hb hbu) (m1 _ (h.mem hb) hp) hF (fun t => (hF' t).trans (Fac.congr (fun x => hf.mem_iff) t)) h1

theorem count_none {L S : List V} {f : V → V} (hn : (L ++ S).Nodup) {F : List (Permutation V × Permutation V)} (hF : ∀ t ∈ F, Fac L S f t)
    {u b : V} (hu : u ∈ S) (h : b = u ∨ f b = u) : total (fun t => ind (t.2 b = u)) F = 0 := by
  have huL : u ∉ L := fun a => (List.nodup_append.mp hn).2.2 u a u hu rfl
  refine total_zero (fun t ht => ind_false (fun e => ?_))
  have h1 := hF t ht
  rcases h with h | h
  · rw [h] at e; exact h1.right.move hu huL e
  · refine h1.left.move hu huL ?_
    have := h1.eq b; rw [e, h] at this; exact this

/-! ### The sum over all pairs -/

theorem total_splits (w : Nat → Nat → Rat) (h : V → Rat) {A : List V} (H : ∀ X b Y, A = X ++ b :: Y → h b = w (X.length + 1) Y.length) :
    ∀ (Q P : List V), A = P ++ Q → total h Q = splits w P.length Q.length
  | [], _, _ => rfl
  | b :: Q, P, e => by
    show h b + total h Q = w (P.length + 1) Q.length + splits w (P.length + 1) Q.length
    rw [H P b Q e, total_splits w h H Q (P ++ [b]) (by rw [e, List.append_assoc]; rfl), List.length_append]; rfl

theorem App_zero : ∀ (μ : List Nat) (p q : Nat), App μ (fun _ _ => 0) p q = 0
  | [], _, _ => rfl
  | k :: μ, p, q => by show App μ _ _ _ - App μ _ _ _ = 0; rw [App_zero μ, App_zero μ]; grind

theorem total_select (Q : Nat → Nat → Nat → Rat) (h : V → Rat) {D : List (List V)}
    (H : ∀ D₁ l D₂, D = D₁ ++ l :: D₂ → ∀ b ∈ l, h b = App ((D₁ ++ D₂).map List.length) (Q l.length) 0 0) :
    ∀ (T P : List (List V)), D = P ++ T → total h T.flatten = App (P.map List.length) (Sel Q (T.map List.length)) 0 0
  | [], P, _ => (App_zero (P.map List.length) 0 0).symm
  | l :: T, P, e => by
    have e2 : Sel Q ((l :: T).map List.length) = fun p q => (l.length : Rat) * App (T.map List.length) (Q l.length) p q +
        App [l.length] (Sel Q (T.map List.length)) p q := by
      funext p q
      show (l.length : Rat) * App (T.map List.length) (Q l.length) p q + Sel Q (T.map List.length) (p + l.length) q -
        Sel Q (T.map List.length) p (q + l.length) = l.length * App (T.map List.length) (Q l.length) p q +
          (Sel Q (T.map List.length) (p + l.length) q - Sel Q (T.map List.length) p (q + l.length))
      grind
    rw [List.flatten_cons, total_append, total_congr (H P l T e), total_const,
      total_select Q h H T (P ++ [l]) (by rw [e, List.append_assoc]; rfl), List.map_append, App_append, List.map_append, App_append, e2, App_linear]
    rfl

/-- The factorizations with `b` mapped to `u`, summed over all `b`. -/
theorem sum_fixed {L : List V} {G : Nat → Nat → Rat} (hs : Shift G) {m : Nat} (hK : Known L (fun μ => App μ G 0 0) m)
    {D₁ D₂ : List (List V)} {X Y : List V} {u : V} {f : V → V} (h : Data L (D₁ ++ (X ++ u :: Y) :: D₂) f)
    (hm : (D₁ ++ (X ++ u :: Y) :: D₂).flatten.length = m + 1) {F : List (Permutation V × Permutation V)} (hF : F.Nodup)
    (hF' : ∀ t, t ∈ F ↔ Fac L (D₁ ++ (X ++ u :: Y) :: D₂).flatten f t) :
    total (fun b => total (fun t => ind (t.2 b = u)) F) (D₁ ++ (X ++ u :: Y) :: D₂).flatten =
      m * App ((D₁ ++ (X ++ u :: Y) :: D₂).map List.length) G 0 0 -
        App ((D₁ ++ D₂).map List.length) (App [(X ++ u :: Y).length - 1] (Dual G)) 0 0 := by
  have p1 : ((u :: (Y ++ X)) :: (D₁ ++ D₂)).flatten.Perm (D₁ ++ (X ++ u :: Y) :: D₂).flatten := by
    refine List.Perm.trans ?_ (List.perm_middle.symm).flatten
    rw [List.flatten_cons, List.flatten_cons]
    exact List.Perm.append_right _ ((List.perm_append_comm.cons u).trans List.perm_middle.symm)
  have cy : ∀ l ∈ (u :: (Y ++ X)) :: (D₁ ++ D₂), Cycle f l := by
    intro l hl
    rcases List.mem_cons.mp hl with e | e
    · rw [e]; exact cycle_rotate (h.cycles _ (List.mem_append_right _ (.head _)))
    · rcases List.mem_append.mp e with e | e
      · exact h.cycles l (List.mem_append_left _ e)
      · exact h.cycles l (List.mem_append_right _ (.tail _ e))
  have hE := h.perm p1 cy
  have p2 : ((D₁ ++ (X ++ u :: Y) :: D₂).map List.length).Perm (((Y ++ X).length + 1) :: (D₁ ++ D₂).map List.length) := by
    have := (List.perm_middle (a := X ++ u :: Y) (l₁ := D₁) (l₂ := D₂)).map List.length
    rwa [List.map_cons, show (X ++ u :: Y).length = (Y ++ X).length + 1 by simp only [List.length_append, List.length_cons]; omega] at this
  have e3 : (X ++ u :: Y).length - 1 = (Y ++ X).length := by simp only [List.length_append, List.length_cons]; omega
  rw [← total_perm _ p1, App_perm G p2, e3]
  have hmE : ((u :: (Y ++ X)) :: (D₁ ++ D₂)).flatten.length = m + 1 := by rw [p1.length_eq, hm]
  have hFE : ∀ t, t ∈ F ↔ Fac L ((u :: (Y ++ X)) :: (D₁ ++ D₂)).flatten f t := fun t => (hF' t).trans (Fac.congr (fun x => p1.mem_iff.symm) t)
  clear hF' hm cy p2 e3 p1 h
  generalize Y ++ X = A at hE hmE hFE ⊢
  generalize D₁ ++ D₂ = R at hE hmE hFE ⊢
  have nE : (u :: (A ++ R.flatten)).Nodup := (List.nodup_append.mp hE.nodup).2.1
  have uE : u ∈ ((u :: A) :: R).flatten := .head _
  have uAR := (List.nodup_cons.mp nE).1
  have nAR := List.nodup_append.mp (List.nodup_cons.mp nE).2
  have sumR : (R.map List.length).sum + A.length = m := by
    have : A.length + (R.map List.length).sum = m := by
      rw [← List.length_flatten, ← List.length_append]
      exact Nat.succ.inj hmE
    omega
  have key := split_join hs A.length (R.map List.length) 0 0
  -- the element itself
  have h0 : total (fun t : Permutation V × Permutation V => ind (t.2 u = u)) F = 0 :=
    count_none hE.nodup (fun t ht => (hFE t).mp ht) uE (.inl rfl)
  -- the other elements of the same cycle
  have h1 : total (fun b => total (fun t => ind (t.2 b = u)) F) A = splits (fun i j => App (i :: j :: R.map List.length) G 0 0) 0 A.length := by
    refine total_splits (A := A) _ _ ?_ A [] rfl
    intro P b Q e
    have cA : Cycle f (u :: (P ++ b :: Q)) := e ▸ hE.cycles _ (.head _)
    have nA : (u :: (P ++ b :: Q)).Nodup := e ▸ (List.nodup_append.mp (show ((u :: A) ++ R.flatten).Nodup from nE)).1
    have bA : b ∈ A := by rw [e]; exact List.mem_append_right _ (.head _)
    have hbu : b ≠ u := fun a => uAR (List.mem_append_left _ (a ▸ bA))
    have pa := ((path_append b Q u P u).mp cA).2
    cases Q with
    | nil =>
      rw [count_none hE.nodup (fun t ht => (hFE t).mp ht) uE (.inr pa)]
      show 0 = App ((P.length + 1) :: 0 :: _) G 0 0
      rw [App_perm G (.swap 0 (P.length + 1) _)]
      show 0 = App _ G 0 0 - App _ G 0 0
      grind
    | cons y Q =>
      have hp : f b ≠ u := by
        rw [pa.1]; intro a
        exact uAR (List.mem_append_left _ (by rw [e, ← a]; exact List.mem_append_right _ (.tail _ (.head _))))
      obtain ⟨_, _, c1, c2⟩ := (cut_spec hE.inj hbu hp).split cA nA
      have pf : ((u :: A) :: R).flatten.Perm (u :: ((P ++ [b]) :: (y :: Q) :: R).flatten) := by
        rw [e]; simp only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]; exact .refl _
      have := count_cut hK hE hmE hF hFE uE (List.mem_append_left _ (.tail _ bA)) hbu hp pf (by
        intro l hl
        rcases List.mem_cons.mp hl with a | hl
        · rw [a]; exact c1
        · rcases List.mem_cons.mp hl with a | hl
          · rw [a]; exact c2
          · have a1 : u ∉ l := fun a => uAR (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl, a⟩))
            have a2 : b ∉ l := fun a => nAR.2.2 b bA b (List.mem_flatten.mpr ⟨l, hl, a⟩) rfl
            exact (cut_spec hE.inj hbu hp).cycle (hE.cycles l (.tail _ hl)) a1 a2)
      rw [this, List.map_cons, List.length_append]; rfl
  -- the elements of the other cycles
  have h2 : total (fun b => total (fun t => ind (t.2 b = u)) F) R.flatten = Sel (fun l => App [A.length + l] G) (R.map List.length) 0 0 := by
    refine total_select (D := R) _ _ ?_ R [] rfl
    intro R₁ l R₂ e b hb
    have hlR : l ∈ R := by rw [e]; exact List.mem_append_right _ (.head _)
    have bR : b ∈ R.flatten := List.mem_flatten.mpr ⟨l, hlR, hb⟩
    have hbu : b ≠ u := fun a => uAR (List.mem_append_right _ (a ▸ bR))
    have cl := hE.cycles l (.tail _ hlR)
    have ul : u ∉ l := fun a => uAR (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hlR, a⟩))
    have hp : f b ≠ u := fun a => ul (a ▸ cycle_mem cl hb)
    have c := cut_spec hE.inj hbu hp
    have nR := nAR.2.1
    rw [e, List.flatten_append, List.flatten_cons] at nR
    have nR' := List.nodup_append.mp nR
    have nR'' := List.nodup_append.mp nR'.2.1
    have old : ∀ l' ∈ R₁ ++ R₂, Cycle (cut f u b) l' := by
      intro l' hl'
      have a0 : l' ∈ R := by
        rw [e]; rcases List.mem_append.mp hl' with a | a
        · exact List.mem_append_left _ a
        · exact List.mem_append_right _ (.tail _ a)
      refine c.cycle (hE.cycles l' (.tail _ a0)) (fun a => uAR (List.mem_append_right _ (List.mem_flatten.mpr ⟨l', a0, a⟩))) (fun a => ?_)
      rcases List.mem_append.mp hl' with a' | a'
      · exact nR'.2.2 b (List.mem_flatten.mpr ⟨l', a', a⟩) b (List.mem_append_left _ hb) rfl
      · exact nR''.2.2 b hb b (List.mem_flatten.mpr ⟨l', a', a⟩) rfl
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem hb
    have goal : ∀ N : List V, N.length = A.length + (P ++ b :: Q).length → N.Perm (A ++ (P ++ b :: Q)) → Cycle (cut f u b) N →
        total (fun t => ind (t.2 b = u)) F = App ((R₁ ++ R₂).map List.length) (App [A.length + (P ++ b :: Q).length] G) 0 0 := by
      intro N hN pN cN
      have pf : ((u :: A) :: R).flatten.Perm (u :: (N :: (R₁ ++ R₂)).flatten) := by
        rw [e, List.flatten_cons, List.flatten_cons, List.cons_append]
        refine List.Perm.cons u (List.Perm.trans ?_ (List.Perm.append_right _ pN.symm))
        rw [List.append_assoc]
        exact List.Perm.append_left A (List.perm_middle (a := P ++ b :: Q) (l₁ := R₁) (l₂ := R₂)).flatten
      rw [count_cut hK hE hmE hF hFE uE (List.mem_append_right _ bR) hbu hp pf (by
        intro l' hl'
        rcases List.mem_cons.mp hl' with a | a
        · rw [a]; exact cN
        · exact old l' a), ← App_append, List.map_cons, hN]
      exact App_perm G (List.perm_append_comm (l₁ := [_])) 0 0
    have cr := cycle_rotate cl
    have nbQ : (b :: (Q ++ P)).Nodup := (List.perm_middle.trans (List.perm_append_comm.cons b)).nodup_iff.mp nR''.1
    cases A with
    | nil =>
      have fu : f u = u := hE.cycles _ (.head _)
      refine goal (P ++ b :: Q) (by simp) (.refl _) (cycle_congr cl (fun z hz => ?_))
      by_cases hz' : z = b
      · rw [hz', c.at_q' fu]
      · exact c.other z (fun a => ul (a ▸ hz)) hz' (fun a => ul (a ▸ cycle_mem cl hz))
    | cons a A =>
      have nA := (List.nodup_append.mp (show ((u :: a :: A) ++ R.flatten).Nodup from nE)).1
      have bA : b ∉ a :: A := fun a' => nAR.2.2 b a' b bR rfl
      have uQ : u ∉ Q ++ P := fun a' => ul (by
        rcases List.mem_append.mp a' with a' | a'
        · exact List.mem_append_right _ (.tail _ a')
        · exact List.mem_append_left _ a')
      refine goal (b :: (a :: A ++ (Q ++ P))) (by simp only [List.length_append, List.length_cons]; omega) ?_
        (c.join (by simp) (hE.cycles _ (.head _)) cr nA bA uQ nbQ).1
      exact List.perm_middle.symm.trans (List.Perm.append_left _ ((List.perm_append_comm.cons b).trans List.perm_middle.symm))
  show total _ ((u :: A) ++ R.flatten) = _
  rw [total_append]
  show total (fun t => ind (t.2 u = u)) F + total _ A + total _ R.flatten = _
  rw [h0, h1, h2, ← App_append, App_perm (Dual G) (List.perm_append_comm (l₁ := R.map List.length) (l₂ := [A.length]))]
  have sR : ((R.map List.length).sum : Rat) + A.length = m := by rw [← Rat.natCast_add, sumR]
  rw [sR] at key
  show _ = _ - App (A.length :: R.map List.length) (Dual G) 0 0
  grind

theorem App_smul (c : Rat) (g : Nat → Nat → Rat) (μ : List Nat) (p q : Nat) : App μ (fun p q => c * g p q) p q = c * App μ g p q := by
  have := App_linear c g (fun _ _ => 0) μ p q
  rw [App_zero] at this
  rw [show (fun p q => c * g p q) = fun p q => c * g p q + 0 from funext fun p => funext fun q => (Rat.add_zero _).symm, this]; grind

/-- The sum over all pairs of elements that are not roots. -/
theorem sum_all {L : List V} {G : Nat → Nat → Rat} {c : Rat} (hs : Shift G)
    (hd : ∀ q p : Nat, p * Dual G (p - 1) q + q * Dual G p (q - 1) = c * G p q) {m : Nat} (hK : Known L (fun μ => App μ G 0 0) m)
    {D : List (List V)} {f : V → V} (h : Data L D f) (hm : D.flatten.length = m + 1) {F : List (Permutation V × Permutation V)} (hF : F.Nodup)
    (hF' : ∀ t, t ∈ F ↔ Fac L D.flatten f t) :
    total (fun u => total (fun b => total (fun t => ind (t.2 b = u)) F) D.flatten) D.flatten =
      ((m + 1) * m - c) * App (D.map List.length) G 0 0 := by
  have h1 : total (fun u => -1 * total (fun b => total (fun t => ind (t.2 b = u)) F) D.flatten + m * App (D.map List.length) G 0 0) D.flatten =
      App (([] : List (List V)).map List.length) (Sel (fun l => App [l - 1] (Dual G)) (D.map List.length)) 0 0 := by
    refine total_select (D := D) _ _ ?_ D [] rfl
    intro D₁ l D₂ e u hu
    obtain ⟨X, Y, rfl⟩ := List.append_of_mem hu
    subst e
    rw [sum_fixed hs hK h hm hF hF']; grind
  have h2 := select_dual hd (D.map List.length) (cycle_pos h.cycles) 0 0
  rw [total_linear, total_const, hm] at h1
  have h3 : App (([] : List (List V)).map List.length) (Sel (fun l => App [l - 1] (Dual G)) (D.map List.length)) 0 0 =
    Sel (fun l => App [l - 1] (Dual G)) (D.map List.length) 0 0 := rfl
  rw [h3] at h1
  grind

/-- One element more. -/
theorem known_succ {L : List V} {k : Nat} (hL : L.length = k + 1) {G : Nat → Nat → Rat} (hs : Shift G)
    (hd : ∀ q p : Nat, p * Dual G (p - 1) q + q * Dual G p (q - 1) = k * (k + 1) * G p q) {m : Nat} (hK : Known L (fun μ => App μ G 0 0) m)
    (hne : m ≠ k) : Known L (fun μ => App μ (fun p q => (k + m + 1) * G p q) 0 0) (m + 1) := by
  intro D f hm h
  obtain ⟨F, hF, hF'⟩ := fac_list L D.flatten h.nodup f
  refine ⟨F.length, ⟨F, hF, hF', rfl⟩, ?_⟩
  have h1 := sum_all hs hd hK h hm hF hF'
  have h2 := count_inner h.roots h.nodup (by rintro ⟨_, e⟩; rw [e] at hm; cases hm) (fun t ht => (hF' t).mp ht)
  rw [h1, hm, hL] at h2
  show _ = App _ _ 0 0
  rw [App_smul]
  have h3 : (m : Rat) - k ≠ 0 := fun e => hne (Rat.natCast_inj.mp (by grind))
  generalize App (D.map List.length) G 0 0 = Φ at h2 ⊢
  have h4 : ((m : Rat) - k) * (F.length - (k + m + 1) * Φ) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h4 with a | a
  · exact absurd a h3
  · grind

/-! ### As many roots as other elements -/

/-- Corresponding elements of the two lists are exchanged. -/
noncomputable def pairing : List V → List V → Permutation V
  | r :: R, x :: X => (pairing R X).mul (swap r x)
  | _, _ => one

theorem pairing_spec : ∀ (R X : List V), R.length = X.length → (R ++ X).Nodup →
    RootedOn (· ∈ R) (· ∈ X) (pairing R X) ∧ ∀ p ∈ R.zip X, pairing R X p.1 = p.2 ∧ pairing R X p.2 = p.1
  | [], [], _, _ => ⟨⟨fun _ _ _ => rfl, ⟨id, fun _ => rfl, fun _ h => by cases h⟩, fun x h => by rcases h with h | h <;> cases h⟩,
      fun _ h => by cases h⟩
  | r :: R, x :: X, hl, hn => by
    have hn1 : (r :: x :: (R ++ X)).Nodup := ((List.perm_middle (a := x) (l₁ := R) (l₂ := X)).cons r).nodup_iff.mp hn
    obtain ⟨a1, hn2⟩ := List.nodup_cons.mp hn1
    obtain ⟨a2, hn3⟩ := List.nodup_cons.mp hn2
    have hu : r ∉ R := fun a => a1 (.tail _ (List.mem_append_left _ a))
    have hu' : r ∉ X := fun a => a1 (.tail _ (List.mem_append_right _ a))
    have hx : x ∉ R := fun a => a2 (List.mem_append_left _ a)
    have hx' : x ∉ X := fun a => a2 (List.mem_append_right _ a)
    have hux : r ≠ x := fun a => a1 (a ▸ .head _)
    obtain ⟨ih, ih'⟩ := pairing_spec R X (Nat.succ.inj hl) hn3
    refine ⟨(ih.pair hu hu' hx hx' hux).congr (fun _ => List.mem_cons.symm) (fun _ => List.mem_cons.symm), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with e | hp
    · subst e
      constructor
      · show pairing R X (sw r x r) = x; rw [sw_left, ih.fix x hx hx']
      · show pairing R X (sw r x x) = r; rw [sw_right, ih.fix r hu hu']
    · obtain ⟨p1, p2⟩ := p
      have hz := List.of_mem_zip hp
      show pairing R X (sw r x p1) = p2 ∧ pairing R X (sw r x p2) = p1
      rw [sw_other (fun a : p1 = r => hu (a ▸ hz.1)) (fun a : p1 = x => hx (a ▸ hz.1)),
        sw_other (fun a : p2 = r => hu' (a ▸ hz.2)) (fun a : p2 = x => hx' (a ▸ hz.2))]
      exact ih' _ hp
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h

theorem path_list {f : V → V} : ∀ {l : List V} {x y : V}, Path f x l y → (x :: l).map f = l ++ [y]
  | [], x, y, h => by show [f x] = [y]; rw [show f x = y from h]
  | z :: l, x, y, h => by show f x :: (z :: l).map f = z :: (l ++ [y]); rw [h.1, path_list h.2]

theorem path_all {f : V → V} {P : V → Prop} {y : V} : ∀ {l : List V} {x : V}, Path f x l y → (∀ z, z = x ∨ z ∈ l → P z → P (f z)) → P x →
    ∀ z, z = x ∨ z ∈ l → P z
  | [], x, _, _, h, z, hz => by
    rcases hz with rfl | hz
    · exact h
    · cases hz
  | a :: l, x, p, H, h, z, hz => by
    have ha : P a := by rw [← p.1]; exact H x (.inl rfl) h
    rcases hz with rfl | hz
    · exact h
    · exact path_all p.2 (fun w hw => H w (.inr (List.mem_cons.mpr hw))) ha z (List.mem_cons.mp hz)

/-- A cycle of `f` with as many elements as the cycle of roots gives a factorization, and the image of the first root can be chosen. -/
theorem exists_pairing {f : V → V} {r : V} {R : List V} (hL : Cycle f (r :: R)) {l : List V} (hl : Cycle f l) (hlen : (r :: R).length = l.length)
    (hn : (r :: R ++ l).Nodup) (hfix : ∀ x, x ∉ r :: R → x ∉ l → f x = x) {s : V} (hs : s ∈ l) : ∃ t, Fac (r :: R) l f t ∧ t.2 r = s := by
  obtain ⟨B, C, rfl⟩ := List.append_of_mem hs
  -- the cycle written with `s` at the end
  obtain ⟨z, A, e, hp⟩ : ∃ z A, C ++ B ++ [s] = z :: A ∧ (B ++ s :: C).Perm (z :: A) := by
    have h0 : (B ++ s :: C).Perm (C ++ B ++ [s]) :=
      List.perm_middle.trans ((List.perm_append_comm.cons s).trans (List.perm_append_comm (l₁ := [s])))
    cases h : C ++ B ++ [s] with
    | nil => simp at h
    | cons z A => exact ⟨z, A, rfl, h ▸ h0⟩
  have hc : Cycle f (z :: A) := by
    rw [← e]
    cases hCB : C ++ B with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hCB
      exact hl
    | cons c X =>
      have h1 : Cycle f (s :: (C ++ B)) := cycle_rotate hl
      rw [hCB] at h1
      exact (path_append s [] c X c).mpr ⟨h1.2, h1.1⟩
  have hX : ∃ X', A.reverse ++ [z] = s :: X' := by
    refine ⟨(C ++ B).reverse, ?_⟩
    rw [← List.reverse_cons, ← e, List.reverse_append]; rfl
  have hlX : (r :: R).length = (A.reverse ++ [z]).length := by
    rw [hlen, hp.length_eq]; simp
  have pX : (B ++ s :: C).Perm (A.reverse ++ [z]) := hp.trans (by rw [← List.reverse_cons]; exact (List.reverse_perm _).symm)
  have pR : (r :: R).Perm (R ++ [r]) := List.perm_append_comm (l₁ := [r])
  have mL : (r :: R).map f = R ++ [r] := path_list hL
  have mX : (A.reverse ++ [z]).map f = z :: A.reverse := by
    rw [← List.reverse_cons, List.map_reverse, path_list hc, List.reverse_append]; rfl
  have lA : R.length = A.reverse.length := by rw [List.length_append] at hlX; exact Nat.succ.inj hlX
  have n1 : (r :: R ++ (A.reverse ++ [z])).Nodup := (List.Perm.append_left _ pX).nodup_iff.mp hn
  have n2 : (R ++ [r] ++ (A.reverse ++ [z])).Nodup := (List.Perm.append_right _ pR).nodup_iff.mp n1
  obtain ⟨a1, a2⟩ := pairing_spec _ _ hlX n1
  obtain ⟨b1, b2⟩ := pairing_spec (R ++ [r]) (A.reverse ++ [z]) (by rw [← pR.length_eq, hlX]) n2
  have c1 := a1.congr (M' := (· ∈ r :: R)) (U' := (· ∈ B ++ s :: C)) (fun _ => Iff.rfl) (fun _ => pX.mem_iff.symm)
  have c2 := b1.congr (M' := (· ∈ r :: R)) (U' := (· ∈ B ++ s :: C)) (fun _ => pR.mem_iff.symm) (fun _ => pX.mem_iff.symm)
  refine ⟨(pairing (R ++ [r]) (A.reverse ++ [z]), pairing (r :: R) (A.reverse ++ [z])), ⟨c2, c1, fun x => ?_⟩, ?_⟩
  · show pairing (R ++ [r]) (A.reverse ++ [z]) (pairing (r :: R) (A.reverse ++ [z]) x) = f x
    by_cases hx : x ∈ r :: R
    · rw [← List.map_fst_zip (Nat.le_of_eq hlX)] at hx
      obtain ⟨⟨x, y⟩, h1, rfl⟩ := List.mem_map.mp hx
      rw [(a2 _ h1).1]
      have h2 : (f x, y) ∈ (R ++ [r]).zip (A.reverse ++ [z]) := by
        rw [← mL, List.zip_map_left]; exact List.mem_map.mpr ⟨_, h1, rfl⟩
      exact (b2 _ h2).2
    · by_cases hx' : x ∈ B ++ s :: C
      · have hx' := pX.mem_iff.mp hx'
        rw [← List.map_snd_zip (Nat.le_of_eq hlX.symm)] at hx'
        obtain ⟨⟨y, x⟩, h1, rfl⟩ := List.mem_map.mp hx'
        rw [(a2 _ h1).2]
        have h2 : (y, f x) ∈ (r :: R).zip (z :: A.reverse) := by
          rw [← mX, List.zip_map_right]; exact List.mem_map.mpr ⟨_, h1, rfl⟩
        have h3 : (y, f x) ∈ (R ++ [r]).zip (A.reverse ++ [z]) := by
          rw [List.zip_append lA]
          rcases List.mem_cons.mp h2 with a | a
          · exact List.mem_append_right _ (List.mem_singleton.mpr a)
          · exact List.mem_append_left _ a
        exact (b2 _ h3).1
      · rw [c1.fix x hx hx', c2.fix x hx hx', hfix x hx hx']
  · obtain ⟨X', e'⟩ := hX
    have : (r, s) ∈ (r :: R).zip (A.reverse ++ [z]) := by rw [e']; exact .head _
    exact (a2 _ this).1

theorem list_unique {x : V} {l l' : List V} : ∀ {D : List (List V)}, D.flatten.Nodup → l ∈ D → l' ∈ D → x ∈ l → x ∈ l' → l = l'
  | [], _, h, _, _, _ => by cases h
  | a :: D, hn, h, h', hx, hx' => by
    rw [List.flatten_cons] at hn
    obtain ⟨_, h2, h3⟩ := List.nodup_append.mp hn
    rcases List.mem_cons.mp h with e | e
    · rcases List.mem_cons.mp h' with e' | e'
      · rw [e, e']
      · exact absurd rfl (h3 x (e ▸ hx) x (List.mem_flatten.mpr ⟨l', e', hx'⟩))
    · rcases List.mem_cons.mp h' with e' | e'
      · exact absurd rfl (h3 x (e' ▸ hx') x (List.mem_flatten.mpr ⟨l, e, hx⟩))
      · exact list_unique h2 e e' hx hx'

/-- The structure of a factorization if there are as many roots as other elements. -/
theorem Fac.equal {L : List V} {D : List (List V)} {f : V → V} (h : Data L D f) (hm : D.flatten.length = L.length)
    {t : Permutation V × Permutation V} (ht : Fac L D.flatten f t) :
    (∀ r ∈ L, t.2 r ∈ D.flatten) ∧ (∀ s ∈ D.flatten, t.2 s ∈ L) ∧ (∀ r ∈ L, t.2 (t.2 r) = r) ∧ (∀ r ∈ L, f (t.2 (f r)) = t.2 r) := by
  have hne : ¬ (L.length = 1 ∧ D.flatten = []) := by rintro ⟨h1, h2⟩; rw [h2, h1] at hm; cases hm
  have a2 : ∀ r ∈ L, t.2 r ∈ D.flatten := fun r hr => ht.out h.roots h.nodup hne hr
  have a1 : ∀ s ∈ D.flatten, t.2 s ∈ L := by
    intro s hs
    refine (ht.right.act (.inr hs)).resolve_right (fun a => ?_)
    have h1 := ht.inner h.roots h.nodup hne
    rw [hm, Rat.sub_self] at h1
    have h2 := total_eq_zero (fun u _ => total_nonneg (fun b _ => ind_nonneg _)) h1 _ a
    have h3 := total_eq_zero (fun b _ => ind_nonneg _) h2 _ hs
    rw [ind_true rfl] at h3
    exact absurd h3 (by grind)
  obtain ⟨ρ, r1, r2⟩ := ht.right.root
  obtain ⟨ρ', r1', r2'⟩ := ht.left.root
  have a3 : ∀ r ∈ L, t.2 (t.2 r) = r := fun r hr => by rw [← r2 _ (a1 _ (a2 r hr)), r1, r1, r2 r hr]
  have a4 : ∀ s ∈ D.flatten, t.2 (t.2 s) = s := fun s hs => t.2.inj (a3 _ (a1 s hs))
  have b1 : ∀ r ∈ L, t.1 r = f (t.2 r) := fun r hr => by rw [← ht.eq, a3 r hr]
  have b2 : ∀ r ∈ L, t.1 r ∈ D.flatten := fun r hr => by rw [b1 r hr]; exact h.mem (a2 r hr)
  have b3 : ∀ s ∈ D.flatten, t.1 s ∈ L := fun s hs => by
    have := ht.eq (t.2 s); rw [a4 s hs] at this; rw [this]; exact cycle_mem h.roots (a1 s hs)
  have b4 : ∀ r ∈ L, t.1 (t.1 r) = r := fun r hr => by rw [← r2' _ (b3 _ (b2 r hr)), r1', r1', r2' r hr]
  refine ⟨a2, a1, a3, fun r hr => ?_⟩
  have hf := cycle_mem h.roots hr
  rw [← b1 _ hf]
  exact t.1.inj ((b4 _ hf).trans (ht.eq r).symm)

theorem Fac.equal_unique {r : V} {R : List V} {D : List (List V)} {f : V → V} (h : Data (r :: R) D f) (hm : D.flatten.length = (r :: R).length)
    {t t' : Permutation V × Permutation V} (ht : Fac (r :: R) D.flatten f t) (ht' : Fac (r :: R) D.flatten f t') (e : t.2 r = t'.2 r) : t = t' := by
  obtain ⟨_, a1, a3, a4⟩ := ht.equal h hm
  obtain ⟨_, b1, b3, b4⟩ := ht'.equal h hm
  have h1 : ∀ x ∈ r :: R, t.2 x = t'.2 x := fun x hx => by
    refine path_all (P := fun x => t.2 x = t'.2 x) h.roots (fun z hz hz' => ?_) e x (List.mem_cons.mp hx)
    have hz := List.mem_cons.mpr hz
    exact h.inj _ _ (by rw [a4 z hz, b4 z hz, hz'])
  have h2 : t.2 = t'.2 := Permutation.ext fun x => by
    by_cases hx : x ∈ r :: R
    · exact h1 x hx
    · by_cases hx' : x ∈ D.flatten
      · have c1 := a1 x hx'
        have c2 : t.2 (t.2 x) = x := t.2.inj (a3 _ c1)
        have c3 : t'.2 (t'.2 x) = x := t'.2.inj (b3 _ (b1 x hx'))
        exact t'.2.inj (by rw [← h1 _ c1, c2, c3])
      · rw [ht.right.fix x hx hx', ht'.right.fix x hx hx']
  have h3 : t.1 = t'.1 := Permutation.ext fun x => by
    rw [← t.2.to_inv x, ht.eq, h2, ht'.eq]
  exact Prod.ext h3 h2

/-- The other elements form one cycle. -/
theorem Fac.equal_cycle {r : V} {R : List V} {D : List (List V)} {f : V → V} (h : Data (r :: R) D f) (hm : D.flatten.length = (r :: R).length)
    {t : Permutation V × Permutation V} (ht : Fac (r :: R) D.flatten f t) : ∃ l, D = [l] := by
  obtain ⟨a2, a1, a3, a4⟩ := ht.equal h hm
  have nD := (List.nodup_append.mp h.nodup).2.1
  obtain ⟨l, hl, hr⟩ := List.mem_flatten.mp (a2 r (.head _))
  have h1 : ∀ x ∈ r :: R, t.2 x ∈ l := fun x hx => by
    refine path_all (P := fun x => t.2 x ∈ l) h.roots (fun z hz hz' => ?_) hr x (List.mem_cons.mp hx)
    have hz := List.mem_cons.mpr hz
    obtain ⟨l', hl', h2⟩ := List.mem_flatten.mp (a2 _ (cycle_mem h.roots hz))
    have h3 := cycle_mem (h.cycles l' hl') h2
    rw [a4 z hz] at h3
    rw [list_unique nD hl hl' hz' h3]; exact h2
  have h2 : ∀ x ∈ D.flatten, x ∈ l := fun x hx => by
    have := h1 _ (a1 x hx)
    rwa [t.2.inj (a3 _ (a1 x hx))] at this
  obtain ⟨D₁, D₂, rfl⟩ := List.append_of_mem hl
  rw [List.flatten_append, List.flatten_cons] at nD h2
  obtain ⟨_, n1, n2⟩ := List.nodup_append.mp nD
  obtain ⟨_, _, n3⟩ := List.nodup_append.mp n1
  have e1 : D₁ = [] := by
    cases D₁ with
    | nil => rfl
    | cons l' D₁ =>
      cases l' with
      | nil => exact (h.cycles [] (.head _)).elim
      | cons x l' =>
        have hx : x ∈ ((x :: l') :: D₁).flatten := .head _
        exact absurd rfl (n2 x hx x (List.mem_append_left _ (h2 x (List.mem_append_left _ hx))))
  have e2 : D₂ = [] := by
    cases D₂ with
    | nil => rfl
    | cons l' D₂ =>
      cases l' with
      | nil => exact (h.cycles [] (List.mem_append_right _ (.tail _ (.head _)))).elim
      | cons x l' =>
        have hx : x ∈ ((x :: l') :: D₂).flatten := .head _
        exact absurd rfl (n3 x (h2 x (List.mem_append_right _ (List.mem_append_right _ hx))) x hx)
  exact ⟨l, by rw [e1, e2]; rfl⟩

/-- The number in this case. -/
theorem known_equal {L : List V} {k : Nat} (hL : L.length = k + 1) {G : Nat → Nat → Rat} (hs : Shift G) (h0 : ∀ p q, p + q < k → G p q = 0)
    (h1 : ∀ p q, p + q = k → G p q = 1) : Known L (fun μ => App μ G 0 0) (k + 1) := by
  intro D f hm h
  have hD := down_eq (cycle_pos h.cycles)
  rw [← List.length_flatten, hm, List.length_map] at hD
  cases L with
  | nil => cases hL
  | cons r R =>
    by_cases hc : ∃ l, D = [l]
    · obtain ⟨l, rfl⟩ := hc
      have e : [l].flatten = l := by simp
      rw [e] at hm ⊢
      have hd : down ([l].map List.length) = k := Nat.succ.inj hD
      have hn := h.nodup
      rw [e] at hn
      refine ⟨k + 1, ?_, ?_⟩
      · obtain ⟨F, hF, hF'⟩ := fac_list (r :: R) l hn f
        refine ⟨F, hF, hF', ?_⟩
        have hF1 : ∀ t ∈ F, Fac (r :: R) [l].flatten f t := fun t ht => by rw [e]; exact (hF' t).mp ht
        have n1 : (F.map (fun t => t.2 r)).Nodup := by
          refine List.pairwise_map.mpr (hF.imp_of_mem (fun {t t'} ht ht' hne e' => hne ?_))
          exact (hF1 t ht).equal_unique h (by rw [e, hm, hL]) (hF1 t' ht') e'
        have n2 := (List.nodup_append.mp hn).2.1
        have p : (F.map (fun t => t.2 r)).Perm l := (List.perm_ext_iff_of_nodup n1 n2).mpr (fun s => by
          constructor
          · intro hs
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
            have := ((hF1 t ht).equal h (by rw [e, hm, hL])).1 r (.head _)
            rwa [e] at this
          · intro hs
            obtain ⟨t, t1, t2⟩ := exists_pairing h.roots (h.cycles l (.head _)) (by rw [hm, hL]) hn (fun x a a' => h.fix x a (by rw [e]; exact a')) hs
            exact List.mem_map.mpr ⟨t, (hF' t).mpr t1, t2⟩)
        rw [← hm, ← p.length_eq, List.length_map]
      · show _ = App _ G 0 0
        rw [App_degree hs _ (cycle_pos h.cycles) 0 0 (c := 1) (fun p q hpq => h1 p q (by omega))]
        show ((k + 1 : Nat) : Rat) = 1 * (([l.length].prod : Nat) : Rat)
        rw [List.prod_singleton, hm, Rat.one_mul]
    · refine ⟨0, ⟨[], List.nodup_nil, fun t => ⟨fun a => (by cases a), fun ht => ?_⟩, rfl⟩, ?_⟩
      · exact absurd (ht.equal_cycle h (by rw [hm, hL])) hc
      · have hd : down (D.map List.length) < k := by
          match D, hc, hD, hm with
          | [], _, _, hm => cases hm
          | [l], hc, _, _ => exact absurd ⟨l, rfl⟩ hc
          | _ :: _ :: D, _, hD, _ => simp only [List.length_cons] at hD; omega
        show _ = App _ G 0 0
        rw [App_degree hs _ (cycle_pos h.cycles) 0 0 (c := 0) (fun p q hpq => h0 p q (by omega))]
        grind

/-- The case that all elements are roots. -/
theorem known_zero {L : List V} {k : Nat} (hL : L.length = k + 1) {G : Nat → Nat → Rat} (h0 : k ≠ 0 → G 0 0 = 0) (h1 : k = 0 → G 0 0 = 1) :
    Known L (fun μ => App μ G 0 0) 0 := by
  intro D f hm h
  have hS := List.length_eq_zero_iff.mp hm
  have hD : D = [] := by
    cases D with
    | nil => rfl
    | cons l D => cases l with
      | nil => exact (h.cycles _ (.head _)).elim
      | cons x l => cases hm
  subst hD
  by_cases hk : k = 0
  · refine ⟨1, ⟨[(one, one)], by simp, fun t => ?_, rfl⟩, ?_⟩
    · constructor
      · intro ht
        rw [List.mem_singleton.mp ht]
        have h2 : ∀ x ∈ L, ∀ y ∈ L, x = y := by
          intro x hx y hy
          match L, hL with
          | [a], _ => rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
          | _ :: _ :: _, hL => simp only [List.length_cons] at hL; omega
        have o : RootedOn (· ∈ L) (· ∈ ([] : List V)) (one : Permutation V) :=
          ⟨fun _ _ _ => rfl, ⟨id, fun _ => rfl, fun _ _ => rfl⟩, fun x hx => .mark (hx.resolve_right (fun a => by cases a))⟩
        refine ⟨o, o, fun x => ?_⟩
        show x = f x
        by_cases hx : x ∈ L
        · exact h2 x hx _ (cycle_mem h.roots hx)
        · exact (h.fix x hx (fun a => by cases a)).symm
      · intro ht
        have e1 : t.1 = one := Permutation.ext (fun x => rooted_none ht.left x)
        have e2 : t.2 = one := Permutation.ext (fun x => rooted_none ht.right x)
        exact List.mem_singleton.mpr (Prod.ext e1 e2)
    · show _ = G 0 0; rw [h1 hk]; rfl
  · refine ⟨0, ⟨[], List.nodup_nil, fun t => ⟨fun a => (by cases a), fun ht => ?_⟩, rfl⟩, ?_⟩
    · exfalso
      match L, hL with
      | r :: R, hL =>
        have h2 : f r = r := by rw [← ht.eq, rooted_none ht.right, rooted_none ht.left]
        have h3 := cycle_fixed h.roots (List.nodup_append.mp h.nodup).1 (.head _) h2
        rw [h3] at hL
        simp only [List.length_cons, List.length_nil] at hL; omega
    · show _ = G 0 0; rw [h0 hk]; rfl

/-- The number of factorizations in general. -/
theorem known_all {L : List V} {k : Nat} (hL : L.length = k + 1) : ∀ m : Nat,
    Known L (fun μ => App μ (fun p q => fact (k + m) / (fact k * fact k) * power (moment k) p q) 0 0) m := by
  have hk : (fact k : Rat) ≠ 0 := fun e => by
    have := fact_pos k
    have := Rat.natCast_inj.mp (show ((fact k : Nat) : Rat) = ((0 : Nat) : Rat) from e)
    omega
  have hsm : ∀ c : Rat, Shift (fun p q => c * power (moment k) p q) := fun c p q => by
    show c * _ = c * _ + c * _; rw [power_shift]; grind
  intro m
  induction m with
  | zero =>
    refine known_zero hL (fun h => ?_) (fun h => ?_)
    · show _ * power (moment k) 0 0 = 0
      rw [show power (moment k) 0 0 = moment k 0 from rfl, moment_low k 0 (by omega)]; grind
    · subst h
      show (fact (0 + 0) : Rat) / (fact 0 * fact 0) * (1 / (((0 : Nat) : Rat) + 1)) = 1
      show ((1 : Nat) : Rat) / (((1 : Nat) : Rat) * ((1 : Nat) : Rat)) * (1 / (((0 : Nat) : Rat) + 1)) = 1
      grind
  | succ m ih =>
    by_cases hm : m = k
    · subst hm
      have hp := power_const (u := moment m) (c := moment m m) (k := m) (fun j hj => moment_low m j hj) rfl
      refine known_equal hL (hsm _) (fun p q h => ?_) (fun p q h => ?_)
      · show _ * power (moment m) p q = 0
        rw [(hp q p).1 h]; grind
      · show _ * power (moment m) p q = 1
        rw [(hp q p).2 h, show m + (m + 1) = 2 * m + 1 by omega]
        have := moment_first m
        grind
    · have hd : ∀ q p : Nat, p * Dual (fun p q => fact (k + m) / (fact k * fact k) * power (moment k) p q) (p - 1) q +
          q * Dual (fun p q => fact (k + m) / (fact k * fact k) * power (moment k) p q) p (q - 1) =
          k * (k + 1) * (fact (k + m) / (fact k * fact k) * power (moment k) p q) := by
        intro q p
        have := power_dual k q p
        simp only [Dual] at this ⊢
        grind
      have := known_succ hL (hsm _) hd ih hm
      have e : (fun μ => App μ (fun p q => ((k : Rat) + m + 1) * (fact (k + m) / (fact k * fact k) * power (moment k) p q)) 0 0) =
          fun μ => App μ (fun p q => fact (k + (m + 1)) / (fact k * fact k) * power (moment k) p q) 0 0 := by
        funext μ
        refine congrArg (fun g => App μ g 0 0) (funext fun p => funext fun q => ?_)
        have : (fact (k + (m + 1)) : Rat) = ((k : Rat) + m + 1) * fact (k + m) := by
          show (((k + m + 1) * fact (k + m) : Nat) : Rat) = _
          rw [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_add]; rfl
        rw [this]; grind
      rw [← e]; exact this

theorem iter_const {t g : V → V} (hg : ∀ x, g (t x) = g x) : ∀ k x, g (iter t k x) = g x
  | 0, _ => rfl
  | k + 1, x => by show g (iter t k (t x)) = g x; rw [iter_const hg k, hg]

theorem iter_of_down {M : V → Prop} {t : V → V} {x : V} (h : Down M t x) : ∃ k, M (iter t k x) := by
  induction h with
  | mark h => exact ⟨0, h⟩
  | step _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, hk⟩

/-- If all elements are in use, `RootedOn` is the same as `Rooted`. -/
theorem rootedOn_iff {M U : V → Prop} (hV : ∀ x, M x ∨ U x) (t : Permutation V) : RootedOn M U t ↔ Rooted M t := by
  refine ⟨fun h x => ?_, fun h => Rooted.on h hV⟩
  obtain ⟨ρ, r1, r2⟩ := h.root
  obtain ⟨k, hk⟩ := iter_of_down (h.down x (hV x))
  refine ⟨iter t k x, ⟨hk, k, rfl⟩, ?_⟩
  rintro m' ⟨h1, k', rfl⟩
  rw [← r2 _ h1, ← r2 _ hk, iter_const r1, iter_const r1]

theorem cycle_perm {f : V → V} {l : List V} (h : Cycle f l) : (l.map f).Perm l := by
  cases l with
  | nil => exact h.elim
  | cons x l => rw [path_list h]; exact List.perm_append_comm

theorem cycles_perm {f : V → V} : ∀ {D : List (List V)}, (∀ l ∈ D, Cycle f l) → (D.flatten.map f).Perm D.flatten
  | [], _ => .refl _
  | l :: D, h => by
    rw [List.flatten_cons, List.map_append]
    exact (cycle_perm (h l (.head _))).append (cycles_perm (fun l' hl' => h l' (.tail _ hl')))

/-- The value of the integral in the case that the degree is as small as possible. -/
theorem number_low {k : Nat} {μ : List Nat} (hμ : ∀ x ∈ μ, 0 < x) (h : down μ = k) :
    (fact (2 * k + 1) : Rat) * App μ (power (moment k)) 0 0 = fact k * fact k * μ.prod := by
  have hp := power_const (u := moment k) (c := moment k k) (k := k) (fun j hj => moment_low k j hj) rfl
  rw [App_degree (power_shift _) μ hμ 0 0 (c := moment k k) (fun p q hpq => (hp q p).2 (by omega))]
  have := moment_first k
  grind

/-- **The number of rooted factorizations if the roots form one cycle.**

The elements of `V` are the roots, which form the cycle `L` of `π`, and the elements of the other cycles, which are the lists in `D`.
There are exactly `N` pairs of permutations `t` such that the product of `t.1` and `t.2` is `π` and each cycle of `t.1` and each cycle
of `t.2` contains exactly one root. If `n` is the number of roots and `m` the number of other elements, `N` is
`(n + m - 1)! / (n - 1)! ^ 2` times the integral over `[0, 1]` of the polynomial with the coefficients `c`. Its value at `x` is the
`n - 1`-th Legendre polynomial at `2 * x - 1` times the product of all `x ^ k - (x - 1) ^ k`, where `k` runs over the lengths of the
cycles in `D`. The number `N` is positive if and only if the sum `d` of all `k - 1` is at least `n - 1` and `n + d` is odd. If `d` is
equal to `n - 1`, then `N` is `(n + m - 1)! / (2 * n - 1)!` times the product of all `k`. -/
theorem number (π : V → V) (L : List V) (D : List (List V)) (hn : (L ++ D.flatten).Nodup) (hV : ∀ x, x ∈ L ∨ x ∈ D.flatten)
    (hL : Cycle π L) (hD : ∀ l ∈ D, Cycle π l) :
    ∃ (N : Nat) (c : List Rat),
      Card (fun t : Permutation V × Permutation V => (∀ x, t.1 (t.2 x) = π x) ∧ Rooted (· ∈ L) t.1 ∧ Rooted (· ∈ L) t.2) N ∧
      (∀ x, eval c x = legendre (L.length - 1) (2 * x - 1) * (D.map (fun l => x ^ l.length - (x - 1) ^ l.length)).prod) ∧
      (N : Rat) = fact (L.length + D.flatten.length - 1) / (fact (L.length - 1) * fact (L.length - 1)) * integral c ∧
      (0 < N ↔ L.length ≤ down (D.map List.length) + 1 ∧ (L.length + down (D.map List.length)) % 2 = 1) ∧
      (L.length = down (D.map List.length) + 1 →
        N * fact (2 * L.length - 1) = fact (L.length + D.flatten.length - 1) * (D.map List.length).prod) := by
  have hinj : ∀ x y, π x = π y → x = y := by
    have p : ((L ++ D.flatten).map π).Perm (L ++ D.flatten) := by
      rw [List.map_append]; exact (cycle_perm hL).append (cycles_perm hD)
    exact fun x y e => map_inj (p.nodup_iff.mpr hn) x (List.mem_append.mpr (hV x)) y (List.mem_append.mpr (hV y)) e
  have h : Data L D π := ⟨hn, hL, hD, fun x h1 h2 => ((hV x).elim h1 h2).elim, hinj⟩
  obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := by
    cases L with
    | nil => exact hL.elim
    | cons r R => exact ⟨R.length, rfl⟩
  obtain ⟨N, h1, h2⟩ := known_all hk _ D π rfl h
  have hf : (fact k : Rat) ≠ 0 := fun e => by
    have := fact_pos k
    have := Rat.natCast_inj.mp (show ((fact k : Nat) : Rat) = ((0 : Nat) : Rat) from e)
    omega
  have h2 : (N : Rat) = fact (k + D.flatten.length) / (fact k * fact k) * App (D.map List.length) (power (moment k)) 0 0 := by
    rw [h2]; exact App_smul _ _ _ 0 0
  have h1' : Card (fun t : Permutation V × Permutation V => (∀ x, t.1 (t.2 x) = π x) ∧ Rooted (· ∈ L) t.1 ∧ Rooted (· ∈ L) t.2) N := by
    obtain ⟨X, a1, a2, a3⟩ := h1
    refine ⟨X, a1, fun t => (a2 t).trans ⟨fun a => ⟨a.eq, (rootedOn_iff hV _).mp a.left, (rootedOn_iff hV _).mp a.right⟩,
      fun a => ⟨(rootedOn_iff hV _).mpr a.2.1, (rootedOn_iff hV _).mpr a.2.2, a.1⟩⟩, a3⟩
  refine ⟨N, factors (D.map List.length) (legendreList k), h1', fun x => ?_, ?_, ?_, fun hd => ?_⟩
  · rw [eval_factors, eval_legendreList, List.map_map, Rat.mul_comm, hk]; rfl
  · rw [integral_factors, h2, hk, Nat.add_sub_cancel, show k + 1 + D.flatten.length - 1 = k + D.flatten.length by omega]
  · have e := factorization_iff π [L] D (by simpa using hn) (fun x => by simpa using hV x) (fun l hl => by rw [List.mem_singleton.mp hl]; exact hL) hD
    rw [show [L].flatten = L by simp, show [L].map List.length = [L.length] from rfl, fits_one] at e
    rw [← e]
    obtain ⟨X, a1, a2, a3⟩ := h1'
    constructor
    · intro hN
      cases X with
      | nil => rw [← a3] at hN; exact absurd hN (Nat.lt_irrefl 0)
      | cons t X => exact ⟨t.1, t.2, (a2 t).mp (.head _)⟩
    · rintro ⟨t₁, t₂, ht⟩
      rw [← a3]
      exact List.length_pos_of_mem ((a2 (t₁, t₂)).mpr ht)
  · have hd' : down (D.map List.length) = k := by omega
    have h3 := number_low (cycle_pos hD) hd'
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_mul, Rat.natCast_mul, h2, hk, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show k + 1 + D.flatten.length - 1 = k + D.flatten.length by omega]
    grind

/-- The integral does not depend on the choice of the coefficients. -/
theorem integral_unique {c d : List Rat} (h : ∀ x, eval c x = eval d x) : integral c = integral d := app_unique h _

end Factor

#print axioms Factor.number
#print axioms Factor.integral_unique
