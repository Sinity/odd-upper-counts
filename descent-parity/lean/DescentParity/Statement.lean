import Mathlib

/-! # Statement

Everything the final theorems mention is defined here from Mathlib only.
Compare descent-parity.tex, Section 1.1 and Theorem 1.1 (label t:half). -/

namespace DescentParity

/-- The descent set {i : 1 ≤ i ≤ n−1, σ(i) > σ(i+1)}. Positions in `Fin n` start at zero,
so `a` and `b` are the places i and i+1 of the paper. -/
def descentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun i => ∃ a b : Fin n, a.val + 1 = i ∧ b.val = i ∧ σ b < σ a

/-- β_n(S), the number of permutations of n with descent set S. -/
def beta (n : ℕ) (S : Finset ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => descentSet σ = S).card

/-- f(n), the number of sets S ⊆ {1, …, n−1} for which β_n(S) is odd. -/
def f (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).powerset.filter fun S => Odd (beta n S)).card

/-- The number k of ones in the binary expansion of n. -/
def ones (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- The inequality of Theorem 1.1 with the constant c, for all n with k ≥ 4 ones. -/
def HalfWith (c : ℝ) : Prop :=
  ∀ n k : ℕ, ones n = k → 4 ≤ k →
    |(f n : ℝ) / 2 ^ (n - 2) - 1| ≤ (2 : ℝ) ^ (-c * √((k.choose (k / 2) : ℝ) / (k : ℝ) ^ 3))

/-- The second sentence of Theorem 1.1: f(n)/2^(n−1) → 1/2 as k → ∞, uniformly in n. -/
def HalfLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ ones n → |(f n : ℝ) / 2 ^ (n - 1) - 1 / 2| < ε

/-! Proved in `Main.lean`:

    theorem half : ∃ c : ℝ, 0 < c ∧ HalfWith c
    theorem half_explicit : HalfWith (1 / 2 ^ 85)
    theorem half_limit : HalfLimit -/

end DescentParity
