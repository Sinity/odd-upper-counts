# Lean 4 proof: Parity of descent set statistics (Theorem 1.1)

Complete, unconditional Lean 4.37.1 proof of Theorem 1.1 (`t:half`) of `descent-parity.tex` (Stanley, MathOverflow 419698).

- **Statement:** `DescentParity.HalfWith`, `DescentParity.HalfLimit` in `DescentParity/Statement.lean` (Mathlib definitions only).
- **Main theorems:** `DescentParity.half`, `DescentParity.half_explicit` ($c = 2^{-85}$), `DescentParity.half_limit` in `DescentParity/Main.lean`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, no `native_decide`).
- **Build:** `lake exe cache get && lake build`.
- **Verification scope:** Built from source by the author AI session; statements compared against `descent-parity.tex` by an independent AI session. No human mathematical review.
