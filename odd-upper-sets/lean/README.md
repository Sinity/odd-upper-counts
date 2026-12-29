# Odd subsets of powers of a poset, in Lean

Lean proofs of Theorem 1.1 (`t:main`) and Theorem 1.3 (`t:exact`) of *Counting subsets with odd
upper counts*, `odd-upper-sets/odd-upper-sets.tex`, commit
`4e40e7b138bc74b6ca31793527e8c3cef60fcf08` of Sinity/odd-upper-counts, for posets and in the matrix
form of the paragraph "Matrices" in Section 1. No hypotheses beyond those of the paper.

- Statements: [`OddPowers/Statement.lean`](OddPowers/Statement.lean), one page.
- Proofs: `OddPowers.main`, `OddPowers.exact`, `OddPowers.main_matrix`, `OddPowers.exact_matrix`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`, printed by `OddPowers/Audit.lean`.

```sh
lake exe cache get
lake build
```

Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

## Files and the paper

| file | paper |
|---|---|
| `Cube.lean` | copy of the public `Solution.lean`, same commit: inequality (threshold) and Appendix A, Section 3, Proposition 5.1 (ranks), covering Lemma 6.1, label counts, all for one Boolean lattice |
| `Statement.lean` | the statements |
| `Posets.lean` | subsets as vectors, `D` is the matrix of the strict product order |
| `Letters.lean` | Section 2.2, order of the letters and heights |
| `Power.lean` | Kronecker powers, formula (frob), grades |
| `Exact.lean`, `ExactMain.lean` | Section 8, formula (kernel), Theorem 1.3 |
| `Density.lean` | conditions on disjoint groups of places are independent |
| `Blockwise.lean`, `CubeCount.lean`, `Cubes.lean`, `Upper.lean` | Lemma 2.1(a), cubes, Section 4, upper bound |
| `Descent.lean` | Section 7.2, going down, for any graded matrix with an upper set |
| `Steps.lean`, `GuardMove.lean` | Lemma 7.1 (`l:column`) |
| `Blocks.lean` | Lemma 7.2 (`l:upper`) |
| `Deficit.lean` | "The numbers b_j", sum over the cubes |
| `Lower.lean`, `Main.lean` | Lemma 2.1(b), lower bound, Theorem 1.1 |

## Where the Lean proof differs from the written one

- Lemma 7.2 (`l:upper`): the upper set is made of disjoint blocks of places, whose number and size do not
  depend on `n`, in place of a random collection of sets of about `n^(1/4)` places. The conditions
  on disjoint blocks are independent, so no estimate of the number of marks is needed.
- Cubes of small dimension: only cubes below a fixed dimension are treated separately, not all with
  `d < n/q`.
- Theorem 1.3: the comparison of Jordan blocks is made with the ranks of the powers of `D`.
- Heights: explicit, `2^(j+1)` with the gap between `a` and `b` closed up to `1`.

No gap was found in the written proof.

Code under Apache-2.0. AI systems developed the paper and this formalization under Sinity's direction.
