# Counting subsets with odd upper counts

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](odd-upper-sets.pdf) · [LaTeX](odd-upper-sets.tex) · [Finite checks](programs/small.py) · [Lean statement](../Challenge.lean) · [Lean proof](../Solution.lean)

Call a subset of a finite poset *odd* if every member has an odd number of members above it, itself included.

- **Families of sets** (Corollary 1.2). The number of odd families of subsets of an *n*-element set is (3/2 + o(1))^(2^*n*). This answers a [question of Mikhail Tikhomirov](https://mathoverflow.net/questions/420184).
- **Powers of a poset** (Theorem 1.1). The same base 3/2 holds for the powers of every fixed finite poset *Q* with two comparable elements, for example for grids and for the subcubes of a cube.
- **The stricter count** (Theorem 1.3). If an odd count also forces membership, the base depends on *Q*, and the paper determines it.

The lower order terms are not known.

This paper replaces two earlier ones: [*Counting set families with odd upper counts*](../paper/odd-upper-counts.pdf), now Corollary 1.2, and [*Odd upper counts in powers of a poset*](../powers/), now Theorems 1.1 and 1.3. Their files and the registered copies stay as they are.

## What Lean proves

Corollary 1.2 is completely proved in Lean, as `OMA.solution` in [`Solution.lean`](../Solution.lean), without hypotheses. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The [main page](../README.md#reading-and-checking-the-formalization) says how to check it.

**Written proofs, not in Lean:** Theorem 1.1 for general posets, and Theorem 1.3.

A separate AI session of the same model family read the whole paper, tested its steps with a program of its own and compiled the Lean file. It read the Lean statements, not every Lean proof line by line. There was no human review, and we make no claim of priority.

## Reproduce

`python3 -I -B odd-upper-sets/programs/small.py` from the root of the repository tests small cases in about three seconds. It needs NumPy, and no proof depends on it. To typeset the paper, run `pdflatex odd-upper-sets.tex` three times in this folder.

AI systems developed the arguments, the program, the formal proof and the text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
