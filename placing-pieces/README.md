# Solving permutation puzzles by placing a fraction of the pieces

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](placing-pieces.pdf) · [LaTeX](placing-pieces.tex) · [Lean](lean/) · [Program](programs/check.py)

Let 1 ≤ *m* ≤ *n*. A set *S* of permutations of *n* points places *m* points if it realizes every injection of *m* points, with no restriction on the remaining images. [Dmytro Taranovsky](https://mathoverflow.net/questions/454454) asks whether every element of the generated group is a product of O(*n*/*m*) elements of *S* for *m* > 3.

**Yes for the fixed-fraction special case.** For every fixed 0 < ε ≤ 1 there is a constant C(ε) such that at most C(ε) elements of *S* suffice whenever ⌈ε*n*⌉ ≤ *m* ≤ *n*. The general bound with a single absolute constant remains unresolved here. At 4 ≤ *m* ≤ *n* ≤ *m* + 2, [bigdegenenergy](https://github.com/lefttosolve2/open-math-agents/pull/256918) already proved that two factors suffice.

## Proof status

The paper gives written proofs of both theorems. With inverses allowed, Theorem 1 gives at most (4*n*/*m*)^(32*n*/*m*) factors for *m* ≥ 16√*n*. Theorem 2 uses only elements of *S* and relies on [Gill, Lifshitz, Pyber and Szabó, Theorem 1.3](https://arxiv.org/abs/2408.07800v2). The further quantitative estimate uses [Lifshitz, Theorem 1.2](https://arxiv.org/abs/2408.10127v2). The program checks finite examples and samples numerical estimates.

The accompanying Lean 4 file concerns products **with inverses**. It uses the tuple placement assumption in both declarations.

- `Placing.short_products` gives (256*T*)^(128*T* + 3) factors for integers *T* ≥ 1 and 8192*T* ≤ *m* ≤ *n* ≤ *Tm*.
- `Placing.bounded_products` gives one bound for each *T* ≥ 1 over *m* ≤ *n* ≤ *Tm*.

The explicit estimate of Theorem 1 and the result without inverses are supported by the written arguments. The Lean file uses only the core library. The included replay record lists `propext`, `Classical.choice` and `Quot.sound` for the two named declarations. There has been no human review and we make no priority claim.

## Reproduce

```sh
bash lean/check.sh                  # Lean 4.37.1, about seven seconds
python3 -I programs/check.py        # Python 3.10, a few seconds
```

To typeset the paper, run `pdflatex -no-shell-escape placing-pieces.tex` three times in its folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
