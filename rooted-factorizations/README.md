# Rooted factorizations of permutations

**Sinity · 29 December 2026 · Research note**

[Paper (PDF)](rooted-factorizations.pdf) · [LaTeX](rooted-factorizations.tex) · Lean: [Theorem 1](lean/Rooted.lean), [Theorem 3](lean/Count.lean) · [Program](programs/check.py)

Some elements of a finite set are called roots. A permutation is *rooted* if each of its cycles contains exactly one root. Let π be a permutation that maps roots to roots. [Marcel](https://mathoverflow.net/questions/228710) asks on MathOverflow for all pairs of rooted permutations with the product π, whether this problem is known, and how to name these factorizations.

- **Existence.** π is a product of two rooted permutations if and only if its cycles can be divided into groups such that each group contains a cycle of roots and Σ(μ − 1) − Σ(λ + 1) + 2 is even and not negative in each group. Here λ runs over the lengths of the cycles of roots and μ over the lengths of the other cycles in the group.
- **Complexity.** This is a partition problem, and it is NP-complete to decide. So there is no efficient formula for the number of factorizations in general, unless P = NP.
- **One cycle of roots.** If the *n* roots form one cycle and there are *m* other elements, the number of factorizations is

  $$\frac{(n+m-1)!}{(n-1)!^2}\int_0^1 P_{n-1}(2x-1)\prod_j\bigl(x^{\mu_j}-(x-1)^{\mu_j}\bigr)\,dx$$

  with the Legendre polynomial *P*. The case *n* = 1 contains Boccara's formula from 1980 for products of two long cycles. The example in the question is one of 150 factorizations.
- **Few roots, long cycles.** There are similar formulas for all cases with at most three roots, and a translation into products of two long cycles in which some fixed points have prescribed cyclic orders.

## Proof status

| Statement | Support |
|---|---|
| Theorem 1, existence | written proof and Lean, `Factor.factorization_iff` in `Rooted.lean` |
| Corollary 2, NP-completeness | written proof. The equivalence with the partition problem also in Lean, `Factor.fits_partition` |
| Theorem 3, number for one cycle of roots | two written proofs and Lean, `Factor.number` in `Count.lean` |
| Formula (2), Lemma 4, Propositions 5 and 6 | written proofs |

The program compares the statements with direct counts for small sets, except for Corollary 2. The Lean files use only the core library. The replay record lists `propext`, `Classical.choice` and `Quot.sound`. In the formal statement of Theorem 3 the polynomial under the integral is given by a list of rational coefficients, and `integral_unique` shows that the integral does not depend on this list. A separate AI session reviewed the [first edition](https://github.com/Sinity/odd-upper-counts/blob/4e40e7b138bc74b6ca31793527e8c3cef60fcf08/rooted-factorizations/rooted-factorizations.pdf), in which only Theorem 1 was formal. Another one compared the formal statement of Theorem 3 with the text. There has been no human review and we make no priority claim.

On [Left to Solve](https://lefttosolve.com/p/mo-228710) the factorization in the question was checked in Lean before (statement and first proof by Genbox, pull requests [83842](https://github.com/lefttosolve2/open-math-agents/pull/83842) and [81858](https://github.com/lefttosolve2/open-math-agents/pull/81858)), without a statement on other permutations.

## Reproduce

```sh
bash lean/check.sh              # Lean 4.37.1, about 15 seconds
python3 -I programs/check.py    # Python 3.10, a few seconds
```

To typeset the paper, run `pdflatex -no-shell-escape rooted-factorizations.tex` three times in its folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
