# Counting set families with odd upper counts

[Paper (PDF)](paper/odd-upper-counts.pdf) · [Lean statement](Challenge.lean) · [Lean proof](Solution.lean) · [Provenance](formalization.yaml)

[Hexagon preprint](https://hexagonmath.org/2612.05298) · [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000034&version=1) · [Diderot](https://projectdiderot.com/papers/8061d675-23d6-4e65-86e7-f39c41a8aac2)

> There is a newer paper: [*Counting subsets with odd upper counts*](odd-upper-sets/) ([PDF](odd-upper-sets/odd-upper-sets.pdf)). It contains the theorem below as Corollary 1.2 and extends it to powers of posets. This page, the paper and the Lean proof stay as they were.

Choose a family of subsets of an $n$-element set. For every member, count
how many members contain it, **including itself**. How many families give
an odd answer every time?

For example, the family consisting of the empty set and two distinct
singletons passes. Its three counts are 3, 1 and 1. Removing one of the
singletons makes the empty set's count even. The empty family passes
vacuously, so there is always at least one family to count.

Let $F_n$ be the number of such families. We prove

```math
\lim_{n\to\infty} \frac{\log_2 F_n}{2^n}=\log_2(3/2).
```

This answers [Mikhail Tikhomirov's update to MathOverflow 420184](https://mathoverflow.net/questions/420184).
The [previously known count](https://doi.org/10.1080/00207160.2010.509428)
for the stronger rule, in which oddness also **forces** membership, gives
a lower bound of $1/2$ for the normalized logarithm. The one-way rule
raises the limiting value to about $0.5849625$. The theorem determines the
leading term of the logarithm. Smaller terms in that logarithm, an exact
enumeration algorithm and the motivating descent-set question remain outside
its scope.

## More papers

- [**Counting subsets with odd upper counts**](odd-upper-sets/) ([PDF](odd-upper-sets/odd-upper-sets.pdf)): the constant 3/2 is the same for the powers of every fixed poset with two comparable elements. If an odd count also forces membership, the constant depends on the poset and is determined. Written proof, not formalized beyond the case below. This paper replaces the one described on this page and [the earlier paper on powers](powers/).
- [**How often is a descent statistic odd?**](descent-parity/) ([PDF](descent-parity/descent-parity.pdf)): the question about permutations that led to the counting problem above. The proportion of odd descent sets tends to 1/2 very fast as the number of ones in the binary expansion of *n* grows. The same method explains two factors of a descent set polynomial. The paper also treats the Euler characteristics of induced subcomplexes and descents in several rows. Written proofs, with parts in Lean. It replaces the earlier papers [*How many descent sets are odd*](descents/), [*Two cyclotomic factors*](digits/), [*Euler parity*](euler/) and [*Why even totals win in two rows*](#why-even-totals-win-in-two-rows).
- [**Which pairs of descent sets occur?**](pairs/) ([PDF](pairs/pairs.pdf)): a criterion for the descent sets of a permutation and its inverse, and the number of pairs that do not occur, up to a second term. All results are in Lean.
- [**Orders from ballots, polynomials and a shuffle**](making-orders/) ([PDF](making-orders/making-orders.pdf)): three questions about orders of a finite set, unrelated to the families above. Four voters who rank nine candidates can give a majority graph that no two rankings realise, and the paper finds how many rankings are needed in general. Polynomials with coefficients 0 and 1 can put their values into any order. For some lengths the paper finds how often a recursive shuffle must be repeated until a word returns. Lean proves most of the results.
- [**Solving permutation puzzles by placing a fraction of the pieces**](placing-pieces/) ([PDF](placing-pieces/placing-pieces.pdf)): a question about permutation groups, unrelated to the families above. Suppose that some move of a puzzle with *n* pieces puts any *m* chosen pieces where we want them. If *m* is a fixed share of *n*, a number of moves that depends only on this share reaches everything that can be reached. Written proofs. Lean proves a version in which moves can also be undone.
- [**Cheap dances in which everyone meets**](cheap-dances/) ([PDF](cheap-dances/cheap-dances.pdf)): a question about orders, unrelated to the families above. How far must the dancers in a row move until every two have stood next to each other? If only neighbours change places, *n* dancers need exactly (*n*−1)(*n*−2), which is in Lean. With arbitrary steps eight dancers need 34 instead of 42, by an exhaustive search.
- [**Rooted factorizations of permutations**](rooted-factorizations/) ([PDF](rooted-factorizations/rooted-factorizations.pdf)): a question about permutations, unrelated to the families above. Some elements are marked, and a permutation maps marked elements to marked elements. When is it a product of two permutations whose cycles each contain exactly one marked element? The criterion is a partition problem. It is NP-complete to decide. If the marked elements form one cycle, a formula with a Legendre polynomial counts the products. The criterion and the formula are in Lean.
- [**Fair coins for families with odd upper counts**](families/) ([PDF](families/families.pdf)): limit laws for a random construction of the families above.

The next sections are about the paper on families of sets.

## Why three halves?

At each subset let $x$ indicate membership and $y$ be the parity of the
number of strict supersets in the family. The only forbidden pair is
$(1,1)$. Of the three binary equations $x=0$, $y=0$, $x+y=1$ (modulo two),
each allowed pair satisfies exactly two. Independently choosing a uniform
equation at each subset therefore gives an expected number of solutions
equal to $F_n (2/3)^{2^n}$.

To show why this identity determines the growth rate, one must control
both the number of solutions of a consistent system and the possibility
of inconsistency. The upper bound uses dimensions of homogeneous systems.
For the lower bound, a construction proceeding from larger sets to smaller
ones enforces the parity rule while meeting all but a vanishing fraction
of the sampled equations on average. The two bounds use a qualitative
influence inequality, proved in the same file. The
[full argument](https://github.com/Sinity/open-math-agents/blob/50fc67dfec90172cc7208f9dccc25de04fb7cf25/mo-420184.md)
includes the finite estimates and limiting arguments.

## Reading and checking the formalization

In [Challenge.lean](Challenge.lean), `OMA.S_mo_420184.F n` is the finite
set of all admissible families on `Fin n`. Its cardinality is $F_n$.
The test runs over members only, with non-strict inclusion. There are no
restrictions on $n$ and no hypotheses in `OMA.solution`. The theorem uses
real division, base-two logarithms and convergence as $n$ tends to infinity.

The challenge deliberately leaves that theorem unproved. The family
definition is explicit. [Solution.lean](Solution.lean) imports Mathlib
independently and supplies the entire proof. In a checkout with Lean
managed by [elan](https://github.com/leanprover/elan), run

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The pins are Lean 4.37.1 and Mathlib v4.37.1. The only axioms used by
`OMA.solution` are `propext`, `Classical.choice` and `Quot.sound`.
The local comparison also passed with both bundled external kernels,
con-ron and NanoDa, registered as in the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh).

## Origin and credit

The [first public version](https://github.com/Sinity/open-math-agents/commit/196637e3372b7196d9a908702126dd8269d5923c)
of this development appeared on 20 December 2026 with its exposition and
Lean 4.33.1 proof. This repository ports the same result to a standalone
project. The [catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/5cda838c8adb3f4ee55f04507e0592c35e8c6a5d/statements/mo-420184.lean)
by @zarnab222-dev supplied the family definition. Its theorem checks the
first four examples. The [proposed correction](https://github.com/lefttosolve2/open-math-agents/issues/168932#issuecomment-7893914535)
asks for the limit instead. This repository is independent of that review.

Searches by the question, numerical sequence, equivalent Boolean-transform
condition and related references found no earlier solution of the limit.
Priority remains uncertain. Machine checking establishes the formal theorem
and leaves the mathematical interpretation and the literature comparison
open to readers' scrutiny.

Sinity initiated
and directed the project, provided the computing environment and is
responsible for this repository. OpenAI Codex (GPT-6.3 Astra) developed
the mathematics, formalization and exposition. Claude Fable 5.2 reviewed
an earlier argument. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under
[Apache-2.0](LICENSE). The paper is also available under CC BY 4.0
([NOTICE](NOTICE)). Cited publications and dependencies retain their own
licences.

## Why even totals win in two rows

> This paper is now part of [*How often is a descent statistic odd?*](descent-parity/), Theorem 1.4 and Section 7. There a direct rule replaces the pairing by counting, and [Lean](columns/lean/) proves the sign of the difference for every number of rows. The rest of this section describes the earlier paper.

[Preprint](columns/columns.pdf) · [LaTeX](columns/columns.tex) · [Checks](columns/check.py)

Compare each entry with both entries of the next column. Even descent totals outnumber odd ones for every number of columns. A calculation with random chords gives the exponential generating function. Ranking and unranking give an injection, which answers the update to [MathOverflow 302273](https://mathoverflow.net/questions/302273). [FelixGraeber](https://github.com/lefttosolve2/open-math-agents/pull/88537#issuecomment-7320156021) had published both results before, on 1 December 2026, with the same kind of proof for the generating function.

Run `python3 -IB columns/check.py` from the repository root. Direct comparison through four columns and rank counts through twelve agree with the integral recurrence, which matches the generating function through forty columns. To rebuild the PDF, run `pdflatex -halt-on-error columns.tex` three times in its directory with TeX Live 2025.

Written proof, no Lean verification. AI systems developed and checked the argument under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.
