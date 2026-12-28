# How often is a descent statistic odd?

**Sinity · 28 December 2026 · Research preprint**

[Paper (PDF)](descent-parity.pdf) · [LaTeX](descent-parity.tex) · [Programs](programs/) · Lean: [recurrence and reduction](../descents/lean/), [length 14](../digits/), [triangles](../euler/Triangles.lean)

Write the numbers 1 to *n* in any order and mark the places where the next number is smaller. For each set of marks, count the orders that produce it. Is this count odd for half of the sets?

- **Almost** (Theorem 1.1). The proportion depends only on the number *k* of ones in the binary expansion of *n*, as [Chebikin, Ehrenborg, Pylyavskyy and Readdy](https://arxiv.org/abs/0705.2451) showed. For *k* ≥ 4 it differs from ½ by at most 2^(−*c*·√(*N*/*k*³)) with *N* = binom(*k*, ⌊*k*/2⌋) and a constant *c* > 0.
- **Two cyclotomic factors** (Theorem 1.2). The reduction to digits extends to all prime powers. It explains two factors of the descent set polynomial for *n* = 14 that [Ehrenborg and Fox](https://arxiv.org/abs/1408.6858) had left open. They return at every length 14·2^*h*.
- **Simplicial complexes** (Theorem 1.3). When do exactly half of the induced subcomplexes have odd Euler characteristic? Tests decide this in several classes.
- **Two rows** (Theorem 1.4). Among the fillings of two rows, those with an even number of descents always win. The paper finds the exact difference and its growth.

A classification of all balanced complexes is open.

This paper replaces four earlier ones. Their files stay in place.

| Earlier paper | Now |
| --- | --- |
| [*How many descent sets are odd*](../descents/) | Theorem 1.1, Sections 2 to 4 |
| [*Two cyclotomic factors of the fourteenth descent set polynomial*](../digits/) | Theorem 1.2, Sections 2 and 5 |
| [*Euler parity of induced subcomplexes*](../euler/) | Theorem 1.3, Section 6 |
| [*Why even totals win in two rows*](../columns/columns.pdf) | Theorem 1.4, Section 7 |

## Proof status

**All main theorems have written proofs.** Lean proves parts of them:

| Paper | Lean | Scope |
| --- | --- | --- |
| The recurrence modulo two for every *n*, from permutations, and the reduction to the number of ones (Corollary 2.3) | [`descents/lean`](../descents/lean/) | complete |
| The counts for *n* = 14, from the recurrence | [`digits`](../digits/) | complete for solutions of the recurrence. That the numbers of permutations satisfy it modulo four is a written proof |
| The signed sums for chains and cycles of triangles (Theorem 1.3(c)) | [`euler/Triangles.lean`](../euler/Triangles.lean) | the link to the Euler characteristic is a written proof |

The table of residues in Section 5 is part of the proof of Theorem 1.2. Two programs compute it independently. Two further programs give the same proportion for seven ones.

A separate AI session of the same model family read the whole paper, repeated finite steps with programs of its own and rebuilt the Lean files. One of its programs is `half.cc`. There was no human review, and we make no claim of priority.

## Reproduce

With Python 3.10 or later and no packages, from the root of the repository:

```sh
for f in descent-parity/programs/*.py; do python3 -I -B "$f"; done      # a few seconds
```

For the proportion of odd counts at *k* ones, with a C++20 compiler:

```sh
cd descent-parity/programs
g++ -O3 -march=native -std=c++20 -o descents descents.cc && ./descents 6 0 1    # for k = 7 see the first lines
g++ -O2 -std=c++20 -pthread -o half half.cc && ./half 7                         # about a minute
```

To typeset the paper, run `pdflatex descent-parity.tex` three times in its folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).
