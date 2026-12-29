# How often is a descent statistic odd?

**Sinity · Third edition, 29 December 2026 · Research preprint**

[Paper (PDF)](descent-parity.pdf) · [LaTeX](descent-parity.tex) · [Programs](programs/) · Lean: [recurrence and reduction](../descents/lean/), [length 14](../digits/), [triangles](../euler/Triangles.lean), [several rows](../columns/lean/) · [First](https://github.com/Sinity/odd-upper-counts/blob/87a0c7ca91f1432937afd9c0f60480613fb1c058/descent-parity/descent-parity.pdf) and [second](https://github.com/Sinity/odd-upper-counts/blob/4e40e7b138bc74b6ca31793527e8c3cef60fcf08/descent-parity/descent-parity.pdf) edition (PDF)

Write the numbers 1 to *n* in any order and mark the places where the next number is smaller. For each set of marks, count the orders that produce it. Is this count odd for half of the sets?

- **Almost** (Theorem 1.1). The proportion depends only on the number *k* of ones in the binary expansion of *n*, as [Chebikin, Ehrenborg, Pylyavskyy and Readdy](https://arxiv.org/abs/0705.2451) showed. For *k* ≥ 4 it differs from ½ by at most 2^(−*c*·√(*N*/*k*³)) with *N* = binom(*k*, ⌊*k*/2⌋) and a constant *c* > 0. For the exact proportion [PythonProgrammer77](https://github.com/lefttosolve2/open-math-agents/issues/126584#issuecomment-8103287043) had published a procedure similar to those of Theorem 3.1.
- **Two cyclotomic factors** (Theorem 1.2). The reduction to digits extends to all prime powers. It explains two factors of the descent set polynomial for *n* = 14 that [Ehrenborg and Fox](https://arxiv.org/abs/1408.6858) had left open. They return at every length 14·2^*h*.
- **Simplicial complexes** (Theorem 1.3). When do exactly half of the induced subcomplexes have odd Euler characteristic? Tests decide this in several classes.
- **Several rows** (Theorem 1.4). Among the fillings of an even number of rows, those with an even number of descents always win, and a simple rule pairs off the others. For an odd number of rows the difference is zero or changes its sign with the number of columns. The paper also treats columns of different heights. For two rows it finds the growth of the difference. The exact difference for two rows was found first by [FelixGraeber](https://github.com/lefttosolve2/open-math-agents/pull/88537#issuecomment-7320156021) on 1 December 2026, with a [pairing in Lean](https://github.com/lefttosolve2/open-math-agents/issues/126496#issuecomment-7323188590).

A classification of all balanced complexes is open.

The second edition treats any number of rows and columns of different heights. The first edition had two rows only. The third edition has the same results. It adds two Lean proofs, for columns of different heights and for the exact difference for two rows, and gives a shorter proof of the latter.

This paper replaces four earlier ones. Their files stay in place.

| Earlier paper | Now |
| --- | --- |
| [*How many descent sets are odd*](../descents/) | Theorem 1.1, Sections 2 to 4 |
| [*Two cyclotomic factors of the fourteenth descent set polynomial*](../digits/) | Theorem 1.2, Sections 2 and 5 |
| [*Euler parity of induced subcomplexes*](../euler/) | Theorem 1.3, Section 6 |
| [*Why even totals win in two rows*](../columns/columns.pdf) | Theorem 1.4(b), Section 7. The pairing there works by counting. Theorem 7.1 replaces it by a direct rule |

## Proof status

**All main theorems have written proofs.** Lean proves Theorem 1.4(a), the generating function in Theorem 1.4(b) and parts of the others:

| Paper | Lean | Scope |
| --- | --- | --- |
| The recurrence modulo two for every *n*, from permutations, and the reduction to the number of ones (Corollary 2.3) | [`descents/lean`](../descents/lean/) | complete |
| The counts for *n* = 14, from the recurrence | [`digits`](../digits/) | complete for solutions of the recurrence. That the numbers of permutations satisfy it modulo four is a written proof |
| The signed sums for chains and cycles of triangles (Theorem 1.3(c)) | [`euler/Triangles.lean`](../euler/Triangles.lean) | the link to the Euler characteristic is a written proof |
| The sign of the difference for *h* rows and *N* columns (Theorem 1.4(a)), and the rule that pairs the fillings | [`columns/lean`](../columns/lean/) | complete, for all *h* and *N* |
| When the difference vanishes for columns of any heights, and its sign (Theorem 7.2) | [`columns/lean/Heights.lean`](../columns/lean/Heights.lean) | complete |
| The generating function for two rows (first formula of Theorem 1.4(b)) | [`columns/lean/TwoRows.lean`](../columns/lean/TwoRows.lean) | complete, as an identity between integers for every *N*. The growth rate is a written proof |

The table of residues in Section 5 is part of the proof of Theorem 1.2. Two programs compute it independently. Two further programs give the same proportion for seven ones.

A separate AI session of the same model family read the whole first edition, repeated finite steps with programs of its own and rebuilt the Lean files. One of its programs is `half.cc`. Another separate session of this family checked Theorem 1.4(a), Sections 7.1 to 7.4 and `columns/lean/Columns.lean` in the same way. A third session compared the statements of `Heights.lean` and `TwoRows.lean` with the text. There was no human review, and we make no claim of priority.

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
