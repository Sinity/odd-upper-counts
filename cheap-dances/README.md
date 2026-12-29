# Cheap dances in which everyone meets

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](cheap-dances.pdf) · [LaTeX](cheap-dances.tex) · [Lean](lean/) · [Programs](programs/)

A row of *n* dancers is rearranged step by step. A step costs the sum of the distances by which the dancers move. On [MathOverflow](https://mathoverflow.net/questions/61905) Fumiyo Eda asks for cheap dances in which dancers within a given starting distance stand next to each other at some time. If this has to happen for every two dancers, Eda suspects that eight dancers need at least 42.

- **Neighbours only: yes, exactly.** Let *n* ≥ 2. If dancers only change places with their neighbours, or more generally if no step reverses the order of three dancers, the least cost is (*n*−1)(*n*−2). For *n* = 8 this is 42. In other words, (*n*−1)(*n*−2)/2 exchanges of neighbours are necessary and sufficient.
- **Arbitrary steps: no.** Eight dancers can do it with cost 34. An exhaustive search shows that this is least possible, for any number of steps. The least cost for 3 ≤ *n* ≤ 9 is 2, 6, 10, 16, 24, 34, 46. In general it lies between ⅔(*n*−1)(*n*−2) and (*n*−1)(*n*−2).
- **Meetings within a radius.** If only dancers at starting distance at most 2 have to meet, the least cost is 2(*p* + ⌊*p*/2⌋) with *p* = ⌊(*n*−1)/2⌋. For every larger radius we give the least cost up to a constant factor.

Exchanges of neighbours are the SWAP gates of qubits on a line. The schedule with (*n*−1)(*n*−2)/2 gates is due to [Weggemans et al.](https://doi.org/10.22331/q-2022-04-13-687), whose lower bound is half as large. We found no earlier proof that this number is least possible.

## Proof status

| Statement, for *n* ≥ 2 | Support |
|---|---|
| Theorem 1, least cost (*n*−1)(*n*−2) if no step reverses three dancers, attained by exchanges of neighbours | written proof and Lean: `Dance.least_cost`, `Dance.fewest_exchanges`, `DanceAudit.strict_optimum` |
| Theorem 2, the general bounds | written proof and Lean: `Dance.any_lower`, `DanceAudit.unrestricted` |
| Dances of cost 42 and 34 for eight dancers | Lean: `Dance.question`, `Dance.thirty_four`. **That 34 is least possible is not in Lean** |
| Theorem 2, values for *n* ≤ 9 | exhaustive search, two programs for *n* ≤ 8, one for *n* = 9 |
| Theorem 3, radius | written proof, checked by program for small *n* |

The Lean files use only the core library. All seven declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, see the [replay record](lean/REPLAY.txt). Separate AI sessions reviewed the text and replayed the Lean files. There has been no human review and we make no priority claim.

On [Left to Solve](https://lefttosolve.com/p/mo-61905) the meetings and the cost of Eda's dance were checked in Lean before (statement by [Genbox](https://github.com/lefttosolve2/open-math-agents/pull/88616), proof by [caa1982](https://github.com/lefttosolve2/open-math-agents/pull/88814)), without a statement on the least cost.

## Reproduce

```sh
bash lean/check.sh                  # Lean 4.37.1
python3 -I programs/check.py        # Python 3.10, about ten seconds
g++ -O2 -std=c++17 -o nine programs/nine.cpp && ./nine 9 22    # nine dancers, one minute, 3 GB
```

To typeset the paper, run `pdflatex -no-shell-escape cheap-dances.tex` three times in its folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
