# Orders from ballots, polynomials and a shuffle

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](making-orders.pdf) · [LaTeX](making-orders.tex) · [Lean](lean/) · [Programs](programs/)

The paper treats three questions from MathOverflow about orders of a finite set. Its sections can be read independently.

- **Ballots** (Section 2, [question 481671](https://mathoverflow.net/questions/481671)). Some ballots rank the same candidates. Are there always two orders that keep all unanimous comparisons and together contain every comparison made by at least half of the ballots? It [was known](https://lefttosolve.com/p/mo-481671) that the answer is no, from counterexamples in Lean by [Sai-yr](https://github.com/lefttosolve2/open-math-agents/pull/15967) (16 ballots of 32 candidates), [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/39797) (13 ballots of 26) and [parthag2211](https://github.com/lefttosolve2/open-math-agents/pull/49861) (6 ballots of 14). The paper gives four ballots of nine candidates, which is the smallest possible number of candidates, and a counterexample with *K* ballots for every *K* ≥ 4. If the orders must keep all unanimous comparisons and together contain every comparison made by at least *h* of *K* ballots, *K* − *h* + 1 of them are always enough and sometimes necessary.
- **Polynomials** (Section 3, [question 490705](https://mathoverflow.net/questions/490705)). At the numbers −1 + (8*N*²)^(−2*j*) with *j* = 1, …, *N*, the values of the polynomials with coefficients 0 and 1 and constant term 0 occur in all *N*! orders. That such numbers exist [was known](https://lefttosolve.com/p/mo-490705). If the numbers are chosen well, polynomials of degree e^(O(√*N*)) are enough. The degree must be at least *cN*²/log *N*.
- **A shuffle** (Section 4, [question 92083](https://mathoverflow.net/questions/92083)). Write first the letters in odd positions of a word and then those in even positions, and rearrange both parts by the same rule. How often must this be repeated until a word of length *n* returns? [Lamb-Stephen](https://github.com/lefttosolve2/open-math-agents/issues/316715) proved before, in Lean, that two times are enough exactly if *n* or *n* + 1 is a power of two (*n* ≥ 3). The paper gives all cycle lengths for *n* = 2^*b* + 1 and *n* = 2^*b* − 2. For *n* = 2^*b* + 1 and *n* = 2^*b* + 2 with odd *b* ≥ 3 the answer is *n* − 1.

A formula for the shuffle that covers all lengths is open, and so is the growth of the degree in the second question.

## Proof status

| Statement | Lean | Other support |
| --- | --- | --- |
| Four ballots of nine or more candidates (Theorem 2.1) | `Ballots.no_two_nine`, `Ballots.no_two_ge` | written proof |
| No counterexample with at most eight candidates | – | computer search, `small.py` |
| The number of orders (Theorem 2.2), with all three parts and the number of candidates | `Ballots.enough`, `Ballots.general`, `Ballots.fall_mul` | written proof |
| Consequences for two orders and for even *K* | `Ballots.two_of_three`, `Ballots.no_two`, `Ballots.minimal` | written proof |
| All *N*! orders at the explicit numbers (Theorem 3.1), with degree at most (8*N*²)^(2*N*) | `Orders.approx`, `Orders.explicit`, `Orders.all_orders` | written proof |
| Other sequences and bounds for the degree (Proposition 3.2, Theorem 3.3) | – | written proof |
| The shuffle as a truncated bit reversal, and the lengths of order two (Lemma 4.1) | `Shuffle.truncated`, `Shuffle.order_two` | written proof |
| The number of steps for *n* = 2^*b* + 1 (Theorem 4.2), for *n* = 2^*b* − 2 with odd *b* (Theorem 4.3), and for *n* = 2^*b* + 2 with odd *b* (Theorem 4.4) | `Shuffle.order_plus_one`, `Shuffle.order_plus_one_even`, `Shuffle.order_minus_two`, `Shuffle.order_plus_two` | written proof, tested for *b* ≤ 15 |
| Lengths and numbers of all cycles (Theorem 4.2 for even *b*, Theorem 4.3 for all *b*) | – | written proof, tested for *b* ≤ 15 |

The Lean files need only the core library of Lean 4.37.1 and use the axioms `propext`, `Classical.choice` and `Quot.sound`. A separate AI session of the same model family derived the proofs again, compared the Lean statements with the paper and rebuilt the Lean files. Its corrections are included. There was no human review, and we make no claim of priority.

## Reproduce

```sh
bash lean/check.sh                                                               # Lean 4.37.1, about twenty seconds
for p in ballots orders shuffle; do python3 -I -B programs/$p.py; done            # Python 3.10, a few seconds
python3 programs/small.py 7                                                      # with NumPy and SciPy, n = 8 takes several minutes
```

To typeset the paper, run `pdflatex making-orders.tex` three times in its folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.
