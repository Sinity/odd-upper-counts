# Which pairs of descent sets occur?

Sinity · Research preprint · 28 December 2026

[Paper](pairs.pdf) · [LaTeX source](pairs.tex) · [Run inequalities](Runs.lean) · [Common shape](Prefix.lean)

For prescribed descent sets of a permutation and its inverse, one dominance comparison after choosing the orientation is necessary and sufficient. The missing proportion divided by n(3/4)ⁿ tends to 8/9. These settle Conjecture 5.1 and the asymptotic bounds of Conjecture 3.8 of [Vamshi Jandhyala, manuscript version 3](https://hexagonmath.org/pdf/2612.02605v1). The earlier leading asymptotic and growth constant are due to that work. This paper addresses existence of an ordered pair, independently of its multiplicity.

## Verification

Run the following with Python 3.10 or later, standard library only.

```sh
sha256sum -c SHA256SUMS
python3 -B check.py
python3 -B witness.py
python3 -B diagrams.py
```

The first program checks every pair of masks through n = 8 against enumeration of permutations. It checks the common shape on passing pairs, counts long-part starts and compares the partition formula with fixed counts for n = 1 through 13, 20 and 24. At n = 24 it gives 68863018625798.

The second program constructs a witness permutation for every passing pair through n = 8. Its function witness(n,s,t) encodes descent i by bit i−1 and returns a one-based permutation or None. It fills the columns greedily by residual capacity, sorts rows, standardizes the tableaux, and uses inverse Robinson–Schensted. Greedy choice follows by an exchange. If a desired column of larger or equal residual capacity is missed while another is used, some later symbol uses the desired column but misses the other one. Swap those two incidences.

The third program constructs the inverse growth diagram from the two sequences of row numbers. It compares with the second program for every pair of masks through n = 8. Through n = 10 it checks the smaller-witness reduction, counts of long starts and the estimate for pairs of adjacent gaps.

## Formal scope

Run `lake env bash pairs/check.sh` from the repository root with its pinned Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The script compiles all five files in a temporary directory, prints all 117 statements and checks axiom reports against propext, Classical.choice and Quot.sound.

* `JointDescents.necessary` proves (2) for the actual descent sets of a permutation and its inverse. Indices start at zero. Cuts are stored at the preceding position. Membership of the last index never affects the runs. All positions with the same preceding cuts form one run. The comparison uses arbitrary sets of run labels in place of the largest j parts. Among j labels the largest j runs maximize the left side, while unused labels add zero mass.
* `JointDescents.witness` characterizes a failed comparison by the strict inequality in (3). The first set may include unused labels. Removing them preserves the strict inequality. `obstruction_length` gives the length constraint and `disjoint_failures` rules out failure in both orientations for every positive n.
* `JointDescents.shape` proves the common shape construction given the prefix inequalities, monotonicity, concavity and endpoint conditions in its statement. `witnessLength` is the arithmetic lemma used in the length argument. Shape.lean uses only Std.
* `JointDescents.common` derives those prefix hypotheses from the actual run sets under the orientation and dominance conditions. It proves the exact width, height, concavity and bounds. `largest` uses the maximum mass of at most j runs and `conjugate` sums their truncated sizes. `oriented` identifies the part-count condition with comparing the numbers of genuine cuts.

### Existence

[Criterion.lean](Criterion.lean) proves both directions of the test for actual permutations. In `criterion`, n is positive, S and T are genuine sets of gaps and T has at most as many cuts as S. Exchange S and T by inverting the permutation when necessary. The theorem `real_iff` in [Deficit.lean](Deficit.lean) gives the symmetric version.

* `margins` derives the binary margin theorem from Hall’s theorem. Each unused place in a column adds one request allowed anywhere in that column. Requests for the original symbols can use only their own rows. Matching all requests to distinct cells enforces the capacities.
* `rerank` puts equal symbols in decreasing order of depth. A tableau is represented by the row numbers of its entries, read backwards. In `tableau` each deletion takes a corner. The height bound in `forced` ensures that every required boundary is a descent. Transposition complements the descents.
* `Growth.inverse` uses the inverse growth diagram. Start at the final shape and pass two corner deletions through each square. Distinct deletions keep their labels. Equal positive labels decrease by one. The steps from one to zero locate the entries of a permutation. Comparing adjacent paths gives its descents and those of its inverse. This is the existence direction needed here.
* `dual_bound` supplies the opposite set of capacities. The proof of `sufficient` joins the two tableaux on the common shape.

### Size of the deficit

[Deficit.lean](Deficit.lean) counts distinct ordered pairs as the image of all permutations. The theorem `enumeration` expresses the missing count as twice the number of failures in one orientation. The theorem `jandhyala` proves that the missing fraction divided by n(3/4)ⁿ is eventually between 2/27 and 8. Here is why the coarser estimates suffice.

For the lower bound, fix q parts in the second composition. Count starts after a cut in the first composition followed by q consecutive noncuts. Weight each such start by q. Their disjoint intervals contribute at most n for any pair. Summing over the other mask takes just the first two moments of a tilted binomial law.

For the upper bound, a witness in (3) has kl strictly less than n. Exchange the compositions if necessary so the smaller index is at most √n. For one part it suffices to specify a start. For two or more, record at most ⌊√n⌋ pairs of endpoints. Each cut of the other mask costs a factor of one half. A cut immediately followed by a noncut costs another factor of one half because that part contributes at least two to the truncated sum. For each adjacent pair of gaps the four weights sum to at most 2, strictly below (3/2)². That saving absorbs the number of records.

The edition remains partially formalized. The sharper limit 8/9, the second term and the error estimate in (1), and the grouping by integer partitions in (4) have written proofs.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.
