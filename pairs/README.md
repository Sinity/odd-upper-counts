# Which pairs of descent sets occur?

Sinity · Research preprint · 28 December 2026

[Paper](pairs.pdf) · [LaTeX source](pairs.tex) · [Lean statements](Statement.lean)

For prescribed descent sets of a permutation and its inverse, one dominance comparison after choosing the orientation is necessary and sufficient. The missing proportion is (8n+4)/9·(3/4)ⁿ + 4/(25φ⁶)·n³γⁿ + O(n²γⁿ), where φ is the golden ratio and γ = φ²/4 ≈ 0.6545. Divided by n(3/4)ⁿ it tends to 8/9. These settle Conjecture 5.1 and Conjecture 3.8 of [Vamshi Jandhyala, manuscript version 3](https://hexagonmath.org/pdf/2612.02605v1). The earlier leading asymptotic and growth constant are due to that work. This paper addresses existence of an ordered pair, independently of its multiplicity.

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

Run `lake env bash pairs/check.sh` from the repository root with its pinned Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The script compiles all thirteen files in a temporary directory, prints all 317 statements and checks axiom reports against propext, Classical.choice and Quot.sound.

[Statement.lean](Statement.lean) contains the results of the paper with definitions from Mathlib only. A set S of places from 1 to n − 1 is a `Finset (Fin (n-1))` in which j stands for the place j + 1. `Occurs S T` says that S and T are the descent sets of a permutation and its inverse. `F n` is the number of different pairs that occur. `parts S` is the partition formed by the lengths after cutting 1, …, n behind each place in S.

| Paper | Theorem |
|---|---|
| Criterion (2) | `criterion` if T has at most as many elements as S, `exchange` for the other case |
| Common shape with the exact numbers of rows and columns | `shape` |
| Conjecture 5.1 of Jandhyala, a pair occurs iff its dominance intervals meet | `intervals` |
| Formula (3) | `failure` |
| Formula (4), the sum over pairs of partitions | `grouped` |
| Formula (5) with an explicit error for every n ≥ 1 | `bounds` |
| Expansion (1), γ = (3+√5)/8 | `expansion`, and `uniform` with one constant for every n ≥ 1 |
| Limit 8/9 | `limit` |
| The error of the first term divided by n³γⁿ tends to 4/(25φ⁶) = (36−16√5)/25 | `second`, `constant` |
| Conjecture 3.8 of Jandhyala for every n ≥ 2 | `bounded` |
| Missing fraction zero at n = 1 and positive for n ≥ 2 | `first`, `positive` |

`counted` identifies `F n` with the count in the other files. The quotient in Conjecture 3.8 is zero at n = 1, so n ≥ 2 is needed there.

### The test on masks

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

### Integer partitions

* [Partitions.lean](Partitions.lean) passes from masks to partitions. By `largest_top` the largest total length of k runs is the sum of the k largest parts. `top_conjugate` gives the prefix sums of Mathlib’s conjugate partition. `sizes_lift` identifies the runs with the blocks of a Mathlib composition. `orders_count` counts the orders of the parts. `JointDescents.grouped` then collects `enumeration` by pairs of partitions.
* [Intervals.lean](Intervals.lean) proves Conjecture 5.1. By `dominates_self` a run of S and a run of its complement share at most one position. By `partition_of_concave` the pointwise minimum of two sequences of prefix sums belongs to a partition. The same lemma turns `common` into the shape in `common_shape`.

### Size of the deficit

* [Deficit.lean](Deficit.lean) counts distinct ordered pairs as the image of all permutations. `enumeration` expresses the missing count as twice the number of failures in one orientation. `smaller_failure` finds a witness in (3) with an index of at most √n. The file also contains earlier bounds, 2/27 and 8 for large n in `jandhyala`. The limit replaces them.
* [Weights.lean](Weights.lean) bounds the failures with 3 to √n parts in `many_total`. A mask gets a factor 2 for each position with at least three predecessors in its part. With suitable end weights the sum over all masks grows by at most 5/2 per gap, by `weight_three`.
* [Parts.lean](Parts.lean) treats failures with one part. `single_mass` is the exact number of long parts, summed over all pairs of masks. `pair_moment` bounds the pairs of long parts in one mask, and `both_total` the pairs of masks that both have one.
* [Moments.lean](Moments.lean) averages over masks with a factor 2 for each position with at least two predecessors. The golden end weights give growth by exactly φ² per gap, by `total_two`. `centre` and `spread` give the first two moments of the number of such positions and of the number of parts of size one. `cubic` evaluates the average of their cubic product.
* [Cells.lean](Cells.lean) treats failures with two parts. Fix Y and a total length m. A cell consists of the X in which two parts start at given places, the first has a given size, and both together exceed m. `cell_card` is its exact size. `three_many` passes from three parts of large total length to a failure with three parts, so few X lie in two cells. `rest_count` compares the number of failures with the sum over all cells. `skew_total` bounds the pairs that also fail in the other direction with at most two parts.
* [Limit.lean](Limit.lean) combines these estimates to `missing_bounds`, which is (5), and derives (1), both limits and the statements for every n ≥ 2.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.
