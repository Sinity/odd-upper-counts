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
```

The first program checks every pair of masks through n = 8 against enumeration of permutations. It checks the common shape on passing pairs, counts long-part starts and compares the partition formula with fixed counts for n = 1 through 13, 20 and 24. At n = 24 it gives 68863018625798.

The second program constructs a witness permutation for every passing pair through n = 8. Its function witness(n,s,t) encodes descent i by bit i−1 and returns a one-based permutation or None. It fills the columns greedily by residual capacity, sorts rows, standardizes the tableaux, and uses inverse Robinson–Schensted. Greedy choice follows by an exchange. If a desired column of larger or equal residual capacity is missed while another is used, some later symbol uses the desired column but misses the other one. Swap those two incidences.

## Formal scope

Run `lake env bash pairs/check.sh` from the repository root with its pinned Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The script compiles all three files in a temporary directory, prints all 30 statements and checks axiom reports against propext, Classical.choice and Quot.sound.

* `JointDescents.necessary` proves (2) for the actual descent sets of a permutation and its inverse. Indices start at zero. Cuts are stored at the preceding position. Membership of the last index never affects the runs. All positions with the same preceding cuts form one run. The comparison uses arbitrary sets of run labels in place of the largest j parts. Among j labels the largest j runs maximize the left side, while unused labels add zero mass.
* `JointDescents.witness` characterizes a failed comparison by the strict inequality in (3). The first set may include unused labels. Removing them preserves the strict inequality. `obstruction_length` gives the length constraint and `disjoint_failures` rules out failure in both orientations for every positive n.
* `JointDescents.shape` proves the common shape construction given the prefix inequalities, monotonicity, concavity and endpoint conditions in its statement. `witnessLength` is the arithmetic lemma used in the length argument. Shape.lean uses only Std.
* `JointDescents.common` derives those prefix hypotheses from the actual run sets under the orientation and dominance conditions. It proves the exact width, height, concavity and bounds. `largest` uses the maximum mass of at most j runs and `conjugate` sums their truncated sizes. `oriented` identifies the part-count condition with comparing the numbers of genuine cuts.

The edition remains partially formalized. The construction of tableaux, Robinson–Schensted correspondence, sufficiency for actual permutations, enumeration and asymptotic estimates have written proofs.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.
