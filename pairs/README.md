# Which pairs of descent sets occur?

Sinity · Research preprint · 28 December 2026

[Paper](pairs.pdf) · [LaTeX source](pairs.tex) · [Lean supplement](Shape.lean)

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

With Lean v4.37.1 run `lean Shape.lean`. It uses only Std. The theorem JointDescents.shape assumes the dominance, hook and total bounds on one prefix function, and the prescribed start, first value, monotonicity and concavity on the other. It proves that their clipped prefix defines a partition between the bounds and has exactly the required height and width. JointDescents.witnessLength proves the strict separation of the two orientations from the witness and prefix size inequalities. These conditional statements leave the passage from run lengths to prefix assumptions, tableau realization, Robinson–Schensted correspondence, enumeration and asymptotic estimates to the written proof.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.
