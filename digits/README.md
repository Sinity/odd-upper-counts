# Two cyclotomic factors of the fourteenth descent set polynomial

> This paper is now part of [*How often is a descent statistic odd?*](../descent-parity/), Theorem 1.2 and Sections 2 and 5. The files here stay as they were, and the Lean files here belong to both papers.

Sinity · Research preprint · 28 December 2026

[Paper](digits.pdf) · [LaTeX source](digits.tex) · [Lean computation](Fourteen.lean)

[Ehrenborg and Fox](https://arxiv.org/pdf/1408.6858#page=24) reported two unexplained factors at length 14. For ordinary permutation lengths with three ones in binary we prove that the factor Φ₄ occurs precisely at 14·2ʰ. The factor Φ₂₈ occurs at every one of these lengths as well. We give further sufficient odd multiples of the index four and a prime-power law for the signed descent statistic. No general multiplicity claim.

## Reproduction

Run from this directory with Python 3.10 or later and Lean v4.37.1.

```sh
sha256sum -c SHA256SUMS
python3 -B check.py
python3 -B independent.py
lean Fourteen.lean
```

The first Python program uses signed multinomials and a subset transform. It checks the eight complex means, the joint residue law modulo 28 at lengths 14, 28, 56, 112 and the block recurrence in 24570 small cases. The second program checks every histogram entry using the last-cut recurrence.

The file Fourteen.lean uses only Std. The theorem Fourteen.uniform checks the base-2048 encoding of the signed mod-four histogram on the ten active cuts at length fourteen. Each digit equals 256. The file expands the triangular recurrence with coefficients equal to the negatives of the binomials modulo four. To regenerate this file use `python3 -B build.py` in a fresh directory with a copy of build.py. The translation from permutations to the recurrence, the seven other rows, and the general theorem are outside Lean.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.

A second supplement, [Cuts.lean](Cuts.lean), uses mathlib at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Run `lake env lean -j1 /absolute/path/to/Cuts.lean` inside that project. ActiveCuts.ignore proves that two solutions of the last-cut recurrence over a commutative ring agree at length n if their masks agree wherever the length-n binomial coefficient is nonzero in the ring. Set entry zero of each mask to zero for the usual recurrence. ActiveCuts.fourteen specializes this to omitting positions 3, 7 and 11 modulo four. Both reports use only propext, Classical.choice and Quot.sound.

[Evaluation.lean](Evaluation.lean) and [Histogram.lean](Histogram.lean) extend the verification described in the paper. ActiveCuts.solves constructs a solution. ActiveCuts.from_mask proves that its value at 14 agrees with the ten-bit calculation for any solution with the prescribed active entries and zero at entry zero. Fourteen.recurrence_histogram counts exactly 256 of the 1,024 indices for each residue, even if the ignored entries depend on the index. It derives the four counts from the packed sum by bounding each count by 1,024, below the radix 2,048. This counts indices of recurrence inputs. The permutation interpretation remains a written proof.

For all four modules run `lake env bash /absolute/path/to/digits/check.sh` from the pinned project. This rebuilds the local modules in a temporary directory, prints the statements and checks the axiom reports.
