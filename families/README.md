# Fair coins for families with odd upper counts

Sinity · Research preprint · 28 December 2026

[Paper](families.pdf) · [LaTeX source](families.tex) · [Lean supplement](Coins.lean)

The [Meyerowitz experiment](https://mathoverflow.net/questions/420184/families-of-sets-with-parity-conditions) visits sets from the top down, skipping the top. An independent fair coin decides membership at each site with an even number of previously chosen strict supersets. The availability count and the family size have a joint normal limit. The resulting sampling law has total variation distance tending to one from uniform on feasible families. The proof uses [the two-reading bound, Lemma 3](https://github.com/Sinity/odd-upper-counts/blob/b673836b2325e20e612220b0e13f6ea94d1cd634/descents/odd-descent-sets.tex) and [the earlier count theorem](https://github.com/Sinity/odd-upper-counts/blob/b673836b2325e20e612220b0e13f6ea94d1cd634/Solution.lean#L5798).

Run `sha256sum -c SHA256SUMS` and `python3 -B check.py` with Python 3.10 or later. This checks exact multiplicities by enumerating coin inputs and feasible families through four labels and descent counts through eight letters.

With Lean v4.37.1 run `lean Coins.lean`. It imports only Std. FairCoins.multiplicity sums over all raw coin strings of the target length for an arbitrary availability rule on previously accepted bits, stored most recent first. Each feasible target has two to the power of the unused count preimages. Each infeasible target has none. FairCoins.boundary checks a two-step rule with unequal multiplicities. Specializing to subsets, the moment comparison, Gaussian limit and total variation argument are written mathematics.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.
