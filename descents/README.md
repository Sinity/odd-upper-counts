# How many descent sets are odd

[Paper (PDF)](odd-descent-sets.pdf) · [Program](descents.cc)

The descent set of a permutation of 1, …, *n* is the set of the places *i* at which the next value is smaller. For how many of the 2^(*n*−1) sets *S* is the number of permutations with descent set *S* odd? Chebikin, Ehrenborg, Pylyavskyy and Readdy ([arXiv:0705.2451](https://arxiv.org/abs/0705.2451)) showed that the proportion of these sets depends only on the number *k* of ones in the binary expansion of *n*. Richard Stanley asked for a formula or a recurrence ([MathOverflow 419698](https://mathoverflow.net/questions/419698)).

**Theorem 1.** The proportion tends to ½ as *k* → ∞. Its distance from ½ is at most 2^(−*c*·√(*N*/*k*³)) with *N* = binom(*k*, ⌊*k*/2⌋) and a constant *c* > 0.

**Theorem 2.** Two exact procedures that depend only on *k*. They reproduce the known values for *k* ≤ 6. For *k* = 7 the program gives *f*(127) = 2^65 · 1152608703138426901 sets; this value has no second check.

**These are written proofs. Nothing here is formalized in Lean.** The description by chains in Section 1 is not new; it is due to Chebikin et al. and to Ehrenborg and Fox ([arXiv:1408.6858](https://arxiv.org/abs/1408.6858)). We do not have a short formula, and we do not know whether the proportion can be exactly ½ for some *k* ≥ 4.

## The program

```sh
g++ -O3 -march=native -std=c++20 -o descents descents.cc
./descents 6 0 1        # k = 6, below one second
```

The first lines of the file explain the output and how to run *k* = 7 in parts. To build the paper, run `pdflatex odd-descent-sets.tex` twice in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the arguments. Claude (Opus 5.6, Anthropic) wrote the paper and the program and checked the proofs. No human mathematical review is claimed.

Licence: [Apache-2.0](../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../NOTICE)).
