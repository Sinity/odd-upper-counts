# Odd upper counts in powers of a poset

> This paper is now part of [*Counting subsets with odd upper counts*](../odd-upper-sets/), as Theorems 1.1 and 1.3. This page and the PDF stay as they were.

[Paper (PDF)](odd-upper-counts-in-powers.pdf)

Call a subset of a finite partially ordered set *odd* if each of its members has an odd number of members of the subset above it, itself included. The [first paper of this repository](../README.md) shows that the Boolean lattice of *n* elements has (3/2 + o(1))^(2^*n*) odd subsets.

**Theorem 1.** The constant 3/2 is the same for the powers *Q*^*n* of every fixed finite poset *Q* in which some two elements are comparable: there are (3/2 + o(1))^(|*Q*|^*n*) odd subsets.

**Theorem 2.** If the count above a point must be odd for the members and even for all other points, the constant does depend on *Q*: there are 2^((1/*r* + o(1))·|*Q*|^*n*) such subsets, where *r* is the least power of 2 for which the *r*-th power of the matrix of the strict order is 0 modulo 2.

**These are written proofs. Nothing in this folder is formalized in Lean.** They use three facts from the first paper. Lean has checked the main theorem of that paper.

To build the paper, run `pdflatex odd-upper-counts-in-powers.tex` twice in this folder.

## Contributions

Sinity directed the project. OpenAI Codex agents (GPT-6.3 Astra) found the arguments. Claude (Opus 5.6, Anthropic) wrote the paper and checked the proofs. No human mathematical review is claimed.

Licence: [Apache-2.0](../LICENSE); the paper is also available under CC BY 4.0 ([NOTICE](../NOTICE)).
