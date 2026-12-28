# Odd descent classes in Lean

Sinity · Formalization and review assisted by OpenAI Codex agents.

[Stanley’s question](https://mathoverflow.net/questions/419698) asks how many **exact** descent sets occur an odd number of times among permutations of length n. The [Left to Solve formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-419698.lean) credited to Genbox and Claude Code (claude-sonnet-5-5) uses the alphabet starting at zero. Its displayed theorem asks only for six values. Here the recurrence holds for every natural n.

## Computing the answer

For each subset S of the positive positions below n, compute b(i) in the field of two elements in increasing order.

    b(i) = 1 + ∑ binom(i,j) b(j)    over j in S with 1 ≤ j < i.

An empty sum gives b(0) = b(1) = 1. Count the masks with b(n) = 1. In Stanley.lean, Stanley.answer implements this rule without listing permutations. Stanley.recurrence and Stanley.LTS.recurrence prove it for both alphabets. The proof splits the permutation at the last requested descent and sorts the suffix. At that boundary the two possible cases give the class with and the class without that descent. Addition modulo two cancels the latter.

## Counting directly

Stanley.LTS.scalar computes f(n) as H(n−1, row(n)), where row(m) has entries binom(m,i) modulo two. For a binary coefficient function A use only its first m positive positions. Start at H(0,A) = 1.

    H(m,A) = 2 H(m−1,A)                                   if A(m) = 0
           = H(m−1,A) + 2^(m−1) − H(m−1,A + row(m))       if A(m) = 1.

Addition of coefficient functions is pointwise modulo two. H_count proves that H counts masks S for which 1 + ∑ over i in S of A(i)b(i) equals one. In the second branch, selecting m cancels the constant term, so one counts the complement for the updated coefficients. No polynomial running time is claimed.

## Finite reduction

Write k for the number of set bits of n, and P for the proper nonempty subsets of the k bit positions. StanleyBits.lts_parity counts chains modulo two on the vertices whose bit sums belong to S. The empty chain counts once. The hypothesis S ⊆ [1,n−1] matters because a permutation cannot have a descent outside this interval. At n = 2 and S = {2}, raw beta is zero while the clipped count is one.

StanleyBits.lts_exact_cut gives the following integer identity at every natural rank r. Subtraction in exponents is truncated at zero.

    2^(n−1) − 2 f(n) = 2^(n−1−|P|) cutValue(k,r).

For each selection outside rank r, the parity depends affinely on the free rank bits. A nonzero coefficient cancels the signed sum. Otherwise every assignment contributes the same sign, positive for even parity. The factor counting assignments on that rank is included in cutValue. Empty ranks are permitted. This calculation is noncomputable in Lean. The executable recurrence above is separate.

StanleyBits.lts_scale gives f(n) = 2^(n−m) f(m) whenever 1 ≤ m ≤ n and the binary weights agree. The reduction and chain model have precedents in [Chebikin et al., Theorem 2.1](https://arxiv.org/abs/0705.2451v2) and [Ehrenborg and Fox, Theorem 3.2](https://arxiv.org/abs/1408.6858v2). No estimate of the surviving fraction or asymptotic result is formalized here.

## Reproduce

Use Bash, Git, GNU coreutils and Lean via elan. From this directory prepare the pinned project once, then run the check.

    lake update
    lake exe cache get
    lake env bash check.sh

An existing Lake project with Lean 4.37.1 and mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf can instead run the last command with an absolute path to check.sh. The script compiles one file in a temporary directory, imports that fresh module, prints the five main statements and checks each named theorem’s axiom report. It removes the temporary directory on exit.

The definitions descSet, beta and f from statements/mo-419698.lean in lefttosolve2/open-math-agents are adapted from OMA.S_mo_419698 into Stanley.LTS with Finset opened. See LICENSE-upstream for the Apache 2.0 license on that material. The proofs here replace the upstream placeholder with all-length results.
