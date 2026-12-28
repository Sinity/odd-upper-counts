# Euler parity of induced subcomplexes

> This paper is now part of [*How often is a descent statistic odd?*](../descent-parity/), Theorem 1.3 and Section 6. The files here stay as they were, and the Lean files here belong to both papers.

Sinity · Research preprint · 28 December 2026

[Paper](euler.pdf) · [LaTeX source](euler.tex) · [Lean supplement](Triangles.lean)

A complex balances when exactly half of its induced subcomplexes have odd Euler characteristic, counting all vertex subsets. We give a signed cover criterion, a private-vertex obstruction, two forest recursions and subdivision rules for graphs whose edges are filled out to triangles. A loose chain of triangles balances precisely at multiples of three. A loose cycle never balances. This is a partial structural answer to the question in [Ehrenborg and Fox, Section 10](https://arxiv.org/pdf/1408.6858#page=24).

Run `sha256sum -c SHA256SUMS` and `python3 -B check.py` with Python 3.10 or later. The program checks 75 labeled graphs through four vertices, direct counts on paths through seven and cycles from three to seven, five trees of facets and sample subdivisions. No external dependencies.

With Lean 4.37.1 run `lean Triangles.lean`. The file imports only Std. The local sign is the sign of a hit on a triangle times the sign of its right vertex. At every step the recursion sums both choices for the next vertex and both choices for the private vertex. The empty segment identifies the two endpoints. The path sum restores the final right vertex once and the cyclic sum identifies the endpoints. Triangles.shift proves multiplication by −8 under three additional steps and Triangles.classification proves the zero tests at all lengths. The cycle interpretation starts at three. The identification with the Euler characteristic and the other results of the paper are written arguments.

AI systems developed the arguments, code, formal proofs and text under Sinity's direction. No independent human review is claimed. Text under CC BY 4.0, code under Apache 2.0.
