# Descents in several rows, in Lean

Sinity · 29 December 2026

`Columns.lean` proves Theorem 1.4(a) of [*How often is a descent statistic odd?*](../../descent-parity/) for all numbers of rows and columns, and the rule of Theorem 7.1 for the fillings of a table. It uses core Lean 4.37.1 only, without Mathlib.

| Declaration | Content |
| --- | --- |
| `Columns.pairing` | *h* even: the rule of Theorem 7.1 sends every filling with an odd number of descents to one with an even number, and applying it again gives back the first filling |
| `Columns.flip_flip`, `Columns.flip_changes` | the two properties of the rule for any assignment of entries to columns |
| `Columns.even_rows` | *h* even: more fillings with an even than with an odd number of descents |
| `Columns.odd_rows_even_columns` | *h* odd, *N* even: equally many |
| `Columns.odd_rows_one`, `Columns.odd_rows_three` | *h* odd, *N* = 4*m* + 1 or 4*m* + 3: more even ones or more odd ones |
| `Columns.difference` | the difference is, up to sign, the number of fillings in which every entry exceeds an even number of the neighbouring entries |

A cell is a pair (row, column), numbered from zero. A filling is the list of all cells by decreasing entry. `fillings` lists all fillings once each (`mem_fillings`, `fillings_nodup`), and `evens` and `odds` count them by the parity of the number of descents.

```sh
bash check.sh       # needs lean 4.37.1 on the path
```

The check prints the axioms: `propext`, `Classical.choice` and `Quot.sound`. The identity behind the rule is due to [Celano, Sieger and Spiro](https://arxiv.org/abs/2309.07240), and an earlier formal proof of the rule for bipartite graphs was made public by [Lean4Human](https://github.com/lean4human/L4H-20261208-040635-CA0B-CelanoBipartiteDescentInvolution). This file was written independently.

AI systems developed the proof under Sinity's direction. There was no human review, and we make no claim of priority. License: [Apache 2.0](../../LICENSE).
