# Zanello’s question on unimodal level Hilbert functions

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

**Answer.** [Zanello’s Question 6](https://arxiv.org/pdf/math/0505678#page=7) asks for the largest $`t_0`$ such that every level Hilbert function of codimension three and type at most $`t_0`$ is unimodal. Over every infinite field, $`t_0=4`$.

A graded Artinian algebra is level of type $`t`$ if its socle is its last graded piece and has dimension $`t`$. Its codimension is the dimension of its degree-one piece. The Hilbert function is unimodal if it does not rise again after a fall.

| Codimension | Types forcing a unimodal Hilbert function |
| --- | --- |
| at most $`2`$ | all |
| $`3`$ | exactly $`t\le4`$ |
| $`4`$ | none with $`t\ge2`$ |
| at least $`5`$ | none |

The table holds over every infinite field, and its positive statements over every field. It leaves out only codimension four and type one, the Gorenstein case. In characteristic zero these are unimodal by a [December 2026 preprint](https://doi.org/10.5281/zenodo.25493846) of Torregrosa Jiménez, and a [result in this collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-four-si/README.md) that builds on it determines all their Hilbert functions. This note does not use either.

## What is new

[Weiss’s 2007 table](https://arxiv.org/pdf/0708.3354#page=12) of all codimensions and types has question marks at $`(3,2),(3,3),(3,4),(4,1),(4,2)`$. This note settles $`(3,3)`$ and $`(3,4)`$, which are unimodal, and $`(4,2)`$, which is not. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/PROOF.md) also covers $`(3,2)`$, which was [already known](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/s0144-zanello-ternary-level-log-concavity/PROOF.md), and extends the known non-unimodal cases to all infinite fields.

The first example of codimension four and type two has socle degree $`39`$ and Hilbert function
```math
(1,4,9,\ldots,361,400,438,437,437,438,392,345,\ldots,15,7,2).
```

## Why four

Suppose the Hilbert function in codimension three falls and later rises, the rise starting in degree $`i`$. Let $`m`$ be the distance from $`i`$ to the socle degree. The fall produces an element killed by all linear forms through a general point of the plane. Evaluating on it splits the functionals of degree $`i`$ into two parts. One has dimension at least $`\binom{m+2}2`$ and the other more than three times that. The $`t`$ generators give at most $`t\binom{m+2}2`$ functionals, so $`t\ge5`$.

## Verification

**Lean status:** full. Both theorems and the answer to Question 6 are [formalized in Lean](FORMALIZATION.md). There has been no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/AUDIT.md) records the independent internal reviews and the search for earlier work.

A [short program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/check_types.py) checks the inequalities and confirms the displayed example by exact ranks modulo a prime. It needs Python 3.10 or later and no other packages.

```sh
python3 -I -B -O results/zanello-level-unimodality/check_types.py
```
