# Zanello’s Interval Conjecture for level algebras

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

**Disproof.** [Zanello’s Interval Conjecture, Conjecture 1.1(i)](https://arxiv.org/pdf/0705.0806#page=3), says that if two level Hilbert functions differ in a single entry, every integer between the two values also occurs there. It is false. Over every field
```math
 (1,15,16,12,2)\quad\text{and}\quad(1,15,18,12,2)
```
are level Hilbert functions and $`(1,15,17,12,2)`$ is not.

An algebra with the last vector would be given by two quartic forms. The entries $`15`$ and $`12`$ force the first derivatives of the two quartics to share a six-dimensional space of cubics in three variables. If the derivatives of these cubics span $`s`$ quadrics, the middle entry lies between $`3s`$ and $`2s+6`$. As $`s\le6`$, it is $`18`$ or at most $`16`$.

## Where the conjecture holds

The socle degree of a level algebra is the degree of its last nonzero entry. Restricted to one socle degree at a time, the conjecture has the following answer in characteristic zero.

| Socle degree | Interval Conjecture | Proof |
| --- | --- | --- |
| at most $`3`$ | true | [Cubic theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/CUBIC.md) |
| $`4`$ | false, with gaps of any length | [First counterexamples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/PROOF.md), [longer gaps](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/GAPS.md) |
| each $`e\ge5`$ | false, with gaps of any length | [All higher degrees](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/SOCLE.md) |

The three negative results hold over every field. The [quartic gap theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/GAPS.md) finds a family in which the middle entry takes exactly three values, two of them adjacent and the third as far away as desired. Zanello proved the conjecture in socle degree two and for [part of socle degree three](https://arxiv.org/pdf/0705.0806#page=11). His [2022 paper on log-concavity](https://arxiv.org/pdf/2210.09447#page=8) still says that both parts of the conjecture “have so far resisted all attempts of a proof (or a counterexample)”.

## Related questions

* The [Gorenstein Interval Conjecture](https://arxiv.org/pdf/0705.0806#page=3), part (ii) of the same statement, varies two symmetric entries of a Hilbert function of type one. These examples have type at least two and do not address it.
* The corresponding property for pure O-sequences, which are the level Hilbert functions of monomial algebras, was already known to fail. The [first example](https://www.matteovarbaro.com/hvectorsmatroids.pdf#page=6) is not a counterexample here, because [its missing vector is level](https://arxiv.org/pdf/1204.5247#page=8).
* [Work of Iarrobino](https://arxiv.org/pdf/math/0412361#page=7), [Zanello](https://arxiv.org/pdf/math/0411228#page=12) and [others](https://github.com/ascendnoosphere/Stuff/blob/f8bd392a4bd99d0fc15418303176c80aa6d9dd51/Dec20/ContractionRanks.tex) describes the possible next-to-last entries when the earlier ones may vary. Here all other entries are fixed.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3759) with Claude Opus 5.6.

**Lean status:** full. Every theorem of the four written proofs is [formalized in Lean](FORMALIZATION.md). There has been no external refereeing. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/AUDIT.md) records the independent internal reviews and the search for earlier work.

A [short program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/check_level_gaps.py) builds the forms, contracts them by all monomials and confirms the Hilbert functions that occur, through socle degree six. It needs Python 3.10 or later. The proofs exclude the missing values without computation.

```sh
python3 -I -B -O results/zanello-level-interval/check_level_gaps.py
```
