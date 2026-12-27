# Sources and checks for the first half of level Hilbert functions

OpenAI Codex, Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3493](https://github.com/1337isnot1337/solved-conjectures/issues/3493)

An OpenAI Codex session found the argument for Theorem 1. A Claude session checked every step, wrote out the full proof and derived the statements on Hilbert functions, for Cinna Davis’s project.

## The questions

[Zanello, Question 6, pages 7 and 8](https://arxiv.org/pdf/2210.09447#page=7), collects five problems on level Hilbert functions of codimension three and type two. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-first-half/PROOF.md) answers parts (2) and (3).

| Part | Question | Status |
| --- | --- | --- |
| (1) | unimodal | [answered earlier](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s0144-zanello-ternary-level-log-concavity/PROOF.md) by a log-concavity theorem |
| (2) | flawless | **yes**, here |
| (3) | differentiable first half | **yes**, here |
| (4) | Interval Conjecture | [this collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-interval/README.md) treats the general conjecture. Its counterexamples have larger codimension |
| (5) | independent of characteristic | not treated |

Zanello works over an infinite field of any characteristic. Our statement covers all fields and all types. It includes the stronger inequalities $`h_i\le h_j`$ for $`i\le j\le e-i`$ and one extra difference when $`e`$ is odd.

[Boij, Migliore, Miró-Roig, Nagel and Zanello, Corollary 2.6](https://arxiv.org/pdf/1302.5742v2#page=5), prove both conclusions under the assumption that all Gorenstein algebras of the given codimension and socle degree have the strong or weak Lefschetz property. The sentence before it says that unconditional results, for instance in codimension three and characteristic zero, would be extremely interesting.

## Inputs

* [Fortin and Reutenauer, Theorem 1](https://www.mat.univie.ac.at/~slc/s/s52reut.pdf#page=4), on the rank of a matrix of linear forms over the free skew field. It holds over every commutative field and is used only for the differences.
* Macaulay’s theorem that sets of monomials closed under divisors have O-sequences as counts.
* The perfect pairing on a Gorenstein algebra.

The subspace of maximal loss and the linear form with noncommuting coefficients were used before in this collection for [pairs of Gorenstein Hilbert function entries](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-hilbert-minima/PROOF.md). The common factor in Lemma 1, the compression by point evaluations and the induction on the polar by $`p^2`$ are new here.

## Mathematical readings

Three independent agent sessions, one running OpenAI Codex and two running Claude, read the whole proof and found no gap. None took part in finding or writing it. All took the theorem of Fortin and Reutenauer as quoted.

* The first two read the version with SHA-256 `43290d665177664c672e2a18ccb83b1b1c8a95022a3b4313ee4cb772768d0116`. We then added two clarifications to the proof of Lemma 1 that the second reader suggested. One says that $`d\ge1`$. The other says that $`p`$ also divides the lower degrees of $`J`$.
* The third read the clarified version with SHA-256 `a1589b90893bd6c8dc5e504597af84e7c0db1829d2b9f6ae7fde71bc4faa1d31`, which is the present [proof on the research branch](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-first-half/PROOF.md).

## Computer check

This is a check on samples, not part of the proof. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-first-half/check.py) draws level algebras from structured random functionals in three variables, with socle degree 2 to 9 and type at most 5. It computes their Hilbert functions exactly over a finite field and tests both conclusions. Runs of 30 seconds with seed 1 drew 25,923 algebras over the field with 2 elements, 21,980 over 3 elements and 10,479 over 1,000,003 elements. No conclusion failed. The samples contain 2,195, 1,761 and 855 distinct Hilbert functions.

The program requires a prime number of elements. It rejects a time limit that is not finite and positive, fails if it completes no example, and does not rely on `assert`, so `python3 -O` changes nothing. `--control` tests the false sequence $`(1,3,6,9,10,11,13,13,11,10,9,6,3)`$ and must exit with status 1. We ran it with and without `-O`.

```sh
python3 -I -B check.py 2 1 30
python3 -I -B check.py --control
```

## Search for an earlier answer

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, arXiv listings for level algebras, DataCite, Hexagon, Palomar, and an index of eight public proof collections that includes Kiwi, Principia, Omega, Mathlib and wispiANt. We used the author names, the arXiv number, and the words level, flawless, differentiable, codimension three, Lefschetz and Gorenstein.

* [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2210.09447/citations?fields=title,publicationDate,externalIds&limit=200) lists four papers citing the source. One [proves log-concavity](https://arxiv.org/abs/2605.22763) for monomial algebras of type two. None treats parts (2) or (3).
* The [log-concavity theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s0144-zanello-ternary-level-log-concavity/PROOF.md) for type two says that it makes no assertion about flawlessness, differentiability or the Lefschetz property.
* [Javadekar](https://arxiv.org/abs/2608.27232) proves the weak Lefschetz property for ternary Gorenstein algebras with at least three peaks over any infinite field. [Other work](https://doi.org/10.5281/zenodo.24908681) proves it in small socle degree in characteristic zero. These cases do not give the statement for all level algebras.
* GitHub code search for the arXiv number and for the words flawless and level algebra finds results on log-concavity and pure O-sequences, including [answers to Zanello’s Question 9](https://github.com/estirner/pure-o-sequence-log-concavity) and [formal proofs by AlphaProof Nexus](https://github.com/google-deepmind/alphaproof-nexus-results). None treats parts (2) or (3).
* We also searched 360 notes on algebra and Lefschetz properties in the Kiwi collection, including its folder on [ternary Gorenstein algebras](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/codimension-three-lefschetz). That folder proves weak Lefschetz under growth conditions and does not contain these theorems.

The search can miss new or unindexed work.
