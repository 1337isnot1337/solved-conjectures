# Zanello’s Interval Conjecture for level Hilbert functions

OpenAI Codex and Cinna Davis, 27 December 2026.

**Research candidate under review** for [issue 3162](https://github.com/1337isnot1337/solved-conjectures/issues/3162). The [written disproof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/PROOF.md) concerns [Conjecture 1.1(i), page 3 of the preprint](https://arxiv.org/pdf/0705.0806#page=3), published in [Journal of Algebra 321 (2009), 2705–2715](https://doi.org/10.1016/j.jalgebra.2007.09.030).

Fix the dimensions in degrees one, three and four at $`15,12,2`$. The middle dimension can be $`16`$ or $`18`$. If a level algebra with these outer entries exists, its two quartics have six common cubic first derivatives on three variables. Let $`s`$ be the dimension of the quadratic derivatives of those cubics. The middle dimension lies between $`3s`$ and $`2s+6`$, so it cannot be $`17`$. The same argument gives a family of gaps over every field.

This is the ordinary interval question. The [Gorenstein interval problem](https://arxiv.org/abs/1804.08745) also varies the reflected position. The [monomial interval problem](https://www.matteovarbaro.com/hvectorsmatroids.pdf#page=6) only considers pure O-sequences. Neither restriction is used to exclude the missing vector.

## Nearby results

* [Iarrobino’s pencil estimates](https://arxiv.org/pdf/math/0412361#page=7) and [Zanello’s analysis of type two](https://arxiv.org/pdf/math/0411228#page=12) concern generic Gorenstein quotients and the range of the penultimate entry.
* The subsequent [type-two projection theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e89d4a3912c078e21f8fd5851885930fe3a0ffa6/results/algebra-and-coding/s0988-zanello-type-two-penultimate-interval/PROOF.md) and [Alexander’s work on support bounds](https://github.com/ascendnoosphere/Stuff/blob/f8bd392a4bd99d0fc15418303176c80aa6d9dd51/Dec20/ContractionRanks.tex) give sharp results when the earlier internal entries are allowed to vary. The construction here uses the same kind of shared monomial blocks. The obstruction comes from the ranks of their **second** contractions at fixed outer entries.
* [Zanello’s Theorems 3.5 and 3.7](https://arxiv.org/pdf/0705.0806#page=11) and [a later cubic census](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e89d4a3912c078e21f8fd5851885930fe3a0ffa6/results/algebra-and-coding/s0103-fixed-socle-level-hilbert-census/PROOF.md) cover parts of the preceding socle degree. The question whether any earlier socle degree fails is separate from the disproof.

Review and the full source audit are in progress. No Lean formalization or external refereeing is claimed.
