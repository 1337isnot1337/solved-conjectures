# Steinerberger’s greedy-energy Fourier conjecture

**Related work.** [Antoine Lavault](https://hexagonmath.org/2612.04727v1) gives the same sharp limsup $`1/(6\log 2)`$ for every singleton start and tie-breaking rule. That paper is dated 20 December. The argument here dates to 24 November.

**Disproved.** The original logarithmic Fourier bound fails for an actual infinite sequence satisfying the greedy rule. The existing written proof also gives exact dyadic Fourier magnitudes for every singleton initialization and tie-breaking rule, with a sharp logarithm-squared limsup constant.

**Lean verification: complete for the original conjecture.** The four Lean modules construct the classical base-two van der Corput sequence, prove its greedy admissibility at every index, and show that its actual truncated weighted absolute Fourier sum exceeds every constant multiple of the logarithm arbitrarily far out. The sharp constant and the all-initialization and all-tie-breaking supplements are not in these modules. A [separate Lean proof](#external-lean-proof-of-a-mission-statement) gives the exact Fourier magnitude at every positive frequency for every first point and tie-breaking rule. The [28 December submission](#prove2me-verification-on-28-december-2026) extends that formula to the sharp constant for all these sequences.

- [Complete written proof](PROOF.md)
- [Source and original independent audit](AUDIT.md)
- [Lean scope and statement correspondence](FORMALIZATION.md)
- [Independent Lean review](LEAN_REVIEW.md)
- [Lean endpoint](../../lean/Conjectures/SteinerbergerGreedy.lean)
- [Publication verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/steinerberger-greedy-fourier/verification/receipt.json)
- [Original frozen lane evidence](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/steinerberger-greedy-fourier/verification/lane/receipt.json)
- [Discovery issue #436](https://github.com/1337isnot1337/solved-conjectures/issues/436)
- [Repository-wide verification and deployment follow-up #563](https://github.com/1337isnot1337/solved-conjectures/issues/563)

The formalization follows the recorded repository argument, credits Steinerberger as proposer and Pausinger and Kritzinger for the prior dyadic sequence results, and makes no new priority claim. Scoped proof checks, aggregate repository checks, hosted workflows, and public-site deployment are recorded separately.

## External Lean proof of a mission statement

[Exact Fourier magnitude for every positive frequency](../../integrations/prove2me/missions/steinerberger-greedy-fourier/exact-frequency.lean) · [Lean proof](../../integrations/mission-proofs/exact_frequency.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every greedy sequence, whatever its first point and tie-breaking, and every positive frequency $`\ell`$ with dyadic valuation $`k`$, the modulus of the Fourier sum over the first $`n`$ points equals $`2^{k+1}`$ times the distance from $`n/2^{k+1}`$ to the nearest integer. The sharp limsup constant $`1/(6\log 2)`$, the mission goal, is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/steinerberger-greedy-fourier/goal.lean) · [@garyholm](https://prove2.me/submissions/001f107f-8ff3-4f75-929a-2e4a3c2b99ed) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/steinerberger-greedy-fourier.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#greedy-fourier-sum)

For every greedy sequence the limsup of the weighted Fourier sum divided by $`(\log n)^2`$ is $`1/(6\log 2)`$. The argument uses Jaaaayden’s [exact frequency formula](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/exact_frequency.lean) and estimates the dyadic sums.
