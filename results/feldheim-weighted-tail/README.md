# Feldheim–Feldheim’s weighted tail conjecture

**Proved.** For two independent, nonnegative random variables of unbounded support and any strictly positive weights summing to one, the weighted-mean tail divided by the joint-tails probability has infinite limsup. This holds for different laws, including laws with atoms.

Assuming the ratio is bounded makes the sum of the two log-tails approximately convex. Over windows with arbitrarily large increases in that sum, a common affine approximation forces the ratio to grow without bound.

Complete Lean verification of original Conjecture 1 covers every positive weight below one and arbitrary distinct laws, including atoms. The [formalization](FORMALIZATION.md), [independent review](LEAN_REVIEW.md), and [verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/feldheim-weighted-tail/verification/receipt.json) record the actual compact-support condition, probability events and infinite limsup. The norm and finite-threshold supplements remain unformalized.

- [Lean proof of the original conjecture](../../lean/Conjectures/FeldheimWeightedTail.lean)
- [Formalization scope and source modules](FORMALIZATION.md)
- [Independent statement and proof review](LEAN_REVIEW.md)
- [Complete analytic proof, including the multivariate consequence](PROOF.md)
- [Explicit finite-threshold theorem for nonatomic laws](FINITE-THRESHOLD.md)
- [Source scope and independent audit](AUDIT.md)
- [Discovery issue #401](https://github.com/1337isnot1337/solved-conjectures/issues/401)

## Prove2Me submissions

- [An arbitrarily large simultaneous weighted-tail ratio](../../integrations/prove2me/missions/feldheim-weighted-tail/goal.lean) · [Lean port](../../integrations/mission-proofs/live/feldheim-weighted-tail.lean) · [@vincentmele](https://prove2.me/submissions/a04ae271-f638-4c5b-9495-1a999d27fa60) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FeldheimWeightedTail.lean).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
