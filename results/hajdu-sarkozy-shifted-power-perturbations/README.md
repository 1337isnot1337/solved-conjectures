# Hajdu–Sárközy’s shifted-power perturbation conjecture

**Proved, including the square case.** For every exponent at least two, changing a vanishing proportion of shifted-power values cannot turn the set into a nontrivial product set. The argument allows any fixed nonzero shift and remains valid after any finite modification.

**Lean verification is complete for the original conjecture and the general nonzero-shift symmetric-difference theorem.** The eleven-module proof includes all exponents at least two, actual real-threshold counts, arbitrary nontrivial positive-integer factor sets, every finite modification, and the original zero-root convention. The written proof’s stronger added-error/retained-limsup supplement remains unformalized.

A determinant forbids four-cycles in thin multiplicative intervals. Summing the resulting edge bounds over all intervals avoids losing a logarithmic factor.

- [Complete proof](PROOF.md)
- [Independent audit and priority scope](AUDIT.md)
- [Exact Lean scope and reproduction](FORMALIZATION.md)
- [Independent Lean statement and proof review](LEAN_REVIEW.md)
- [Lean endpoint](../../lean/Conjectures/HajduSarkozy.lean)
- [Publication verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-power-perturbations/verification/receipt.json)
- [Original frozen lane receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-power-perturbations/verification/lane/receipt.json)
- [Discovery issue #416](https://github.com/1337isnot1337/solved-conjectures/issues/416)

## Prove2Me submissions

- [Sparse perturbations of all nonzero shifted powers](../../integrations/prove2me/missions/hajdu-sarkozy-shifted-power-perturbations/goal.lean) · [Lean port](../../integrations/mission-proofs/live/hajdu-sarkozy-shifted-power-perturbations.lean) · [@vincentmele](https://prove2.me/theorems/b5f489f4-f2d5-5914-bede-57067af6deed?view=graph) · 2026-12-20. Port of [Solved Conjectures at 63769c62](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
