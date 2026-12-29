# Hajdu–Sárközy’s shifted-power perturbation conjecture

**Proved, including the square case.** For every exponent at least two, changing a vanishing proportion of shifted-power values cannot turn the set into a nontrivial product set. The argument allows any fixed nonzero shift and remains valid after any finite modification.

**Subsequent generalization.** [Boyang Hu and Chi Hoi Yip, Theorem 1.3](https://arxiv.org/html/2612.34858v1#S1.Thmtheorem3), include exponent two and allow both finitely many nonzero shifts of the same power and a finite union of nontrivial product sets. A single shift and one product set give the assertion here. Finite changes preserve the error bound. [Yip’s earlier single-shift theorem](https://doi.org/10.1007/s00493-025-00193-9) started at exponent three.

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

- [Sparse perturbations of all nonzero shifted powers](../../integrations/prove2me/missions/hajdu-sarkozy-shifted-power-perturbations/goal.lean) · [Lean port](../../integrations/mission-proofs/live/hajdu-sarkozy-shifted-power-perturbations.lean) · [@vincentmele](https://prove2.me/submissions/7f6d9169-a714-408d-b688-579bfb99ad8a) · 2026-12-20. Cinna Davis recorded the proof, building on Hajdu–Sárközy, Gyarmati and C. H. Yip. @vincentmele ported the repository’s Lean development and translated the sparsity and total-primitivity hypotheses. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/HajduSarkozy.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
