# Ferroni–Higashitani’s first-three interior Ehrhart question

**Answered yes.** There is an explicit family of lattice polytopes with the integer decomposition property whose first three interior lattice-point counts fail log-concavity. This answers Question 5.12(a), which remains distinct from the previously settled unrestricted-index part (b).

The construction refines a lattice in six cosets, preserving integer decomposition and moving the relevant interior counts to explicit box sums. It yields a 170-dimensional witness and arbitrarily large failure ratios.

- [Complete proof](PROOF.md)
- [Lean formalization](FORMALIZATION.md)
- [Independent audit](AUDIT.md)
- [Exact count checker](verify.py)
- [Discovery issue #409](https://github.com/1337isnot1337/solved-conjectures/issues/409)

## Prove2Me submissions

- [A literal 170-dimensional IDP lattice polytope counterexample](../../integrations/prove2me/missions/ferroni-higashitani-early-interior-ehrhart/goal.lean) · [Lean port](../../integrations/mission-proofs/live/ferroni-higashitani-early-interior-ehrhart.lean) · [@vincentmele](https://prove2.me/theorems/b1132664-cce2-518a-8edc-e70cd97047ea?view=graph) · 2026-12-20. Port of [Solved Conjectures at 63769c62](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b). Ferroni supplied the Cayley-box construction.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[The failure ratio is arbitrarily large](../../integrations/prove2me/missions/ferroni-higashitani-early-interior-ehrhart/unbounded-ratio.lean) · [Lean proof](../../integrations/mission-proofs/unbounded_ratio.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every $`R>0`$ there is a full-dimensional lattice polytope with the integer decomposition property whose interior counts $`I_k`$ at dilations one, two and three satisfy $`I_2>0`$ and $`I_1I_3/I_2^2>R`$. The dimension is not fixed, so the 170-dimensional mission goal is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
