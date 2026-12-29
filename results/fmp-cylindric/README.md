# Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture

**Related work.** [Tomás Correia](https://www.tomdco.com/research/width2-shifted-cylindric-order-positivity) also distinguishes the relaxed seam condition from the standard periodic one. The counterexamples here concern the relaxed condition. Positivity for the standard condition is a separate conclusion.

**Lean status:** full. The two proofs cover order polynomials for acyclic shapes under the standard and relaxed boundary conventions.

**Scope-dependent resolution.** Refutes the relaxed-seam, unpinned reading of Conjecture 7.9 and proves positivity for standard periodic partition boundaries.

- [Complete proof](PROOF.md)
- [Lean verification of both relaxed-seam unpinned counterexamples](FORMALIZATION.md)
- [External Lean proof of standard-boundary positivity](#external-lean-proof-of-the-mission-goal), outside the module above. Its statement does not include the counterexamples or the consequences for order polytopes
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #460](https://github.com/1337isnot1337/solved-conjectures/issues/460)
- [Exact counting and diagnostic checker](check.py)

## External Lean proof of a mission statement

[The acyclic 13-cell example has linear coefficient −1/17160](../../integrations/prove2me/missions/fmp-cylindric/relaxed-seam-counterexample.lean) · [Lean proof](../../integrations/mission-proofs/relaxed_seam_counterexample.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the 13-cell relaxed-seam counterexample described in the Lean verification notes, with outer partition $`(9,9,8,6,2)`$, inner partition $`(7,7,6,1,0)`$ and period shift 6: its filling counts are the values of a rational polynomial whose coefficient at degree one is $`-1/17160`$. The shared module `FMPCylindric.lean` already proves for this shape that no polynomial with nonnegative coefficients gives its filling counts (`no_nonnegative_source_count_polynomial`), through a difference functional of the counts equal to $`-1/17160`$. Positivity for standard periodic boundaries, the mission goal, and the family of larger counterexamples are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

The acyclic 13-cell counterexample has linear coefficient −1/17160 under the relaxed seam convention. The standard periodic-boundary theorem is separate.

**Supporting statements**

- [The acyclic 13-cell example has linear coefficient −1/17160](../../integrations/prove2me/missions/fmp-cylindric/relaxed-seam-counterexample.lean) · [@vincentmele](https://prove2.me/submissions/b7f784bc-f13c-4f84-b5a9-9b835f63b86e) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/fmp-cylindric/relaxed-seam-counterexample.lean)

  For the acyclic 13-cell example with the relaxed seam, the polynomial counting fillings for all positive integer bounds has linear coefficient −1/17160. @vincentmele ported Cinna Davis’s Lean encoding and sample counts and added the decomposition by image size, the coefficient calculation and the comparison with the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FMPCylindric.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of the mission goal

[Nonnegative order-polynomial coefficients for standard periodic boundaries](../../integrations/prove2me/missions/fmp-cylindric/goal.lean) · [Lean proof](../../integrations/mission-proofs/standard_boundaries.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves positivity for standard periodic boundaries. Let $`\mu\subseteq\lambda`$ be partitions padded to $`\ell\ge1`$ rows and $`d\ge0`$ with $`\lambda_\ell+d\ge\lambda_1`$ and $`\mu_\ell+d\ge\mu_1`$. If the row, column and unpinned wrap steps form no directed cycle, some rational polynomial with nonnegative coefficients counts, at every positive integer $`t`$, the fillings with $`t`$ ordered values that weakly decrease along each step. The shared module has only relaxed-seam counterexamples (`no_nonnegative_source_count_polynomial`, `no_nonnegative_full_column_count_polynomial`). Those and the Ehrhart, marked order polytope and integrality conclusions are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
