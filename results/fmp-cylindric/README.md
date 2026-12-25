# Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture

**Scope-dependent resolution.** Refutes the relaxed-seam, unpinned reading of Conjecture 7.9 and proves positivity for standard periodic partition boundaries.

- [Complete proof](PROOF.md)
- [Lean verification of both relaxed-seam unpinned counterexamples](FORMALIZATION.md) (standard-boundary positivity is not formalized)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #460](https://github.com/1337isnot1337/solved-conjectures/issues/460)
- [Exact counting and diagnostic checker](check.py)

## External Lean proof of a mission statement

[The acyclic 13-cell example has linear coefficient −1/17160](../../integrations/prove2me/missions/fmp-cylindric/relaxed-seam-counterexample.lean) · [Lean proof](../../integrations/mission-proofs/relaxed_seam_counterexample.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the 13-cell relaxed-seam counterexample described in the Lean verification notes, with outer partition $`(9,9,8,6,2)`$, inner partition $`(7,7,6,1,0)`$ and period shift 6: its filling counts are the values of a rational polynomial whose coefficient at degree one is $`-1/17160`$. The shared module `FMPCylindric.lean` already proves for this shape that no polynomial with nonnegative coefficients gives its filling counts (`no_nonnegative_source_count_polynomial`), through a difference functional of the counts equal to $`-1/17160`$. Positivity for standard periodic boundaries, the mission goal, and the family of larger counterexamples are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
