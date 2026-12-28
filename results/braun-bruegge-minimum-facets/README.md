# Braun–Bruegge’s minimum facet conjecture

**Proved.** The global minimum has a unique balanced complete bipartite minimizer. A stronger sharp bound holds at each fixed maximum matching size.

**Another proof of the minimum.** [Mori, Mori and Ohsugi, Theorem 1.1](https://arxiv.org/pdf/2612.21463v1#page=2), give the same lower bound and equality characterization for every connected graph on at least two vertices. Their restrictions on blocks apply to the upper bound. This [December preprint](https://arxiv.org/abs/2612.21463v1) goes beyond the earlier special cases cited in the proof. The [November argument here](https://github.com/1337isnot1337/solved-conjectures/blob/716b4bac8ad32e3a03e0238e1600d9b90587b1dd/results/braun-bruegge-minimum-facets/PROOF.md) also gives a bound at each fixed maximum matching size.

- [Complete proof](PROOF.md)
- [Lean formalization of both global minimum clauses](FORMALIZATION.md)
- [Sharp bound with prescribed matching number](FIXED-MATCHING.md)
- [Exact independent enumeration checker](check.py)
- [Exhaustive independent order-six check](check_exhaustive.cpp)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #484](https://github.com/1337isnot1337/solved-conjectures/issues/484)

## Prove2Me submissions

- [Both lower bounds and the unique graph attaining equality](../../integrations/prove2me/missions/braun-bruegge-minimum-facets/goal.lean) · [Lean port](../../integrations/mission-proofs/live/braun-bruegge-minimum-facets.lean) · [@vincentmele](https://prove2.me/submissions/7873bb4b-01cd-4362-a4b5-a9a7ae8ca456) · 2026-12-20. Mori, Mori and Ohsugi previously proved the bipartite case and uniqueness. @vincentmele ported the repository’s general Lean proof and added BraunMinBridge. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/BraunBrueggeMinimum.lean)

- [Bound and equality at the exact maximum matching size](../../integrations/prove2me/missions/braun-bruegge-fixed-matching-facets/goal.lean) · [@vincentmele](https://prove2.me/submissions/544f9ba5-b0cd-4caf-8744-2e831b7c9c38) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/braun-bruegge-fixed-matching-facets.lean)

  For every connected simple graph on n ≥ 3 vertices with matching number m, the symmetric edge polytope has at least 2^(n−m) + 2^m − 2 facets, with equality precisely for the complete bipartite graph with parts of sizes m and n−m. Jaaaayden contributed the Lean proof of the fixed-matching refinement using Claude Opus 5.6. @vincentmele added the Prove2Me wrapper. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/7db2b1c7dffd510737e2a6d4b198e8c6266adc78/integrations/mission-proofs/sharp_matching_bound.lean) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/braun-bruegge-minimum-facets/FIXED-MATCHING.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of the mission goal

[Sharp facet bound at a fixed matching number and its equality case](../../integrations/prove2me/missions/braun-bruegge-fixed-matching-facets/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_matching_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This mission concerns the fixed-matching refinement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
