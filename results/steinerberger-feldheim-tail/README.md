# Steinerberger’s quantitative Feldheim-tail conjecture

**Disproved in both formulations.** A nonnegative distribution with survival function `exp(−x−x²/200)` fails both proposed lower bounds at every positive threshold. Its density is strictly log-concave, and its support is unbounded.

**Lean verification:** The two original existential inequalities are fully disproved by a checked probability-law construction, actual product events, expectation, and median, uniformly over every positive threshold. The four-module strict build, all-owned axiom audit, and stock-kernel replay passed. The entry’s additional smoothing and rate results remain unformalized.

The proof compares both proposed normalizations with a single explicit, uniform upper bound. The counterexample also survives smoothing across the endpoint at zero. It does not contradict Feldheim–Feldheim’s qualitative theorem. A separate [quantile-spacing proof](LINEAR-EXISTENCE.md) shows that smaller universal constants work at some threshold; it does not identify their sharp values.

- [Complete analytic proof](PROOF.md)
- [Complete Lean disproof of both original questions](LEAN-AUDIT.md)
- [Sharp integral rate test for convex log tails](CONVEX-HAZARD-RATE.md)
- [Source scope and independent review](AUDIT.md)
- [Discovery issue #396](https://github.com/1337isnot1337/solved-conjectures/issues/396)

## Prove2Me submissions

- [Both strict violations at every positive threshold](../../integrations/prove2me/missions/steinerberger-feldheim-tail/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_0c/hex_53/Sol_Prove2MeSteinerbergerFeldheimTail_both_uniform_violations.lean) · [@mrfancypants](https://prove2.me/submissions/07877c91-5391-4f05-9b49-7719357d5a3e) · 2026-12-15

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
