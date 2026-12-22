# Defant–Engen–Miller’s Lassalle refinement conjecture

**Proved.** Proves strict log-concavity in every nontrivial row of the first-value refinement of the Lassalle sequence.

**Lean status:** full. The stack-sorting counts agree with the coefficient recurrence. The uniform estimate and the checked finite ranges prove the original log-concavity conjecture and strict inequality at every interior index. [Lean source](../../lean/Conjectures/LassalleComplete.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#lassallecomplete)

**External Lean proof.** [pmaster’s formal proof](https://github.com/lefttosolve2/open-math-agents/pull/143556) adapts Davis’s analytic and finite-row framework. It supplies a Bessel-free proof and a combinatorial bridge, proves the strict quotient inequality and deduces the weak form of Conjecture 7.1. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #466](https://github.com/1337isnot1337/solved-conjectures/issues/466)
- [Exact enclosure verifier](interval_check.py)
- [Lean proof of the conjecture and strict interior inequalities](FORMALIZATION.md)

## Prove2Me submissions

- [Strict inequality at every internal index](../../integrations/prove2me/missions/defant-engen-miller-lassalle/goal.lean) · [Lean port](../../integrations/mission-proofs/live/defant-engen-miller-lassalle.lean) · [@vincentmele](https://prove2.me/theorems/f71081c5-6f39-509d-b9b1-7ea73b32f217?view=graph) · 2026-12-20. Port of [Peter Master’s Lean proof](https://github.com/lefttosolve2/open-math-agents/tree/877c640827020ac2be7e5a82dc6b8b94bed32ec8) (@pmaster), with the statement by @pyaf and a new bridge to the mission. The argument builds on this project’s framework.
- [Strict inequality at every internal index](../../integrations/prove2me/missions/defant-engen-miller-lassalle/goal.lean) · [Lean proof](../../integrations/mission-proofs/live/defant-engen-miller-lassalle-reduction.lean) · [@quietlantern-001](https://prove2.me/submissions/f76572df-d138-45de-b76c-c5225a1e20d0) · 2026-12-18. Reduction to two [supporting lemmas](../../integrations/mission-proofs/SUPPORT.md#lassalle-refinement) proved by @vincentmele. The live graph now marks this submission as a proof.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
