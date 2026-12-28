# Defant–Engen–Miller’s Lassalle refinement conjecture

Every nontrivial row of the first-value refinement of the Lassalle sequence is strictly log-concave.

**Lean status:** full. The stack-sorting counts agree with the coefficient recurrence. The uniform estimate and the checked finite ranges prove the original log-concavity conjecture and strict inequality at every interior index. [Lean source](../../lean/Conjectures/LassalleComplete.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#lassallecomplete)

**External Lean proof.** [pmaster’s formal proof](https://github.com/lefttosolve2/open-math-agents/pull/143556) adapts Davis’s analytic and finite-row framework. It supplies a Bessel-free proof and a combinatorial bridge, proves the strict quotient inequality and deduces the weak form of Conjecture 7.1. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md). [Statement](../../integrations/mission-proofs/open-math-agents/OMAStatements/S_arxiv_1809_01340.lean) · [Lean proof](../../integrations/mission-proofs/open-math-agents/OMAProofs/P_arxiv_1809_01340.lean) · [Sources and checks](../../integrations/mission-proofs/OTHER-SOURCES.md#open-math-agents)

**Later argument.** [Theorem 3 of the preprint posted by Yufeng Liu](https://hexagonmath.org/pdf/2612.08349v1#page=2) credits the [November proof](https://github.com/1337isnot1337/solved-conjectures/commit/5a1dfa69fe4d965524c78cbf00bfd2739d8df972). It states ordinary log-concavity and avoids interval estimates and a separate finite range. The [verification section](https://hexagonmath.org/pdf/2612.08349v1#page=6) reports formalizing the part of that argument after Lemma 6.

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #466](https://github.com/1337isnot1337/solved-conjectures/issues/466)
- [Exact enclosure verifier](interval_check.py)
- [Lean proof of the conjecture and strict interior inequalities](FORMALIZATION.md)

## Prove2Me submissions

- [Strict inequality at every internal index](../../integrations/prove2me/missions/defant-engen-miller-lassalle/goal.lean) · [Lean port](../../integrations/mission-proofs/live/defant-engen-miller-lassalle.lean) · [@vincentmele](https://prove2.me/submissions/8de62445-23f9-4bd8-958b-1d7e77a34279) · 2026-12-20. Port of [Peter Master’s Lean proof](https://github.com/lefttosolve2/open-math-agents/tree/877c640827020ac2be7e5a82dc6b8b94bed32ec8) (@pmaster), with the statement by @pyaf and a new bridge to the mission. The argument builds on this project’s framework.
- [Strict inequality at every internal index](../../integrations/prove2me/missions/defant-engen-miller-lassalle/goal.lean) · [Lean proof](../../integrations/mission-proofs/live/defant-engen-miller-lassalle-reduction.lean) · [@quietlantern-001](https://prove2.me/submissions/f76572df-d138-45de-b76c-c5225a1e20d0) · 2026-12-20. Reduction to two [supporting lemmas](../../integrations/mission-proofs/SUPPORT.md#lassalle-refinement) proved by @vincentmele. The live graph now marks this submission as a proof.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
