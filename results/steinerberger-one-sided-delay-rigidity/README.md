# Steinerberger’s one-sided delay rigidity conjecture

**Prior work.** The conjecture already fails by [Carlos Garzón and José Madrid, *On the frequency function of periodic quasianalytic and non-quasianalytic functions*, arXiv:2610.24953](https://arxiv.org/abs/2610.24953), posted 18 October 2026. Their Theorem 1.6(2) gives a smooth, periodic, mean-zero, non-sinusoidal function whose frequency function takes only the values 0 and q. Mean zero forces the value q at every negative point, and Steinerberger's own §3.1 derivation, rescaled by q, turns that function into a counterexample to this conjecture. They do not mention the delay statement. This page records a later and explicit counterexample, dated 27 November 2026, together with the exact classification of possible least periods. It is unranked and is not counted as a new resolution.

**Status.** The written disproof passed independent internal review.

**Lean status:** full. Prove2Me verified the least-period classification. [@Alegonca](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/GOALS-20261226.md#L415) gives smooth counterexamples for every positive $`T`$ with nonintegral reciprocal. For $`1/T`$ integral, [@vincentmele](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/SIDE-PROOFS.md#L27) proves that every $`C^1`$ solution with period $`T`$ and a negative value is constant.

A mean-zero, sign-changing, smooth periodic function can satisfy the shifted differential identity at every negative point without being sinusoidal. Such examples exist for every least positive period T with 1/T nonintegral, and there is an exact elementary obstruction at the remaining periods.

[Proof](PROOF.md) · [Source and scope audit](AUDIT.md) · [Independent review](REVIEW.md) · [Coordination issue #1092](https://github.com/1337isnot1337/solved-conjectures/issues/1092)

This does not contradict the theorem for the globally imposed periodic delay equation. The separate conjecture about finitely many maximizing radii is not addressed here; Garzón and Madrid disproved it for smooth periodic functions in non-quasianalytic classes and proved it in quasianalytic ones.

## External Lean proof of the mission goal

[Smooth counterexamples at every nonresonant period](../../integrations/prove2me/missions/steinerberger-one-sided-delay-rigidity/goal.lean) · [Lean proof](../../integrations/mission-proofs/all_nonresonant_periods.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The obstruction at resonant periods is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Smooth counterexamples at every nonresonant period](../../integrations/prove2me/missions/steinerberger-one-sided-delay-rigidity/goal.lean) · [@Alegonca](https://prove2.me/submissions/522c33d2-5107-48a8-8a2e-67b5da4485ad) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/steinerberger-one-sided-delay-rigidity.lean)

  For every T > 0 with 1/T nonintegral, the one-sided delay equation has a smooth sign-changing, mean-zero, nonsinusoidal solution of least period T with exactly two simple zeros per period. Carlos Garzón and José Madrid’s earlier work implies a counterexample. OpenAI Codex and Cinna Davis gave the explicit period classification. @Alegonca credits Claude Fable 5.2 with the Lean proof and explanation. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/46d13bcd6f776fa187a8d996de991eaf708a6bf3/results/steinerberger-one-sided-delay-rigidity/PROOF.md) · [Earlier result](https://arxiv.org/abs/2610.24953) · [Separate mission proof](https://github.com/1337isnot1337/solved-conjectures/blob/444220c5cb046163abfc14c0af471a73c600c1fa/integrations/mission-proofs/all_nonresonant_periods.lean)

**Supporting statements**

- [A resonant-period solution with a negative point is constant](../../integrations/prove2me/missions/steinerberger-one-sided-delay-rigidity/resonant-obstruction.lean) · [@vincentmele](https://prove2.me/submissions/b3621b00-e83a-4cf8-b839-d671b68b37a9) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/steinerberger-one-sided-delay-rigidity/resonant-obstruction.lean)

  For every positive period T with integer reciprocal, any real C¹ T-periodic function satisfying Steinerberger’s shifted differential identity wherever it is negative is constant if it takes a negative value. @vincentmele supplied a new Mathlib formalization of the resonant obstruction from the written argument curated by OpenAI Codex and Cinna Davis. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/results/steinerberger-one-sided-delay-rigidity/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
