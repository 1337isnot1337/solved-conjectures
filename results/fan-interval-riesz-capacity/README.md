# Fan’s interval Riesz capacity-ratio conjecture

**Lean status:** complete. Lean proves the sharp interval capacity ratio throughout the one-dimensional range −1 < r < s < 1, with the equality conditions and the logarithmic case. [Prove2Me](https://prove2.me/submissions/c103f082-104b-45f2-97c9-82a13bf17d8d).

**Proved.** Proves the full negative-exponent conjecture and the nontrivial one-dimensional Clark–Laugesen range, with equality conditions.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #421](https://github.com/1337isnot1337/solved-conjectures/issues/421)

## External Lean proof of the mission goal

[The full one-dimensional range and both equality cases](../../integrations/prove2me/missions/fan-interval-riesz-capacity/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_ratio.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [The full one-dimensional range and both equality cases](../../integrations/prove2me/missions/fan-interval-riesz-capacity/goal.lean) · [@vincentmele](https://prove2.me/submissions/c103f082-104b-45f2-97c9-82a13bf17d8d) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/fan-interval-riesz-capacity.lean)

  For −1 < r < s < 1 and compact K in ℝ with C_s(K) > 0, the power-mean capacity ratio C_r(K)/C_s(K) is maximized exactly by nondegenerate closed intervals, allowing a remainder of zero inner C_s-capacity when s ≤ 0. Jaaaayden used Claude Opus 5.6 in an automated harness to formalize the interval bound and equality cases from OpenAI Codex and Cinna Davis. @vincentmele ported that proof to Prove2Me. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/sharp_ratio.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
