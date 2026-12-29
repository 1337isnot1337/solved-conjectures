# Pomerance–Sárközy’s fluctuation conjecture

**Proved.** Proves the density-one refinement and the quarter-power Gaussian law for the count associated with n plus its distinct prime factors.

**Lean status:** full. The actual count has square-root little-o error on one set of natural density one. This proves the named conjecture and complements the quarter-root Gaussian law. The separate second-moment asymptotic remains written. The process and rare-deviation supplements have partial Lean proofs. [Lean source](../../lean/Conjectures/PomeranceSarkozyDensityOneSet.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#pomerancesarkozydensityoneset)

- [Complete proof](PROOF.md)
- [Joint Gaussian and mesoscopic Brownian limits](PROCESS.md)
- [Rare square-root deviations and their rate](DEVIATIONS.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #480](https://github.com/1337isnot1337/solved-conjectures/issues/480)
- [Lean scope for the quarter-root law and square-root probability limit](FORMALIZATION.md#headline-arithmetic-limits)

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/pomerance-sarkozy-fluctuations/goal.lean) · [@vincentmele](https://prove2.me/submissions/27802e93-a97f-485b-bd1b-5f0427e0d191) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/pomerance-sarkozy-fluctuations.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#prime-factors)

The centered count on the fourth-root scale converges in distribution to a Gaussian with variance $`1/\sqrt{\pi}`$. The density-one refinement and second moment are separate statements. The submission ports the [project’s Lean proof](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b/results/pomerance-sarkozy-fluctuations).
