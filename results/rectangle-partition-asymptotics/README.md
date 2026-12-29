# Rectangle partition asymptotics when both sides grow

**Related work.** [Gajdzica, Visser, Zakarczemny and Żmija](https://arxiv.org/abs/2611.37813), submitted 27 November, also study rectangle asymptotics for fixed power growth and higher-dimensional box regimes. The 18 November estimate here is uniform for all widths $`w\ge h`$ as $`h`$ grows.

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

This answers the part of Gajdzica–Zakarczemny’s Remark 5.9 where the shorter side grows. The ratio of the logarithm of the tiling count to the explicit expression in the proof tends to one as `h → ∞`, uniformly for `w ≥ h`. Gajdzica and Zakarczemny treated the fixed-height regime separately in Theorem 1.1 of their follow-up paper. [Remark 5.9](https://arxiv.org/html/2608.08762#S5.Thmthm9) · [Fixed-height theorem](https://arxiv.org/html/2608.22955#S1.Thmthm1).

**When does the fixed-height formula still work?** For height $h$ and width $w$, [loning’s 1 December result](https://github.com/the-omega-institute/trureturing/issues/37103#issuecomment-7300801534) gives a sharp condition for that formula to approximate the count itself with ratio tending to one. It requires $`h^7 H_h=o(w)`$, where $`H_h`$ is the harmonic number of order $`h`$. [Scott Schubr’s seventh edition](https://zenodo.org/records/25644846/files/sharp_height_threshold_rectangle_partition_asymptotic_ed7.pdf#page=1) credits this criterion and adds a relative error bound. The November result above compares logarithms and allows every $`w\ge h`$ as $h$ grows.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/rectangle-partition-asymptotics/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Complete Lean verification of the uniform logarithmic asymptotic for every `w ≥ h` as `h → ∞`, counting integer-sided blocks at arbitrary real positions and identifying rotations and arrangements of the same multiset. Equivalently, the count is the exponential of the explicit leading term times a factor tending to one **in the exponent**. The real-to-grid bridge, cumulative partition estimate, packing reservations, and exact leading constant are proved internally. [Exact theorem](LEAN.md) · [Verification receipt](lean-verification-receipt.json) · [Status report](../../docs/lean-status.md).

## Prove2Me submissions

- [The count has the sharp leading constant uniformly in width](../../integrations/prove2me/missions/rectangle-partition-asymptotics/goal.lean) · [Lean port](../../integrations/mission-proofs/live/rectangle-partition-asymptotics.lean) · [@vincentmele](https://prove2.me/submissions/e3027466-a80b-4296-89de-10f1647d263f) · 2026-12-20. @vincentmele ported the repository’s Lean proof and reconciled the rectangle-count and asymptotic-scale definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/RectangleAsymptotic.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
