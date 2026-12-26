# Liu–Zhu packing and Natalchenko–Sagdeev covering

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

Sharp densities for every symmetric four-point set of integers. For odd coprime steps the proof determines the longest interval that can be covered exactly once.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/symmetric-four-point-density/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

The complete theorem for every translated symmetric four-point integer set, both periodic constructions, literal translate semantics, and the sharp local interval lengths are formalized. Common-divisor normalization is proved. The full stated result passed source compilation, axiom audit, and independent kernel replay. See [the checked Lean scope](LEAN.md) and [the status report](../../docs/lean-status.md).

## Prove2Me submissions

- [Sharp formulas for both densities and every coprime pair](../../integrations/prove2me/missions/symmetric-four-point-density/goal.lean) · [Lean port](../../integrations/mission-proofs/live/symmetric-four-point-density.lean) · [@vincentmele](https://prove2.me/submissions/5d65ff8d-21f4-4c14-aedd-9ac322b70dac) · 2026-12-20. @vincentmele ported the repository’s Lean proof and extended its symmetric-window arguments to the mission’s one-sided prefix densities. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/SymmetricFourPointResult.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
