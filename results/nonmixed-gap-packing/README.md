# Natalchenko–Sagdeev packing with two nonmixed gaps

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

Natalchenko–Sagdeev’s main packing conjecture for arbitrary gap counts. The same formula gives the circle parameter in their Section 4 question.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/nonmixed-gap-packing/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

The complete three-case formula for positive coprime steps and arbitrary positive gap counts is formalized. It proves both the supremum of packing densities and the actual real circle maximum, with periodic attainment and literal tile semantics. Common-divisor normalization is proved. The full stated result passed source compilation, axiom audit, and independent kernel replay. See [the checked Lean scope](LEAN.md) and [the status report](../../docs/lean-status.md).

## Prove2Me submissions

- [Both packing and circle densities for all gap lengths](../../integrations/prove2me/missions/nonmixed-gap-packing/goal.lean) · [@vincentmele](https://prove2.me/submissions/11946c68-d09e-4e07-b283-88a798226bce) · 2026-12-23 · [Lean proof](../../integrations/mission-proofs/live/nonmixed-gap-packing.lean)

  For every pair of positive integer gap lengths and every pair of positive gap counts, the supremum of upper densities of sets avoiding the nonmixed tile differences and the circle-rotation supremum both equal the three-case formula after dividing the lengths by their gcd. OpenAI Codex and Cinna Davis proved the all-count formula for Natalchenko and Sagdeev’s problem. @vincentmele ported the repository’s Lean proof and linked one-sided prefix densities and circle distances to its interval counts and periodic constructions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/6c095083d6c17eff3797f798cbfe35d0ea98c1f6/lean/Conjectures/NonmixedGapGeneral.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
