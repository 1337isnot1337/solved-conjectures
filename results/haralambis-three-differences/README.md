# Haralambis’s three-difference conjecture

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

For every triple of positive integer differences, the extremal density equals the circle rotation bound. One pair sum is a period of an optimal set.

**Extension to groups.** [Aditya Reddy Pullagurla’s 11 December preprint](https://zenodo.org/records/25078174/files/motzkin-three-differences-compact-abelian.pdf#page=1) treats at most three differences in a compact abelian group when the differences generate an infinite subgroup. He [describes how he adapts the integer proof](https://zenodo.org/records/25078174/files/motzkin-three-differences-compact-abelian.pdf#page=3) to $`\mathbb Z\times H`$ with $`H`$ finite. For three differences he gives an example where equality fails in a finite cyclic group.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/haralambis-three-differences/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Complete Lean formalization. `Haralambis.three_difference_theorem` proves the exact density and attainment by a periodic set whose period is a pair sum, for every positive integer triple. Common-divisor normalization and arbitrary competing sets are included. The explicit set `{n : n % 7 ∈ {0,1,4}}` attains density `3/7` for `{2,5,9}`. See [the checked proof](LEAN.md) and [the status report](../../docs/lean-status.md).

## Prove2Me submissions

- [Exact all-triple density and pair-sum periodic attainment](../../integrations/prove2me/missions/haralambis-three-differences/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_13/hex_77/Sol_Prove2MeThreeDifferences_exact_density.lean) · [@ichxorya](https://prove2.me/submissions/24baec11-3085-4fae-93f1-0c04ed54dcd6) · 2026-12-17. Reuses Lean code from this repository. @ichxorya ported the repository’s Lean formalization and added compatibility lemmas and the ThreeBridge translation to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HaralambisTheorem.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
