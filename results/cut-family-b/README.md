# CUT Family B: the Ellis–Thanatipanonda nim-sequence conjecture

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

**Prior work.** Ellis and Thanatipanonda's Conjecture 2 was already proved, by the same argument, in the Omega Institute's `trureturing` tracker, [issue 19829](https://github.com/the-omega-institute/trureturing/issues/19829), opened on 21 October 2026. Cite that proof for the conjecture. This page records a later derivation first committed on 18 November 2026, with the converse for every $`y<3x`$ and a Lean proof. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

## Result

For CUT Family B, let `x` be the least even cut and `y` the least odd cut above 1. Ellis and Thanatipanonda’s Conjecture 2 asks whether `y > 3x` implies that the nim-sequence agrees with the base game `{1,x}` at every positive pile size. The proof establishes this implication and its converse.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/cut-family-b/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Complete formalization of the threshold theorem for the recursively defined games, including arbitrary infinite cut sets. The base-game formula and all added even cuts are proved internally. The proof also gives a discrepancy by pile size `4x` when the odd-cut threshold fails. See [the checked statements](../../lean/Conjectures/CutFamilyTheorem.lean) and [verification status](../../docs/lean-status.md).

## Prove2Me submissions

- [Exact threshold and bounded counterexample below it](../../integrations/prove2me/missions/cut-family-b/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_6d/hex_fc/Sol_Prove2MeCutFamilyBSharpThreshold_sharp_threshold.lean) · [@ichxorya](https://prove2.me/submissions/38c8bca2-ef01-4961-b207-3e952788cf1f) · 2026-12-17. Reuses Lean code from this repository. @ichxorya ported Cinna Davis’s six-module Lean development and added CutBridge to translate the option and Sprague–Grundy definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CutFamilyTheorem.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
