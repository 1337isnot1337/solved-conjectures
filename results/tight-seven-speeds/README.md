# Eight lonely runners, all equality cases

**Prior work.** The classification of tight seven-speed sets was already public in Lee Marshall's [ai-math-results](https://github.com/LeeMarshall1113/ai-math-results/tree/a43cb0b9e0b6f762118b2acb8ee62cd31bdcbc89/results/lonely-runner-tight-6-7), Theorem B2, released 29 October 2026. Cite that work for the classification. This page records a later derivation first committed on 18 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

**External Lean proof.** [Vico Bonfioli’s Lean proof](https://github.com/ElVec1o/seven-speeds-lean/blob/c4fb99b9771f118eb665124f2f054539ea760bc8/lean/LRSpectrumFull/Sext7/Final7b.lean#L23) verifies the three shapes and the converse. His [method notes](https://github.com/ElVec1o/seven-speeds-lean/blob/c4fb99b9771f118eb665124f2f054539ea760bc8/README.md#priority) credit Lee Marshall for the earlier classification and this collection for the grid and lifting argument from the eight-speed case. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

Exactly three primitive seven-speed sets attain 1/8. They are the consecutive speeds and the two examples in Goddyn and Wong’s census.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/tight-seven-speeds/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Partial formalization. The general pair-sum maximum theorem and the displayed finite examples have checked global loneliness values. The [exhaustive formalization by Bonfioli](https://github.com/ElVec1o/seven-speeds-lean/blob/c4fb99b9771f118eb665124f2f054539ea760bc8/lean/LRSpectrumFull/Sext7/Final7b.lean#L19-L28) is in a separate repository. See [the status report](../../docs/lean-status.md) for exact scope.
