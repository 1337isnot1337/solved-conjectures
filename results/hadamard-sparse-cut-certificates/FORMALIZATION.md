# Lean formalization

[`HadamardCuts.lean`](../../lean/Conjectures/HadamardCuts.lean) checks the completion theorem, the one-extra-cut theorem and the two main steps of the four-row repair in [Sections 1 and 2 of the written proof](PROOF.md). It is partial, and the Hadamard conjecture remains open.

## Definitions

`A` is the partial Hadamard matrix with its normalized all-ones row removed. `residual A` is `nI - HᵀH`, and `Certificate A d w s` says that the cuts of the sign vectors `s`, with positive weights `w`, add up to the residual distance `(d - Q)/2`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `HadamardCuts.exact_completion` | A certificate with at most `d` cuts has exactly `d` cuts, all balanced and of weight one, orthogonal to each other and to the rows of `A`. |
| `HadamardCuts.certificate_of_completion` | A completion by `d` sign rows is a certificate with unit weights. |
| `HadamardCuts.one_extra_cut` | A certificate with at most `d + 1` cuts and total weight `d + 1` has exactly `d + 1` cuts of weight one, which with the rows of `A` form a Hadamard matrix. |
| `HadamardCuts.ones_expansion` | In that case the all-ones row is a combination of the new rows. |
| `HadamardCuts.short_expansion` | If the all-ones row is a combination of four orthogonal sign rows, one coefficient has absolute value one and the rest vanish, or all four have absolute value one half. |
| `HadamardCuts.turn_spec` | Four sign rows with sum equal to twice the all-ones row are rotated to sign rows, one of them all-ones, with the same column Gram matrix. |

The cuts are not assumed to be nontrivial. The exact completion is proved by a rank count and does not use the eigenvalues of `Q`.

## Not formalized

- The assembly of the last two statements into a completion which retains the all-ones row, including the sign changes of the four rows, and expansions on fewer than four available rows.
- The minimum number of residual column types and uniform types with extra classes (Sections 3 and 4), and the padding obstruction.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research` for cut certificates and completions of partial Hadamard matrices. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the six theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3951) with Claude.
