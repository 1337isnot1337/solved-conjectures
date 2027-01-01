# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3951) with Claude Sonnet 5.6.

**Status: partial.** [`HadamardCuts.lean`](../../lean/Conjectures/HadamardCuts.lean) checks exact completion, one-row replacement and two steps of the four-row repair in [Sections 1 and 2 of the written proof](PROOF.md). The Hadamard conjecture remains open.

## Definitions

The written proof starts with a partial Hadamard matrix `H` of order `n`, a positive multiple of four, with `d` rows missing. One row has been normalized to all ones. Removing it leaves `A`, whose rows are balanced, meaning that each row sums to zero. The number of rows of `A` plus `1 + d` equals `n`.

In Lean, `residual A` is `Q = nI − HᵀH`. A `Certificate A d w s` represents the distance `(d − Q)/2` as a sum of cuts from sign vectors `s` with positive weights `w`. It allows a constant sign vector. The first four results below use a positive number of columns and do not require divisibility by four.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `HadamardCuts.exact_completion` | With the row count above and balanced rows of `A`, a certificate using at most `d` cuts has exactly `d`. Their weights are one, and the new rows are balanced, mutually orthogonal and orthogonal to `A`. |
| `HadamardCuts.certificate_of_completion` | Conversely, completing the normalized matrix with `d` sign rows gives a certificate of unit weights. |
| `HadamardCuts.one_extra_cut` | With the same row count, at most `d + 1` cuts and total weight `d + 1` force exactly `d + 1` unit weights. With the original sign rows of `A` the new rows form a Hadamard matrix. This can replace the all-ones row. |
| `HadamardCuts.ones_expansion` | If the rows of `A` are balanced and the certificate has unit weights and total weight `d + 1`, the new rows span the all-ones row. Each coefficient is the mean of the corresponding row. |
| `HadamardCuts.short_expansion` | For a nonempty finite set of columns, if the all-ones row is a combination of four orthogonal sign rows, one coefficient has absolute value one and the rest vanish, or all four have absolute value one half. |
| `HadamardCuts.turn_spec` | Four sign rows with sum equal to twice the all-ones row are rotated to sign rows, one of them all-ones, with the same column Gram matrix. |

The rotation identity itself needs no finiteness or nonemptiness assumption on the columns. The exact completion argument uses rank and does not need the eigenvalues of the residual matrix.

## Not formalized

- The assembly of the last two statements into a completion which retains the all-ones row, including the sign changes of the four rows, and expansions on fewer than four available rows.
- The minimum number of residual column types and uniform types with extra classes (Sections 3 and 4), and the padding obstruction.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research` for cut certificates and completions of partial Hadamard matrices. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the six theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
