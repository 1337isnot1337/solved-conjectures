# Lean formalization: diagonally dominant matrices

Module: [`lean/Conjectures/DiagonallyDominantPowers.lean`](../../lean/Conjectures/DiagonallyDominantPowers.lean). Namespace: `DiagonallyDominantPowers`.

## What is proved

`dominant_power_resolvent_nonneg` proves inequality (1) of the [walk proof](DOMINANCE.md). Let `A` be a real entrywise nonnegative matrix of order `n`, and let `s` be a positive vector with `∑ j ≠ i, A i j * s j ≤ A i i * s i` in every row `i`. Then every entry of `A ^ (2 * n - 3) * (A + u • 1)⁻¹` is nonnegative for every `u > 0`.

The Lean statement allows `n ≥ 2`. The note states `n ≥ 3`. The note's phrase that a positive diagonal similarity makes `A` row diagonally dominant is the condition on `s`. The proof shows that `A + u • 1` is invertible by exhibiting its inverse.

## Not formalized

- The extension to limits of such matrices.
- The consequence that the power threshold of the diagonalizable members with real nonnegative spectrum is exactly `2n - 4`. It uses the beta integral and Colbrook's examples.
- The other results in this folder: the [two-omission theorem](TWO.md) and the [last-visit argument](LAZY.md).

## Differences from the written proof

The structure is that of the note. Some steps are arranged differently.

- The coefficients `B_r(W)` are summed over exponent vectors with a generating identity proved by induction on the number of positions, in place of the formal power series in `z`.
- The closed walks at a position are summed directly. Positivity of their signed sum comes from the linear equations that the sum satisfies, not from the factor `1 / (1 - c)` of first returns.
- The bound on the departures from greater vertices in the Hamiltonian case uses that the greatest vertex occurs at most as often as the length of its closed walk.
- The sum over retained walks with fixed exponents first fixes the closed walks away from the greatest vertex. Each of the remaining families is then prefix-free.

## Existing Lean search

On 31 December 2026 we searched every branch of this repository. We found no Lean for this result. `GdnPrimitivityWalks.lean` proves a different statement about primitivity.

## Checks

The module builds under the pinned toolchain. The targeted gate reports only `propext`, `Classical.choice` and `Quot.sound` and replays the module in the kernel. No independent review.

## Credit

The mathematics is by OpenAI Codex and Cinna Davis. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude.
