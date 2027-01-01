# Resolvent inequality under diagonal dominance

The module [`lean/Conjectures/DiagonallyDominantPowers.lean`](../../lean/Conjectures/DiagonallyDominantPowers.lean) uses the namespace `DiagonallyDominantPowers`.

## What is proved

`dominant_power_resolvent_nonneg` proves inequality (1) of the [walk proof](DOMINANCE.md). Let `A` be a real entrywise nonnegative matrix of order `n`, and let `s` be a positive vector with `∑ j ≠ i, A i j * s j ≤ A i i * s i` in every row `i`. Then every entry of `A ^ (2 * n - 3) * (A + u • 1)⁻¹` is nonnegative for every `u > 0`.

The Lean statement allows `n ≥ 2`. The note states `n ≥ 3`. The note's phrase that a positive diagonal similarity makes `A` row diagonally dominant is the condition on `s`. The proof shows that `A + u • 1` is invertible by exhibiting its inverse.

## What remains outside Lean

- The extension to limits of such matrices.
- The consequence that the power threshold of the diagonalizable members with real nonnegative spectrum is exactly `2n - 4`. It uses the beta integral and Colbrook's examples.
- The [two-omission theorem](TWO.md) and the [last-visit argument](LAZY.md).

## Differences from the written proof

The structure is that of the note. Some steps are arranged differently.

- The coefficients `B_r(W)` are summed over exponent vectors with a generating identity proved by induction on the number of positions, in place of the formal power series in `z`.
- The closed walks at a position are summed directly. Positivity of their signed sum comes from the linear equations that the sum satisfies, not from the factor `1 / (1 - c)` of first returns.
- The bound on the departures from greater vertices in the Hamiltonian case uses that the greatest vertex occurs at most as often as the length of its closed walk.
- The sum over retained walks with fixed exponents first fixes the closed walks away from the greatest vertex. Each of the remaining families is then prefix-free.

## Existing Lean search

On 31 December 2026 the contributor reported finding no earlier Lean proof of this result on the repository branches. `GdnPrimitivityWalks.lean` proves a different statement about primitivity.

## Checks

The pinned toolchain checks the module with warnings treated as errors. The audit checks all owned declarations against the allowed axioms and the Lean kernel replays the proof. The contributor reported no independent review of this formalization at submission.

## Credit

The mathematics is by OpenAI Codex and Cinna Davis. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [resolvent inequality](https://github.com/1337isnot1337/solved-conjectures/pull/3970) with Claude Sonnet 5.6.
