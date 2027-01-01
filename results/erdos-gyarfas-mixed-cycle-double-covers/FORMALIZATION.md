# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3953) with Claude Sonnet 5.6.

**Status: partial.** [`CubicCoverWeight.lean`](../../lean/Conjectures/CubicCoverWeight.lean) checks the counting argument in the [fractional cover proof](PROOF.md). It takes two conditions on the cover as hypotheses. The written proof derives them from the absence of cycles of lengths 4, 8 and 16 in the mixed blow-up. The Erdős–Gyárfás conjecture remains open.

## Definitions

A `Cover G c w` assigns nonnegative real weights to a finite indexed family of edge sets in a finite cubic simple graph `G`. Each member has degree zero or two at every vertex. Its length is its number of edges. Members may be disconnected. For each edge of `G`, the weights of the members containing it sum to two.

Write `n` for the number of vertices of `G` and `F` for the sum of all weights. The last two statements require every positive-weight member to have length 5, 6 or at least 9. They also require any two positive-weight members of length at most 6 that meet at a vertex to have the same edge set. Distinct indices may name the same member.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `CubicCoverWeight.through_eq` | The members through a vertex have total weight three. |
| `CubicCoverWeight.turn_eq` | The members through a vertex which avoid a given edge there have total weight one. |
| `CubicCoverWeight.weight_bound` | Under both conditions, `65 F ≤ 27 n`. |
| `CubicCoverWeight.euler_bound` | Under both conditions and the identity `χ = F − n/2`, the conclusion is `11 n ≤ −130 χ`. |

The proof of the bound includes the parity argument for members of length nine.

## Not formalized

- The mixed triangle blow-up, the lifting of skeleton cycles, and the proof that avoiding lengths 4, 8 and 16 gives the two hypotheses of `weight_bound`.
- The random even subgraph cover, the surface corollaries, the claw-free surface theorem, the turn-core criteria and the other supplements.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research` for this bound. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the four theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
