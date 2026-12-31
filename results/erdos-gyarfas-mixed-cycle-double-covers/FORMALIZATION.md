# Lean formalization

[`CubicCoverWeight.lean`](../../lean/Conjectures/CubicCoverWeight.lean) checks the counting argument of the [fractional cover proof](PROOF.md): the bound `27n/65`, **assuming** the structure which the written proof derives from the absence of cycles of length 4, 8 and 16. That derivation is not formalized, so this is partial. The Erdős–Gyárfás conjecture remains open.

## Definitions

`Cover G c w` is a fractional cycle double cover of a cubic graph `G`. Each member is an edge set with two or no edges at every vertex, and the weights of the members through each edge add up to two. Connectedness of the members is not needed.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `CubicCoverWeight.through_eq` | The members through a vertex have total weight three. |
| `CubicCoverWeight.turn_eq` | The members through a vertex which avoid a given edge there have total weight one. |
| `CubicCoverWeight.weight_bound` | If members of positive weight have length five, six or at least nine, and those of length at most six which share a vertex are equal, the total weight is at most `27n/65`. |
| `CubicCoverWeight.euler_bound` | With `χ = F - n/2`, the same hypotheses give `11 n ≤ -130 χ`. |

The proof of the bound includes the parity argument for members of length nine.

## Not formalized

- The mixed triangle blow-up, the lifting of skeleton cycles, and the proof that avoiding lengths 4, 8 and 16 gives the two hypotheses of `weight_bound`.
- The random even subgraph cover, the surface corollaries, the claw-free surface theorem, the turn-core criteria and the other supplements.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research` for this bound. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the four theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3953) with Claude.
