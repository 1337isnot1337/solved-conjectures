# Lean formalization

[`VizingProjections.lean`](../../lean/Conjectures/VizingProjections.lean) checks the representative-cross argument of the [written proof](PROOF.md). It is partial, and Vizing's conjecture remains open.

## Definitions

`Dom G D` says that `D` dominates `G`, and `domNum G` is the least size of such a set. `Quotient G' G A` says that `A` is onto and sends every edge to an edge or to one vertex. `cross A B a b D` keeps the pairs of `D` lying on the cross of the representatives `a`, `b`. `□` is Mathlib's Cartesian product of graphs.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `VizingProjections.dom_cross` | For any representatives, the image of the cross dominates `G □ H`. |
| `VizingProjections.average_bound` | If the fibres have at least `s` and `t` vertices, then `γ(G □ H) · s t ≤ (s + t − 1) · γ(G' □ H')`. |
| `VizingProjections.vizing_of_two_thirds` | If both quotients preserve `γ`, the fibres have at least 2 and 3 vertices, and `2 γ(G) γ(H) ≤ 3 γ(G □ H)`, then `γ(G') γ(H') ≤ γ(G' □ H')`. |

The two-thirds inequality is the published theorem of Aliabadi and Krop. It is a hypothesis here and is not proved in Lean.

## Not formalized on this branch

- The [one-sided saturation theorem](ONE-SIDED-SATURATION.md). Clear1nsight's [`Saturation.lean`](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/vizing-conjecture/Saturation.lean) on the `research` branch formalizes it, so it is not repeated here.
- The averaging over different quotients, the occupied-cell and binary signed refinements and the twin corollary.
- The neighbourhood-block, multifactor and rook theorems.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, `research/vizing-conjecture/`, and Mathlib at the pinned revision. The only related code found is the saturation work named above, which does not contain the statements in this module. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the three theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3949) with Claude.
