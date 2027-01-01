# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3949) with Claude Sonnet 5.6.

**Status: partial.** [`VizingProjections.lean`](../../lean/Conjectures/VizingProjections.lean) checks the representative-cross argument in the [written proof](PROOF.md). Vizing’s conjecture remains open.

## Definitions

`Dom G D` says that `D` dominates `G`, and `domNum G` is the least size of such a set. `Quotient G' G A` says that `A` is onto and sends every edge to an edge or to one vertex. `cross A B a b D` keeps the pairs of `D` lying on the cross of the representatives `a`, `b`. `□` is Mathlib's Cartesian product of graphs.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `VizingProjections.dom_cross` | For weak quotient maps and a dominating set `D` in `G′ □ H′`, choose one representative in each fibre of each map. The image of the resulting cross dominates `G □ H`. It need not contain every vertex. |
| `VizingProjections.average_bound` | For finite graphs, let `s` and `t` be positive lower bounds for the respective fibre sizes. Then `γ(G □ H) · s t ≤ (s + t − 1) · γ(G′ □ H′)`. |
| `VizingProjections.vizing_of_two_thirds` | Assume `γ(G′) ≤ γ(G)`, `γ(H′) ≤ γ(H)`, fibre sizes at least 2 and 3 respectively, and `2 γ(G) γ(H) ≤ 3 γ(G □ H)`. Then `γ(G′) γ(H′) ≤ γ(G′ □ H′)`. |

The final implication assumes the two-thirds inequality for the quotient graphs. Aliabadi and Krop prove this inequality in Theorem 1.3 of their preprint, cited in the written proof. The Lean proof uses it as a hypothesis.

## Not formalized on this branch

- The [one-sided saturation theorem](ONE-SIDED-SATURATION.md). Clear1nsight's [`Saturation.lean`](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/vizing-conjecture/Saturation.lean) on the `research` branch formalizes it, so it is not repeated here.
- The averaging over different quotients, the occupied-cell and binary signed refinements and the twin corollary.
- The neighbourhood-block, multifactor and rook theorems.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, `research/vizing-conjecture/`, and Mathlib at the pinned revision. The only related code found is the saturation work named above, which does not contain the statements in this module. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the three theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
