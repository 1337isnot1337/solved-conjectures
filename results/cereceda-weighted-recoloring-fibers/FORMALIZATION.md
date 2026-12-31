# Lean formalization

[`RecoloringFibers.lean`](../../lean/Conjectures/RecoloringFibers.lean) checks the distance and normalization arguments of the [written proof](PROOF.md). It is partial, and it does not settle Cereceda's conjecture.

## Definitions

`Path G price σ τ d` is a sequence of single-vertex recolourings from `σ` to `τ` through proper colourings whose prices add up to `d`. A move may assign the colour a vertex already has. It is still paid for, so with nonnegative prices such moves do not change which distances are reachable. `Fibered G Q π` says that `π` has nonempty fibres and that edges of `G` cross only along edges of `Q`, so the fibres are independent. A `Section` chooses one vertex in every fibre carrying every edge of `Q`, and `Balanced` is a distribution on sections with the marginals `c(x) / w_i`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `RecoloringFibers.Fibered.distance_eq` | With a balanced distribution, the lifts of two colourings of `Q` are within cost `d` in `G` exactly when the colourings are within cost `d` in the weighted template. |
| `RecoloringFibers.Fibered.balanced_of_complete` | Complete joins along the edges of `Q`, with positive prices, give a balanced distribution. |
| `RecoloringFibers.Fibered.dominated_path` | With a dominated representative in each fibre, a template path between the representatives' colours gives a path of `G` at the extra cost of two normalization passes. |
| `RecoloringFibers.Fibered.dominated_bound` | If every template colouring can be turned into any other while recolouring each vertex at most `L` times, then `G` has distances at most `n L + 2 (n − m)`. |
| `RecoloringFibers.Merges.normalize` | After any sequence of dominated identifications, every proper colouring can be made constant on the blocks at cost at most the total price of the losing blocks. |
| `RecoloringFibers.Merges.bound` | If the weighted quotient on the final blocks has diameter at most `d`, then `G` has distances at most `2 A + d`. |
| `RecoloringFibers.Merges.unit_cost` | With unit prices, `2 A ≤ k (k + 1)` where `k = n − m`. |

## Not formalized

- The individual move bound `L = 2m` for chordal and chordal bipartite templates, a published theorem of Bonamy, Johnson, Lignos, Patel and Paulusma. `dominated_bound` takes such a bound as a hypothesis, so the quadratic bounds for these classes are conditional on it.
- The forest and tree-decomposition criteria for balance and the NP-completeness of recognizing it.
- The cyclic example showing that edge marginals are not enough.
- The [chordal substitution theorem](CHORDAL-SUBSTITUTION.md).

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for recolouring and reconfiguration. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the seven theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3939) with Claude.
