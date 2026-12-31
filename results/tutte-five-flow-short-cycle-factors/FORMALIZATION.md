# Lean formalization

[`PentagonHalfFlows.lean`](../../lean/Conjectures/PentagonHalfFlows.lean) checks the pentagon criterion of the [written proof](PROOF.md): a compatible half-flow pair exists exactly when the quotient multigraph is bipartite. It is partial, and Tutte's 5-flow conjecture remains open.

## Model

A `Stub C` is a pentagon `c : C` with a position in `Fin 5`, in cyclic order. The complementary matching is an involution `m` on stubs. `HalfFlow m` holds the matching flow `b`, antisymmetric with values of absolute value 2 or 3, and the pentagon-edge flow `y`, of absolute value at most 3, with conservation at every vertex. The 2-flow is one unit round every pentagon, so it does not appear as a field. `QuotientBipartite m` is a two-colouring of the pentagons in which every matching edge joins the two colours.

The involution is not assumed to have no fixed points. A fixed stub makes both sides of the criterion false.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `PentagonHalfFlows.halfFlow_iff` | For an involution `m`, `HalfFlow m` is inhabited exactly when `QuotientBipartite m` holds. |
| `PentagonHalfFlows.circular_five_flow` | The values of `5 α + β` are conserved on pentagon edges and have absolute value from 2 to 8. |
| `PentagonHalfFlows.bipartite_of_halfFlow` | The forward direction, without assuming that `m` is an involution. |
| `PentagonHalfFlows.halfFlow_of_bipartite` | The converse, using Hall's theorem twice to take two matching edges at every pentagon. |

## Not formalized

- The passage from a circular 5-flow to an integer nowhere-zero 5-flow.
- The hexagon criterion, the Hall slot test, the smoothing and routing results and the thresholds.
- The obstruction for an integral half-flow pair.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for half-flow pairs and this pentagon criterion. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the four theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3947) with Claude.
