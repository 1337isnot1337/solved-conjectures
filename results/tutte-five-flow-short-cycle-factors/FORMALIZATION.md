# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3947) with Claude Sonnet 5.6.

**Status: partial.** [`PentagonHalfFlows.lean`](../../lean/Conjectures/PentagonHalfFlows.lean) checks the pentagon criterion in the [written proof](PROOF.md). A compatible half-flow pair exists exactly when the quotient multigraph is bipartite. Tutte’s 5-flow conjecture remains open.

## Model

For a finite collection `C` of pentagons, a `Stub C` is a pentagon and a position in `Fin 5`, in cyclic order. An involution `m` on the stubs describes the complementary matching. The proposition `QuotientBipartite m` asks for two colours on the pentagons, with different colours at the ends of every matching edge.

The unit flow `α` goes around each pentagon and vanishes on the matching. A `HalfFlow m` gives the second flow `β`. Its value `b` on a matching edge changes sign at the other end and has magnitude 2 or 3. Its value `y` on a pentagon edge has magnitude at most 3. At each stub the outgoing matching value plus the change in pentagon value is zero.

The involution is not assumed to have no fixed points. A fixed stub makes both sides of the criterion false.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `PentagonHalfFlows.halfFlow_iff` | For an involution `m`, `HalfFlow m` is inhabited exactly when `QuotientBipartite m` holds. |
| `PentagonHalfFlows.circular_five_flow` | The scaled flow `5 α + β` conserves flow at each stub. Both `5 + y` on pentagon edges and `b` on matching edges have magnitude between 2 and 8. |
| `PentagonHalfFlows.bipartite_of_halfFlow` | A half-flow gives a two-colouring even without finiteness or the assumption that `m` is an involution. |
| `PentagonHalfFlows.halfFlow_of_bipartite` | For a finite collection and an involution, two applications of Hall’s theorem select two matching edges at each pentagon and give a half-flow. |

## Not formalized

- The passage from a circular 5-flow to an integer nowhere-zero 5-flow.
- The hexagon criterion, the Hall slot test, the smoothing and routing results and the thresholds.
- The obstruction for an integral half-flow pair.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for half-flow pairs and this pentagon criterion. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the four theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
