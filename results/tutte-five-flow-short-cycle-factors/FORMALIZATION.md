# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [pentagon proof](https://github.com/1337isnot1337/solved-conjectures/pull/3947) and the [boundary and smoothing results](https://github.com/1337isnot1337/solved-conjectures/pull/3984) with Claude Sonnet 5.6.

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
- The Hall slot test for segments of lengths 2 and 5, the routing results and the thresholds.
- The converse of smoothing for witnesses that cancel in consecutive pairs.
- The obstruction for an integral half-flow pair.

## Boundary criterion, hexagons and smoothing

[`HalfFlowFactors.lean`](../../lean/Conjectures/HalfFlowFactors.lean) builds on the module above and adds further statements of the written proof. A `Factor ι` is a family of factor cycles of positive lengths `len p`, together with an involution `mate` without fixed points on their vertices. `G.Compatible` asks for matching values `b` of magnitude 2 or 3, opposite at the two ends of each matching edge, and factor values `y` of magnitude at most 3 that conserve flow. A family of values `Fits` a cycle when its total is zero and its prefix sums lie in a window of width six. `Reach` follows matching edges and the pairs of consecutive ports on even cycles.

| Theorem | Statement |
| --- | --- |
| `HalfFlowFactors.exists_cycle_flow` | Boundary values extend to a factor flow of magnitude at most 3 round one cycle exactly when they fit. |
| `HalfFlowFactors.Factor.compatible_iff` | A pair is compatible exactly when some matching values fit every factor cycle. |
| `HalfFlowFactors.Factor.compatible_iff_rule` | With every factor cycle a pentagon or hexagon, a pair is compatible exactly when some matching values obey the pentagon and hexagon rules on every cycle. |
| `HalfFlowFactors.Factor.compatible_of_smoothing` | For a finite family of pentagons and even cycles, pair consecutive ports on the even cycles. A compatible pair exists if the pentagons can be two-coloured so that each open strand joins opposite colours. Closed strands need no colouring condition. |

The ports of each even cycle are paired as positions `0,1`, `2,3` and so on. The other alternating pairing is obtained by numbering that cycle from the next vertex.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for half-flow pairs and this pentagon criterion. No formalization of it was found. The module uses Mathlib and new code only.

## Checks

The pentagon module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the four `PentagonHalfFlows` theorems above, using only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

On 1 January 2027 we repeated the search for the boundary criterion, the hexagon rule and smoothing and found no formalization of them. `scripts/verify_lean_target.py` passes on the four `HalfFlowFactors` theorems above with the same three axioms and stock-kernel replay. No independent review of these statements has been made.
