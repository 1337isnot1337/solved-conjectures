# Cycle chains in the bridge-forest gluing rule

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). The [bridge-forest lift theorem](BOUQUET-BRIDGES.md) still holds when any nontrivial private component after removing bridges is a chain of cycles. The host is connected and its shared-terminal set nonempty; terminal neighborhoods and bridge attachments are arbitrary. Single cycles, bouquets and chains may all occur in one private graph. In a chain, consecutive cycles meet in exactly one vertex, the joining vertices are distinct, and nonconsecutive cycles are disjoint.

Thus the shared rate is at most $`N/2`$, with the [finite even-copy bound](ALTERNATING-SPOKES.md#two-copy-types) before restoring shared edges. No claim is made here for the ordinary path number of a general cactus lift outside these hypotheses.

## Local paths and the budget

Use U, O and E for vertices of zero, positive odd and positive even terminal degree. Let $`F`$ be the forest of bridges. At each end of the chain, the end cycle has at least two vertices other than its cut vertex. Select one candidate at each end, preferring a vertex of odd degree in $`F`$, then a dominated vertex, then a U vertex. The two candidate sets are disjoint.

Split the end cycles from their selected vertices to their cut vertices, and every middle cycle between its two cut vertices. Concatenate one arc of each cycle along the chain; concatenate the other arcs in a second path. Each path is simple because the only intersections between cycles are consecutive cut vertices, which the path sees in their chain order. These two paths partition the chain, and the local endpoint graph is a parallel pair.

If either selected vertex has odd forest degree, the bridge splice breaks the endpoint pair. At a selected even U vertex, every candidate at its end is even and U by the selection rule. Reserve one of the other candidates to pay for this internal U if needed; that spare is not an endpoint. Both ends can reserve independently.

If neither selection has odd forest degree, the pair is intact. Its shortage is four for UU, two for one U, zero for same-parity dominated vertices, and one for an O–E pair. A selected U and one spare candidate at that end pay two units. For an O–E pair, any even U in the chain is unused as a local endpoint and can pay the unit. In its absence, if the E end has an O candidate, reselect it and obtain a zero-shortage pair. All candidates in that end cycle are even in $`F`$, because no odd candidate was selected.

## Repairing the last parity obstruction

The remaining case is an O–E pair with no even U reserve and only E candidates on the E end. Choose two such candidates $`x,y`$, and let $`v`$ be the end cycle's cut vertex. The cycle has two $`x`$–$`y`$ arcs, exactly one containing $`v`$ in its interior. Keep the other arc as one path. Split the arc containing $`v`$ there, and append its two halves to the two routes from $`v`$ to the O end. The latter routes are obtained by taking one arc in every remaining cycle, as above. This makes two more simple paths with endpoints $`x`$ and O, and $`y`$ and O. Edges are used exactly once, and there is no vertex repetition within a path since the repaired end cycle meets the remainder only at $`v`$.

The endpoint graph is now a triangle of types E,E,O. Its E count is even, so its exact shortage is zero. Its three endpoints have even forest degree and are not affected by bridge splices. Consequently every chain has a local partition meeting the bridge-forest budget rule. Combining it with the previous partitions proves the lift bound for any mixture of the stated component types.

[Reproducible checks](verify_cycle_chains.py) verify edge coverage, simplicity, the endpoint cap and the exact shortage on 6,000 fixtures (32,271 paths, 6,920 splices and 2,214 parity-triangle repairs). The unrestricted Gallai conjecture remains open.
