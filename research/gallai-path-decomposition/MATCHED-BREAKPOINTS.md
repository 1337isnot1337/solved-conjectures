# Matching cycle breakpoints across overlapping cycles

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). Suppose the private graph is an edge-disjoint union of a spanning forest $`F`$ and simple cycles $`C_i`$. A private vertex is eligible if its degree in $`F`$ is even. As in the [alternating-spoke model](ALTERNATING-SPOKES.md), a vertex is U, O or E according as its terminal degree is zero, positive odd, or positive even. Write $`q`$ for the number of U vertices and $`N`$ for the private order.

## Local reserves by Hall matching

Give each cycle a set of eligible vertices lying on that cycle. Require the allotted sets to be pairwise disjoint, but the candidate sets themselves can overlap. Either of these reservations suffices for each cycle:
- Four arbitrary eligible vertices.
- Three eligible vertices, at least one of which is dominated (O or E).

To see this, partition $`F`$ into paths by pairing forest incidences, leaving exactly one end at every odd-degree vertex. All eligible vertices are isolated in its endpoint graph. Split each cycle into two arcs at two of its allotted vertices. Each new endpoint component is an isolated parallel pair, regardless of intersections among arc interiors. Its exact alternating-spoke shortage is zero for OO or EE, one for OE, two for OU or EU, and four for UU.

Two allotted dominated vertices of the same type give cost zero. If the only two dominated vertices have different types, use them and charge their unit cost to one allotted U. If only one is dominated, choose it and one U and charge both allotted U vertices. If none is dominated, there are four U vertices and they pay the cost of two U breakpoints. The forest matching edges pay at most one per U endpoint, and no such endpoint was allotted to a cycle. Therefore the total shortage is at most $`q`$. This proves the shared rate at most $`N/2`$ and the [finite even-copy bound](ALTERNATING-SPOKES.md#two-copy-types) before shared edges are restored. It extends [the exclusive-reserve construction](PSEUDOFORESTS.md#several-cycles-attached-to-the-same-forest).

To obtain disjoint allotted sets, give each vertex $`x`$ weight $`1/m(x)`$ on each incident listed cycle, where $`m(x)`$ counts those cycles. Ignore ineligible vertices. Suppose each cycle has either total weight at least four, or total weight at least three including at least one dominated unit. In the first case give it four ordinary slots; in the second give it two ordinary slots and one dominated-only slot. Distribute the incidence weight among the slots, filling the dominated-only slot first, such that each slot receives a unit. The total distributed from a vertex is at most one. For any set of slots, its combined weight proves that its neighborhood has at least as many vertices as slots. [Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26) therefore supplies integral reservations. A maximum matching can succeed even when the uniform weights fail. The same proof accepts any nonnegative incidence weights of sum at most one at each vertex.

## A pooled shortage budget

The cycle does not actually have to pay for its own parallel pair. Let $`M_F`$ be the exact shortage on the forest endpoint matching. It counts two per U–U forest endpoint edge and one per U–E edge; all other forest edges in the endpoint graph contribute zero. Select disjoint eligible breakpoint pairs, one per cycle, and pay their total cost from $`q-M_F`$. This pooled budget suffices, since the parallel pairs and forest matching are distinct endpoint components. It can use U vertices outside every cycle or unused credit at forest endpoints.

A slot formulation can mix the local-reserve modes above with the following modes, provided their total pooled charge is at most $`q-M_F-h`$, where $`h`$ is the number of U vertices allotted to the **local-reserve modes**. Equivalently, direct accounting may use actual local costs instead of the conservative $`h`$.
- Two slots of a specified dominated type: charge zero.
- Two dominated slots: charge at most one.
- One dominated and one ordinary slot: charge at most two.
- Two ordinary slots: charge at most four.

These bounds follow from the same parallel-pair cost table. When there are no local reserves, in particular, dominated weight at least two at every cycle and $`q-M_F`$ at least the cycle count suffice. The local-reserve-only argument does not need to evaluate $`M_F`$ explicitly.

For a strict example, take $`t`$ private triangles sharing one vertex $`w`$, otherwise pairwise disjoint. On triangle $`i`$ the other vertices are $`a_i,b_i`$ of types O and E. The common vertex $`w`$ is O. Add a forest path from $`w`$ through $`t`$ new U vertices to a new O vertex. The forest endpoint graph is one O–O edge. Each triangle has only two eligible vertices, $`a_i,b_i`$, since $`w`$ is odd in the forest. Their cost is one per triangle, paid by the $`t`$ undominated vertices internal to the forest path. Thus the pooled criterion certifies the bound even though no triangle meets either local-reservation rule.

## Eulerian private graphs

For an Eulerian private graph, take a decomposition into simple cycles and no forest edges. At each nonisolated vertex $`m(x)=\deg(x)/2`$. For maximum degree $`\Delta>0`$, each incidence has weight at least $`2/\Delta`$. Thus:
- Girth at least $`2\Delta`$ suffices for arbitrary terminal neighborhoods.
- If every private vertex is dominated, girth at least $`3\Delta/2`$ suffices using three slots.
- If all private vertices are dominated with the same terminal-degree parity, two ordinary slots give cost zero. Girth at least $`\Delta`$ suffices.

These are conditions on the private side of a lift, not claims about the ordinary path number of high-girth Eulerian graphs.

No exclusive eligible vertex is needed. For instance, start with a simple 8-regular graph $`Q`$ and take a private vertex for each edge of $`Q`$. At each vertex of $`Q`$, make a cycle of length eight on its incident-edge vertices in an arbitrary cyclic order. Two listed cycles share at most one vertex so they share no edges. Every private vertex belongs to two cycles; each listed cycle has weight four. This satisfies the local-reservation test for arbitrary terminal neighborhoods.

The proof uses exact forest matching and parallel-pair shortages; it does not assert that a cycle decomposition passing these tests exists for every private graph. [Reproducible checks](verify_matched_breakpoints.py) verify disjoint reservations, endpoint budgets, simplicity and edge coverage on 900 all-overlap systems (37,762 arcs) and 80 pooled-budget witnesses.
