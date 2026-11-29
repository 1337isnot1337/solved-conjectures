# Cactus lifts with vertex-disjoint cycles

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583).

**Theorem.** Let the host be connected with a nonempty shared-terminal set. If its private graph $`B`$ is a cactus and its cycles are vertex-disjoint, then the shared rate is at most $`N/2`$ for arbitrary terminal neighborhoods, where $`N`$ is the private order. The [alternating-spoke construction](ALTERNATING-SPOKES.md) gives at most $`rN/2`$ paths before restoring shared edges for every even $`r\ge2(\lfloor\max_x d_x/2\rfloor+1)`$, where $`d_x`$ is the private vertex's number of terminal neighbors. If the shared edges themselves admit the Gallai bound, the entire finite lift does too.

Here a cactus has only bridge and cycle blocks. This is a statement about the lifted host, not the ordinary path number of $`B`$. Ordinary Gallai bounds for cactus graphs also follow from [the theorem for 3-degenerate graphs](https://doi.org/10.1016/j.disc.2024.114057); arbitrary attachments to the shared terminals need not preserve that hypothesis.

## Private partition

A private vertex is U, O, or E when its terminal degree is zero, odd positive, or even positive, respectively. Let $`q`$ be the number of U vertices. Delete the cycle edges of $`B`$ to obtain the forest $`F`$. Pair incident forest edges at each vertex, leaving one unpaired incidence at each vertex of odd forest degree. Tracing the pairs partitions $`F`$ into simple paths with precisely the odd-degree vertices as endpoints, each occurring once.

Process each cycle as follows, designating two breakpoint vertices and splitting the cycle at them.

- **Two or more odd forest roots.** Choose two odd roots. Join the forest endpoint at each chosen root to the same primary arc; the secondary arc stays separate.
- **Exactly one odd forest root.** Use it and another root $`y`$, preferring a dominated $`y`$. Join the forest endpoint at the odd root to the primary arc; leave the secondary arc separate.
- **No odd forest root, except for all-U triangles.** Leave both arcs separate. Choose two same-parity dominated roots when possible. Otherwise prefer two dominated roots, then one dominated root, then two U roots. The resulting isolated parallel pair pays its shortage out of this cycle's U vertices by the [even-breakpoint argument](PSEUDOFORESTS.md#private-pseudoforests).
- **All-U triangle with only even forest degrees.** Some root $`x`$ has nonzero forest degree. Otherwise the triangle is a private connected component with no terminal neighbors, contrary to connectivity of the host. Choose any pair of forest edges paired at $`x`$, which exists because its forest degree is positive and even. For another triangle vertex $`y`$, split the triangle into two $`x`$–$`y`$ arcs. Break the forest pair at $`x`$ and splice its two ends into the two arcs at $`x`$, one to each. Neither arc is joined at $`y`$. This operation can be performed on several cuts of the same path.

All splices are legal simultaneously. Contract all the vertex-disjoint cycles of the cactus; all remaining edges are distinct nonloop edges of a forest. A concatenation of arcs and forest segments projects, after ignoring stationary steps, to a trail in this forest, because no original forest edge is reused. A nonempty trail in a forest is a simple path and cannot be closed. It visits each contracted cycle at most once; each corresponding stationary stretch in the original concatenation uses at most one simple arc. Indeed no two cycle arcs can join directly, since the cycles are vertex-disjoint and the splice rules always join a forest end to an arc. Thus the concatenation is simple. A piece with no forest edges is a single arc. This proves exact edge coverage by simple paths.

## Endpoint graph and charges

First ignore the triangles in the last case and set aside the separate arcs. After the odd-root splices, all remaining paths have pairwise distinct endpoints: a chosen odd endpoint was consumed, a newly used even endpoint occurs at most once, and other original endpoints remain distinct. Put back the secondary arcs from cycles with odd breakpoints. Their odd endpoints are new to the endpoint graph, so each reinsertion is an isolated edge or attaches a new leaf at the selected even breakpoint. Hence the endpoint components remain paths. The even-only cycle arcs give isolated parallel pairs.

The operation on an all-U even triangle splits an existing path internally into two and gives both parts new endpoint $`y`$. In the endpoint multigraph this **subdivides** its edge at the previously unused $`y`$. Multiple cuts of one path subdivide its endpoint edge repeatedly in the order of the cuts. Thus these operations preserve path components. The breakpoint $`x`$, which was previously even and unused as an endpoint, remains unused after the triangle operation.

For an endpoint path component, let $`a`$ be the number of U vertices and $`j`$ the number of U vertices internal to the path. Its exact shortage is at most $`a+j`$. If $`a=0`$, the shortage is zero. Otherwise the $`a-1`$ U-to-U gaps cost two each, and at most $`2-(a-j)`$ exterior branches can be penalized, by the [exact shortage formula](ALTERNATING-SPOKES.md#exact-shortage-for-a-cap-two-endpoint-graph).

Charge one unit to each U in the path component. Each internal U needs at most one extra unit. There are only two ways to create such an internal U:
1. A secondary arc attaches at an even U breakpoint of a cycle with exactly one odd forest root. All other even roots on that cycle are U by the preference rule. There is at least one other such root, which is isolated in the endpoint graph, and it pays the extra unit.
2. The all-U triangle cut creates an internal U at $`y`$. The unused U breakpoint $`x`$ pays the extra unit.

These extra charges are disjoint across cycles. None overlaps a charge for the isolated parallel pairs, which use only their own cycles. Thus the total shortage is at most $`q`$, as required.

## Cacti with overlapping cycles and disjoint reserves

One can allow cycle blocks to share vertices if each cycle can be allotted its own reserve of vertices, disjoint from every other cycle's reserve. Each cycle needs any one of these modes:
1. Two odd forest vertices, for the two odd-end splices.
2. One odd forest vertex and one even dominated vertex, for the one odd-end splice.
3. One odd forest vertex and two even U vertices, for the one odd-end splice and its spare credit.
4. Two even forest vertices for a separate parallel pair, together with enough even U vertices in the same reserve to pay the pair's shortage. Breakpoints of type U themselves count toward that credit.
5. Two even U vertices, one of positive forest degree. Cut a forest pair at the positive-degree vertex and use the other as the new internal endpoint. The cut operation works on a cycle of any length.

The splice rules are unchanged. At a forest endpoint or forest cut where a splice occurs, only one cycle can claim the vertex. Other cycle arcs may pass through it internally, which does not interfere with any of the edge transitions. For simplicity, contract each connected component of the union of cycle edges, rather than contracting cycles one by one. Every bridge still maps to a distinct nonloop edge in a forest. Each projected trail visits a contracted component at most once. Even when two cycles in that component meet, the trail uses at most one arc there, because no rule joins two cycle arcs directly and two successive arcs must have a bridge between them. The endpoint graph and its budget follow as before: unused credits and newly consumed odd endpoints are identified by the disjoint reservations. In particular each cut is a subdivision of a path edge and costs at most one extra unit paid by its reserved cut vertex.

As an example, let any number of private triangles share a hub and otherwise be disjoint. At one nonhub vertex of each triangle, attach two fresh leaves by forest edges. Attach a terminal to the hub and no spokes to any other vertex. The two nonhub vertices of each triangle satisfy the fifth mode. The simultaneous cuts handle this entire family even though all triangles overlap and the triangles cannot all receive three disjoint reservations.

The odd-root splicing, the even triangle cut, and the reserve extension were developed in separate passes. [Reproducible checks](verify_cactus_lifts.py) test edge coverage, simplicity, the endpoint cap and the exact shortage on 7,500 sampled cacti and two families of 80 fixtures each. This does not cover all cacti: cycle reserves satisfying these modes may not exist, and a different operation would then be needed. It does not resolve the full conjecture.
