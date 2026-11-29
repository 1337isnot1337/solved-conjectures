# Multigraph-core subdivision lifts

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). In a connected host with a nonempty marked terminal set, let N count private vertices. The shared-terminal rate is at most N/2 if every component after deleting private bridges is a singleton, a previously certified component, or a subdivision of a connected multigraph core with the following route lengths:

- Every edge between distinct vertices is replaced by a path of length at least two.
- Every loop is replaced by a simple closed route of length at least three.
- Route interiors are fresh and pairwise disjoint. In particular the private graph is simple even if the core has loops or parallel edges.

Terminal neighborhoods and bridge attachments are unrestricted. The [alternating-spoke finite even-copy bound](ALTERNATING-SPOKES.md) applies before restoring terminal-terminal edges. If the terminal subgraph satisfies Gallai, the entire lift satisfies the ceiling bound at the same copy counts. This combines the [simple-core](SIMPLE-CORE-SUBDIVISIONS.md) and [long-route multigraph](SUBDIVISION-LIFTS.md) cases and handles their short-route gap.

## Partition by core edge identity

Add a dummy joined once to every odd-degree core vertex. Count a loop twice in the degree. The even multigraph is a disjoint union of closed trails in its edge set. Split each trail at repeated vertices until its pieces are vertex-simple cycles, allowing cycles of core length one (loops) and two (parallel pairs). Strip the dummy and its incident edges from the cycles containing it. This gives simple core paths whose endpoints are precisely the odd core vertices, once each. Route identity matters for parallel edges. Lifting these pieces produces actual simple paths and cycles in the private graph; for a core loop the closed lift has only its start and end vertex repeated.

Let F be the private bridge forest; U, O and E mean zero, positive odd and positive even terminal degree. On every cycle with at least three route interiors use the [usual two-mark budget](ONCE-SUBDIVIDED.md#core-paths-and-cycle-pairs). The only deferred case among these cycles is exactly three interiors, all even in F and U. Every core vertex of such a cycle is adjacent to a route interior. It therefore admits the [first-contact insertion](SIMPLE-CORE-SUBDIVISIONS.md#allowing-unsubdivided-edges), using a fresh even-F U mark adjacent to the first contact and a second one as reserve.

## Two-interior pieces

A lifted cycle with exactly two interiors is either a triangle from one loop or a four-cycle from two parallel edges. Both forms meet any current local path at at most two core vertices. No fresh midpoint can occur in a current local path: its two incident edges within the component still belong to the unprocessed piece.

If the two marks are both odd in F, or both even in F and dominated with the same type, the standard parallel pair is already paid. Otherwise defer the cycle. At insertion, either midpoint can be prescribed. Split the host path at a contact v. Take the two arcs from v to the prescribed midpoint x. When a second contact occurs, give the arc that contains it to the opposite half of the host. The other arc meets neither half outside v, so this gives two simple paths with the old endpoints unchanged and one new endpoint-graph subdivision at x. The argument allows an empty half at a host endpoint.

Choose x odd in F when possible, else O, else E with the other U as reserve, else one U with the other as reserve. This is exactly the [short-triangle budget](SHORT-SUBDIVISION-CYCLES.md#odd-marks-and-the-global-budget): an odd-F inserted mark retains a single final endpoint after gluing, and an even-F inserted mark adds at most zero, one or two to the shortage according as its type is O, E or U. The extra unit for E uses the reserved U. The two units for U use the mark and its reserve. The old two-mark cycles that become paths after bridge gluing already have a spare for each old even-F U mark; the new odd-F U marks need no extra internal-U credits. All credits newly reserved are interiors of their own pieces.

## Seeding and scope

Start from the lifted core paths and already paid cycles. The core-piece intersection graph is connected, so each next piece can be inserted at a vertex of a covered piece along that graph. If every piece is deferred but one lifted cycle has length at least four, seed with that cycle, using all its vertices as candidates for the usual two-mark rule. Subsequent insertions draw their new marks and reserves from disjoint fresh interiors. Otherwise all pieces are short loops: with no paths and no longer cycles, the decomposition contains no non-loop edges. Connectivity leaves one core vertex and the component is a bouquet of triangles, including the single-triangle case. Apply the [full cactus theorem](FULL-CACTUS.md) to that component. The usual bridge gluing and shortage argument then gives the shared-terminal bound.

In intrinsic terms, this also handles any bridge-deleted connected component whose vertices of degree at least three are independent. If no such vertex exists the component is a cycle or singleton. Otherwise suppress the degree-two routes; a return to the same branch vertex is a loop of length at least three by simplicity, and a route to a distinct branch vertex has an interior by independence. This characterization uses degrees after removing the private bridges.

A direct route between two core vertices is not covered in general. The [fixed-mark square obstruction](SHORT-SUBDIVISION-CYCLES.md#what-fails-at-an-alternately-subdivided-square) involves direct routes and is not a counterexample to this theorem or to Gallai. The unrestricted conjecture remains open.

The [checker](verify_multigraph_subdivisions.py) decomposes edge-labeled multigraphs directly. It checked 4,000 generated cores and two forced fixtures, including a loop bouquet and a parallel-only seed. It verified 98,921 final paths, 37,006 bridge splices, and 334 odd midpoint insertions at two-contact paths, checking exact edge coverage, simplicity, endpoint multiplicity and shortage. The checker samples bridge leaves; the proof uses the arbitrary bridge-forest gluing lemma.
