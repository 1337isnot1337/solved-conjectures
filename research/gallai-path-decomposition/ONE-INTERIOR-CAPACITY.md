# Capacity for one-interior cycles

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). This adds a sufficient certificate to the [unsubdivided-forest construction](FOREST-SUBDIVISIONS.md), but does not require the entire unsplit forest theorem's hypotheses. Suppose a core path-and-cycle partition and its local lifts have already given a certified cap-two partition of everything except some one-interior cycles. Keep the local endpoint at each required odd core anchor. Every pending cycle has one route of length two and an unsubdivided path between its core endpoints. Its sole midpoint x is undominated (U) and has even degree in the private bridge forest F. O and E denote positive odd and positive even terminal degree, respectively.

## Local insertions and final components

If an endpoint a of the midpoint route is odd in the core, its local core path supplies an endpoint there. The edge ax extends that path, and the other arc from a to x is a separate path. Both are simple: x is fresh, and the other arc does not have to be disjoint in vertices from the host path. This operation preserves both old endpoint multiplicities and inserts x as a new degree-two vertex in the endpoint graph. Many pending cycles can use the same a, provided they have disjoint edges and fresh interiors as in the core partition.

Track the local path into the final, bridge-glued path that uses it, computed before the pending insertions. The final endpoint edge of that path is the edge to subdivide. This remains true if the bridge splice at a consumes its old endpoint: after insertion that splice instead joins the long arc that now ends at a. A splice at the other old endpoint stays with the extended path. No splice occurs at x, whose F degree is even. The bridge-quotient forest prevents a new path from returning to the same component across bridges, so the corresponding final paths are simple. If several local pieces reach the same final edge, their insertions subdivide that edge multiple times.

## Exact isolated-edge capacity

On an isolated final endpoint edge with endpoint classes A and B, let j be the number of new U marks. Any neutral O subdivisions of this edge do not affect the calculation. Let u count old U endpoints and e count old E endpoints. If u+j is positive, the exact shortage is

    2(u+j-1) + e.

Otherwise it is zero. This is the [shortage formula](ALTERNATING-SPOKES.md): every pair of consecutive U vertices contributes two and each E endpoint contributes its exterior-branch charge. The new word can pay from its own U vertices exactly when j is at most the number of old O endpoints. In particular O–U–U–O costs two, paid by the two inserted U vertices. The O–E and O–U cases can take one. Reserve accounting must be separate: for example, the old U in O–U cannot pay for another component and also be used here.

A longer final endpoint path consisting entirely of O vertices likewise takes two new U marks anywhere. The first costs zero and the second brings its shortage to two. Its capacity is shared across every local anchor leading to any of its edges.

Create a bipartite graph from pending cycles to qualifying final endpoint components. An edge means an odd core anchor reaches an eligible host in that component. Give an isolated endpoint edge its exact capacity above and an all-O path two slots (do not count both categories twice). A matching saturating the pending cycles into those slots yields the lift certificate, with the old budget retained on untouched components. If an O–U component is used, first ensure its own U credit has not been assigned elsewhere. This matching criterion is sufficient for the full lift inequality and uses no newly found external U reserve for these insertions.

## Exact increments for general endpoint words

The same counting gives a more general test when insertion locations are known. Let j be positive, let b count the two exterior branches containing E after insertion, and let b0 be that count before insertion when old U vertices exist. For a path with an old U, the exact shortage increment is 2j + b - b0. For a path with no old U, it is 2(j-1) + b. In either case, branches are measured relative to the first and last U; for multiple insertions on one edge their internal order does not matter. Thus it is the extremal marked edges, not the whole sequence of marks, that determine the extra exterior charge. For cycles the increment is 2j if any old U exists, and otherwise 2j minus the parity of the old E count. These formulas describe the endpoint budget, not automatic geometric availability of all insertion edges. Given concrete simultaneous feasible host choices, one may compare the sum of increments with the j new U credits and any unused old overall budget.

For an example with a shared bridge capacity, start with two single-edge local hosts and join one end of each across a bridge. In each block attach an unprocessed triangle at that same local endpoint, with its sole midpoint even in F and U. Before insertion the two local hosts belong to a single final path. When its ends have class O, the two insertions give one endpoint path of word O–U–U–O, using both slots of a single component and no third slot.

The [checker](verify_one_interior_capacity.py) tested 575,712 endpoint words with marked positions, the full isolated-edge capacity table through ten insertions, and 3,500 assembled systems with 38,724 bridge joins. A forced fixture uses two local anchors on different sides of one bridge. The unrestricted conjecture remains open.
