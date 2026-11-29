# Interior anchors in an unsubdivided forest

Partial result for [Gallai's path decomposition conjecture](README.md), [Erdős #583](https://www.erdosproblems.com/583). The [pooled insertion optimizer](POOLED-INSERTIONS.md) applies to a larger family of host choices, including interior anchors for one-interior cycles whose two route ends are even in the core. As before, fix the base local partition and bridge splices, and assume the pending cycles are edge-disjoint from those paths and each other. Each pending cycle consists of a direct core path and a two-edge route with a fresh U midpoint of even bridge-forest degree. The graph of direct core edges is a forest J.

## Local splicing and a compatibility test

For a local host path from s to t, choose an anchor a on it and a fresh mark x on the pending cycle. Orient the two arcs from a to x as left and right. Attaching the left arc to the prefix and the right arc to the suffix gives simple paths exactly when each arc avoids its assigned host half except at a. In endpoint pairs this replaces st by sx and xt. A host half is allowed to have length zero.

For several insertions on a single original host, fix an order of anchors along the host, with an explicit tie order. Require each single orientation to be legal. The new middle path from consecutive marks consists of the first cycle's right arc, the host segment between their anchors, and the second cycle's left arc. Each arc already avoids that host segment outside its own anchor. The middle path is simple exactly when the two facing arcs have no common vertex other than their common anchor in the tied case. This is a necessary and sufficient test for the stated simultaneous construction. Nonconsecutive arc intersections do not affect it. The resulting endpoint word is the anchor-ordered list of new marks between the old ends. If orientations are not fixed, feasibility for this fixed order is a chain problem with at most two states per insertion: retain an orientation at step i only if one retained predecessor passes the facing-arc test.

Keep the old bridge splices at the corresponding new paths with the old ends. The inserted marks have even bridge-forest degree, so there is no splice at them. The [bridge-quotient forest argument](BOUQUET-BRIDGES.md#gluing-across-bridges) still gives simple glued paths. The final endpoint edge from the original host is subdivided as before, possibly in tandem with other local hosts on the same glued path.

## Independent host choices from a forest

Let Q be a pending cycle's direct path, in a component T of J. Offer a host if its entire visit to T is one direct subpath and intersects Q. This includes a singleton visit and any purely direct host that meets Q. The host subpath and Q are edge-disjoint paths in a tree, so they intersect at exactly one vertex a. The fresh midpoint is outside the host, and both orientations are legal.

Consider any two cycles assigned to that host and tree. If their direct paths meet off the host while their anchors differ, their union supplies a route between the anchors avoiding the host subpath between them, contrary to uniqueness of paths in T. If their anchors agree, a further common vertex forces a common edge by the same tree property. Thus those cycles can only meet at a common anchor. Their subdivided routes add only their own fresh midpoints, and cycles in different trees are disjoint. The facing-arc test is therefore automatic for all choices supplied by this rule, including tied anchors. This proves joint realizability, not just individual legality.

One may also keep the old route-end options. For any tree where the host has a single direct visit, an old route-end splice there is already covered by the forest argument. Otherwise old options in that tree occur only at host endpoints. Their short one-edge arcs face the inside of the host, with long arcs facing outward, even for a batch tied at an endpoint. Facing arcs then include a short arc and can only meet at their common anchor. Cycles in those trees cannot meet cycles of the new interior choices, which are in different trees.

Apply the two ordinary bipartite matchings to the enlarged sets of allowed final edges. The exact optimum remains valid: every chosen placement can be reconstructed using the geometry above, and the U-only shortage depends on insertion edges and counts, not on the tie order.

## Examples and boundary

Take a theta with three core paths s–a–t, s–e–t and s–f–t. Subdivide se and sf once at y and z, and split the cycle containing y and z there, keeping s–a–t as a separate host. Add two core triangles a–b_i–c_i–a, with a–b_i subdivided once at x_i. The direct edges form a tree. There are no private bridges, and a and both b_i have even core degree. Make x_1 and x_2 U and every other vertex O. Both pending cycles can use the same interior anchor a; the endpoint path O–U–U–O has shortage two, and the y,z parallel pair has zero. The old route-end rule offers neither mark a host.

Without the forest condition, legality of individual options is not enough. In a host s–a–b–t take cycles a–u–v–x₁–w–z–a and b–u–w–x₂–v–z–b. Each is individually legal at its unique anchor. Each choice of facing arcs for both cycles has a common vertex among u,v,w,z, so the simultaneous split cannot make the required middle path simple. A budget-only optimizer would accept both marks on the all-O host. This disproves independence for arbitrary options, not the lift inequality.

The [checker](verify_forest_anchors.py) independently tested 47,356 orientations, including 26,163 conflicts, and 2,000 forest batches with 13,841 cycles. It also exercises the bridgeless theta and the incompatible pair. The unrestricted conjecture remains open.
