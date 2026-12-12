# Erasing cycles from the union of all deficient five-flow cuts

In a connected loopless cubic multigraph $`G`$, give the vertices bisection signs $`\sigma_v\in\{1,-1\}`$ and put $`D_\sigma(X)=5\sigma(X)-3|\delta X|`$, where $`\sigma(X)`$ is their sum on $`X`$. Assume $`\max_X D_\sigma(X)=2`$. A deficient shore attains that maximum. Every deficit is even, so these are the only violations of Jaeger's five-flow criterion. Let $`U`$ be the union of their physical edge boundaries.

There is a simultaneous change of vertex signs that either yields a nowhere-zero five-flow or retains exactly the old deficient shores whose boundaries miss all the cycle components of $`U`$. For the new bisection the **union of all deficient boundaries is a linear forest on the original vertices**. Every original compatible private puncture remains available if any deficiency survives. In a hypothetical smallest counterexample this normalization can be done starting at any prescribed private edge, or while keeping any prescribed ordered pair of vertices on opposite sides of every deficient shore.

The earlier exchange on the common edges used edges that cross *every* deficient cut. The union here can contain entire cycles while the common edge set is empty. [Colour-changing exchanges across the common core](COLOUR-CHANGING-CORE-EXCHANGE.md). [Private punctures and allowed zero sets](ALL-PRIVATE-PUNCTURES-OF-A-FIVE-FLOW-BISECTION.md). [Balanced valuations of cubic graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i1p49).

## A common signed current for the whole cut family

The function $`D_\sigma`$ is supermodular. The intersection of all deficient shores and the complement of their union are both nonempty: the intersection and union are maximizers whereas the empty and full shore have value zero. Choose $`p`$ in the intersection and $`q`$ outside the union. There are odd currents $`y_e\in\{-3,-1,1,3\}`$ in fixed reference directions on the original edges that, together with a **virtual current two** from $`p`$ to $`q`$, have divergence $`5\sigma`$. Indeed allow an extra arc of capacity two in that direction. It pays every positive cut deficit, giving a real transshipment. Half-scaling and translating the physical intervals from $`[-3/2,3/2]`$ to $`[0,3]`$ gives integer demands by cubic parity and a unit capacity on the virtual arc. Network integrality gives odd ordinary currents. Every deficient cut forces the virtual arc to be used fully.

For each deficient $`X`$ this augmented current sends three outward on *every* physical crossing edge. Each such edge goes from a positive inside vertex to a negative outside vertex. In fact deleting an inside boundary vertex with $`c\ge1`$ crossing incidences changes the deficit by $`-5\sigma_v-9+6c`$. A negative vertex or $`c=3`$ would increase the maximum. Addition gives the corresponding restriction outside.

It follows that the whole graph on $`U`$ has degree at most two. At an ordinary vertex three signed currents of magnitude three pointing consistently with its sign would have divergence $`9\sigma_v`$, instead of $`5\sigma_v`$. Even at $`p,q`$ the virtual correction is only two. Thus $`U`$ is a union of paths and cycles, with an isolated double edge counted as a cycle of length two. This degree bound is simultaneous for all deficient boundaries.

## Two witnesses for the same change of signs

Choose any collection of cycle components of $`U`$, and interchange the two signs on every vertex of these cycles. Write $`C`$ for their edges. Each cycle alternates positive and negative vertices, so the result $`\sigma'`$ is a bisection. Direct each cycle cyclically and add a unit cycle circulation modulo five on each. Also make a second choice subtracting a unit on each. Use the unique odd representatives of the new nonzero physical currents and leave every off-cycle edge and the virtual arc unchanged. At a switched vertex the two old outward cycle currents $`3\sigma_v,3\sigma_v`$ become $`-\sigma_v,-3\sigma_v`$ in the two possible orders. The divergence has changed by $`-10\sigma_v`$ in both witnesses, including at a virtual endpoint. Thus both augmented currents have divergence $`5\sigma'`$. Each edge of $`C`$ has magnitude one in one of them.

The virtual arc still costs just two, so every positive deficit for $`\sigma'`$ equals two, separates $`p`$ from $`q`$ in the given direction, and requires all physical boundary currents to equal three outward in **both** witnesses. Hence its boundary misses $`C`$. Every shore missing $`C`$ contains whole switched cycles or none of their vertices, and each whole cycle has sign sum zero before and after. We have proved

```math
 \{X:D_{\sigma'}(X)=2\}
     =\{X:D_\sigma(X)=2,\ \delta X\cap C=\varnothing\}.                \tag{CE1}
```

Taking all cycles at once leaves only edges of old path components in the new boundary union. If the family is empty, the cut criterion gives an actual nowhere-zero modular five-flow. Otherwise a compatible old private puncture crosses every surviving deficient cut. Allowing that edge to vanish pays the sole missing token, so it is still a compatible private puncture. The physical five-flow need not keep the old ordinary currents.

Both the sign change and its outcome are computable in polynomial time. Use the usual single maximum-flow network for the bisection. To test whether an edge belongs to any minimum cut in one specified direction, take the residual forward closure of the supersource and the proposed inside endpoint. It succeeds exactly when it misses the supersink and the proposed outside endpoint. Test both directions. Then apply the cycle operation and recompute the new union. [Residual characterization of the minimum cuts, Picard and Queyranne](https://doi.org/10.1007/BFb0120902).

A smallest counterexample has a private flow at every edge and a one-token bisection separating any prescribed ordered pair in every deficient cut. Since it has no five-flow, (CE1) retains a nonempty family in either application. [Every prescribed pair has a one-unit defect](ONE-UNIT-CUT-OBSTRUCTION.md#5-a-balanced-unit-defect-for-every-prescribed-pair).

## A physical contraction for all permitted zeros

At the normalized one-token bisection let $`U'`$ be the surviving boundary union and contract every connected component of $`G-U'`$. Keep the original labels on $`U'`$ and orient each retained edge from its positive to its negative endpoint. A retained edge cannot become a loop, since some deficient shore separates its ends and all its crossing edges belong to $`U'`$. The quotient $`K`$ is acyclic as a **directed** graph: every retained edge leaves a deficient shore with no incoming arcs, whereas an edge on a directed cycle cannot do so.

Write $`P,Q`$ for the bags of $`p,q`$. For a union $`X`$ of bags the virtual-current identity gives

```math
 D_{\sigma'}(X)
  =2(\mathbf 1_{p\in X}-\mathbf 1_{q\in X})-6|\delta^-_K X| .       \tag{CE2}
```

All deficient shores are unions of bags by construction. They correspond exactly to unions containing $`P`$, omitting $`Q`$, and having no incoming edge. In particular each such physical cut has width one modulo five.

For any set of physical edges allowed to vanish, put a free reverse arc on every edge of $`K`$ and permit its forward arc only if the original edge was allowed. There is a five-flow with these permissions and this bisection exactly when $`Q`$ is reachable from $`P`$. If a deficient shore misses every permission it blocks reachability. Conversely the reachable bags in a failed test give just such a shore by (CE2). The equivalence with modular feasibility is the signed cut test (ZP2). Nonnegative costs for zeros can likewise be assigned to the forward arcs: the labels on any path suffice, and every feasible set supports a path, giving the exact minimum by shortest path. Thus after changing bisection all minimal permission sets lie in one physical linear forest, and the physically contracted graph retains all of their tests. Neither its order nor the widths in this new forest have been bounded uniformly.

The [standalone checker](verify_deficient_cycle_erasure.py) compares the old and new cut families, physical zero permissions and the directed contraction by direct enumeration on small cubic graphs.
