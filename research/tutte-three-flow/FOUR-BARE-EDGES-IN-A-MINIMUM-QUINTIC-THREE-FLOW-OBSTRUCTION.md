# A minimum quintic three-flow counterexample has at least four bare edges

A **bare edge** belongs to no triangle. Every simple quintic graph of globally minimum order among four-edge-connected multigraphs without a nowhere-zero three-flow has at least four bare edges. Equivalently, if at most three edges of a simple quintic four-edge-connected graph lie in no triangle, the graph has a nowhere-zero three-flow or a smaller four-edge-connected counterexample exists. We exclude the remaining three-edge equality case of the [bare-edge rank bound](THREE-BARE-EDGES-AND-A-BOUND-ON-ALL-NONDIAMOND-TRIANGLE-BANKS.md).

Suppose there are exactly three bare edges. They form a matching. In the incidence network of triangle banks, four source triangles each have three outgoing arcs, diamonds each have two incoming and two outgoing arcs, and the six bare ends are terminal sinks of degree two. The outgoing arcs of any bank correspond to its degree-two ears. A bank can realize any balanced demand that vanishes at one of its ears.

Use the [spanning-tree and minimal deficiency theorem](FOUR-CONTACT-DIAMOND-REDUCTIONS-WITH-THREE-BARE-EDGES.md). In the matroid on banks induced by cographic independence of one outgoing arc from each, there is a unique circuit $`C`$, consisting only of diamonds. Delete both outgoing arcs at each diamond of $`C`$. In each remaining component, if $`s`$ counts source triangles and $`l`$ counts terminal sinks plus diamonds in $`C`$, the only possibilities are $`(s,l)=(0,1),(1,2),(2,3)`$. Exactly $`2-s`$ of the deleted arcs have their heads there. In any spanning tree reserving an unused outgoing arc at all but one bank, exactly one bare-edge path traverses the unprotected bank. It traverses its two ears. The paths of the other two bare edges miss that bank entirely.

## All ear forests must split the same bare edge

Write $`L`$ for the multigraph obtained by shrinking each component left after deletion to a vertex, with just the deleted arcs as edges. For $`T\subseteq C`$, let $`E_T`$ be all arcs leaving the banks in $`T`$. The original connected network has cycle rank $`c-1`$ for $`c`$ banks. Its cographic rank on $`E_C`$ is $`|C|-1`$. Deleting these $`2|C|`$ arcs therefore leaves $`|C|+2`$ components, the vertices of $`L`$.

Within each component fix a spanning tree reserving an unused ear for every bank outside $`C`$. For a simultaneous choice, contract $`E_C`$ in the cographic matroid. For each set $`A`$ of banks outside $`C`$ the contracted rank on their outgoing arcs is

```math
r^*(E_C\cup E_A)-r^*(E_C)\ge |C|+|A|-1-(|C|-1)=|A|.
```

The independent transversal theorem reserves one arc per such bank while preserving connectivity in each of the components. Their total cycle rank after deleting $`E_C`$ is $`(c-1)-(|C|-1)=c-|C|`$, so deleting the reserved arcs leaves exactly trees.

In $`L`$, every nonempty $`T\subseteq C`$ satisfies $`r_L(E_T)\ge |T|+1`$ in the ordinary graphic matroid. Restoring those arcs reduces the number of components by $`r_L(E_T)`$. Cographic independence for one arc at each bank in the proper subset $`C\setminus T`$ gives

```math
|C|-|T|\le r^*(E_{C\setminus T})=|C|-2|T|-1+r_L(E_T).
```

After identifying any two distinct vertices of $`L`$, graphic rank drops by at most one. The independent transversal theorem supplies one outgoing arc at each diamond of $`C`$, forming a spanning tree after identification. Before identification the forest has two components separating the prescribed vertices.

Consider any two-component forest choosing one arc per diamond of $`C`$. Together with the fixed internal trees it gives an incidence forest on which every bank reserves an unused ear. If none of the three bare pairs cross its partition, assign arbitrary nonzero bare currents. If two or three cross, choose their signs so that the sum across the cut vanishes in $`\mathbb F_3`$. Both components then have total demand zero. Routing on the forest realizes a nowhere-zero flow on the original graph. Under the counterexample assumption every forest therefore splits exactly one bare edge. Call it the label of the forest.

Changing the choice at a single diamond preserves the label whenever the changed selection is a forest. If the new arc is internal to an old component, the new partition is identical since its rank is unchanged. Otherwise add the new arc before removing the old one. Together with the fixed trees this gives a spanning tree leaving only that diamond unprotected. Its unique traversing bare edge uses both ear arcs, and the other bare paths avoid the diamond. Deleting either ear arc consequently splits the same bare edge.

In fact **all forests have the same label**. Were two labels different, choose two differently labelled selections differing at as few diamonds as possible. Any differing arc in the second selection that crosses the first partition could be inserted in the first while removing the previous arc at its bank. This would be a valid forest with the first label, closer to the second selection. Hence every arc in the second selection lies within the first partition, including all shared arcs. Their ranks are equal, so their partitions coincide, a contradiction.

Every two distinct vertices of $`L`$ can be separated by one of these forests. It follows that precisely one of the three bare edges has its endpoints at distinct vertices of $`L`$. Each of the other two bare pairs lies wholly inside a component of the deletion.

## Two internal bare pairs would create a native triangle

A component containing an internal bare pair has at least two of its slots occupied by true terminals. If it has type $`(1,2)`$, it contains just these two terminals and no diamond of $`C`$. It has no outgoing deleted arc and precisely one deleted arc entering. In the physical graph assign the owner of that crossing arc to its head's side, including it in the component shore. At most two edges cross, the incidences of its external ear. The two terminals are matched internally, so there is no crossing bare edge. This contradicts four-edge connectivity. A $`(2,3)`$ component with three terminal slots and no diamond of $`C`$ has no entering or leaving arc, contrary to connectedness of $`L`$.

A component cannot contain both internal bare pairs because it has at most three slots. There must therefore be two distinct $`(2,3)`$ components, each containing two true terminals and one diamond of $`C`$. They exhaust the four source triangles. Neither receives a deleted arc. Its only outgoing arcs are the two distinct ears of its one diamond of $`C`$. The heads of these arcs cannot belong to either component, since neither receives a deleted arc.

For each of the two components take the original set of vertices belonging to its banks, except for those two outgoing ears. Every retained shared owner is internal, including both of the matched bare endpoints. The original shore has width exactly four. Its only crossing edges are the two edges of the corresponding diamond incident to each of its two excluded ears. These four edges are distinct. The two shores are disjoint, since a shared ordinary owner would require an arc between the two components. A shared bare endpoint would likewise require one of them to receive an arc. Both shores are nontrivial since each contains two distinct bare endpoints.

In a globally minimum counterexample each shore of a nontrivial four-cut has at least $`(|V(G)|-2)/2`$ sites. [Doubling a shore missing a four-port type](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md). Thus at most two physical sites lie outside these disjoint shores. The endpoints of the third bare edge are both outside and are distinct. They therefore exhaust the complement. The two excluded ears of either diamond must be those two sites. They have a common spine neighbour in the diamond, so the edge joining them belongs to a triangle. This contradicts its being bare and proves the claimed lower bound.

[Exact finite checks of the forest exchange and terminal separation argument](verify_bare_edge_forest_exchanges.py).
