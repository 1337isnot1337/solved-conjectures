# An exact five-flow boundary core for a cubic piece with bundled contacts

Let $`H`$ be a connected loopless cubic fragment with $`q\ge1`$ labelled ports. Count the ports in the cubic degrees and allow several at one site. Give the ordinary vertices signs, with $`f`$ monochromatic ordinary edges. Let $`\lambda`$ be the minimum ordinary cut width separating two cyclic shores, interpreted as infinity when there is no such cut. Set

```math
                      B=19q+22f,\qquad J=20q+22f.
```

If $`\lambda>6B`$, the set of supported five-flow words has a physical representative of order at most $`\max(q+6,2q-3)`$, independent of $`f`$. More precisely, if $`|V(H)|>q+8B`$, one connected contraction gives a representative on at most $`J+1`$ sites, with a forest after deleting its contracted vertex. The support is exact for every labelling of the ports by nonzero residues modulo five and every exterior. Only support is asserted, since the contraction can change multiplicities. The [order bound in terms of contacts alone](#a-bound-depending-only-on-the-number-of-contacts) contracts all short cycles of the representative and treats the pieces with no two disjoint cycles directly.

The result yields a narrow cut in **every** sufficiently large proper connected induced region of a smallest cubic counterexample, with no hypothesis on contact positions or separation of the original monochromatic edges.

## Absorbing the sites that prevent separation

Assume $`|V(H)|>q+8B`$ and $`\lambda>6B`$. Every ordinary cycle has length greater than $`4B`$. Indeed a cycle on $`\ell`$ sites sends at most $`\ell`$ ordinary edges to the rest of $`H`$. If the rest is a forest with $`r`$ vertices and $`c`$ components, the cubic degree sum gives $`r+2c\le q+\ell`$, so $`|V(H)|\le q+2\ell`$. Otherwise the cycle shore defines a cyclic cut of width at most $`\ell`$. These alternatives exclude $`\ell\le4B`$, including a parallel pair.

Augment $`H`$ by attaching one leaf at each labelled port. Start $`S`$ with the leaves and all endpoints of the $`f`$ monochromatic edges. It has at most $`q+f`$ components and at most $`2f`$ ordinary sites. Its outgoing cut size is at most $`q+4f`$ because each included monochromatic edge consumes two incidences. Let the outside owners be the ends outside $`S`$ of edges of its cut. If two distinct cut edges have outside owners at distance less than twenty in the remaining ordinary graph, absorb the vertices of one shortest path between those owners. Coincident owners require a single vertex. A step adding $`k\le20`$ vertices changes the cut size by at most $`3k-2(k-1)-4=k-2\le18`$, counting the two edges into $`S`$ and the path edges.

When the augmented induced subgraph on $`S`$ stays acyclic, each step joins at least two of its components. If a cycle first appeared, it would appear initially or no later than step $`q+f`$, on at most $`2f+20(q+f)=J`$ ordinary sites. A leaf cannot lie on that cycle, and $`J=B+q<4B`$, which contradicts the girth bound. Thus the procedure stops with at most $`J`$ ordinary sites in $`S`$ and at most $`q+4f+18(q+f)=B`$ edges leaving it.

In the remainder every vertex has at most one edge to $`S`$ and therefore at least two remaining ordinary incidences. Every component contains a cycle. Two components would give an internal cyclic cut of $`H`$ of width at most $`B`$, so the nonempty remainder $`K`$ is connected. Its $`b\le B`$ contacts have distinct owners at mutual ordinary distance at least twenty. Its original signs give a proper bipartition. Every cyclic cut of width $`d`$ in $`K`$ lifts on its lighter-contact shore to a cyclic cut in $`H`$ of width at most $`d+\lfloor b/2\rfloor`$.

## Obtaining the reserve paths

The [five-flow boundary extension theorem](FULL-FIVE-FLOW-BOUNDARY-SUPPORT-OF-NEAR-BIPARTITE-CUBIC-FRAGMENTS.md) for a bipartite piece uses $`R=\lfloor 8b/15\rfloor`$ four-vertex paths and suffices at internal cyclic width $`W=\lceil(8b+25R)/4\rceil\le\lceil16b/3\rceil`$. The preceding cut bound gives width at least $`W`$. It remains to supply the paths, each separated by distance twenty from every other path and contact, with no four-cycle through two consecutive path edges.

Write $`m=|V(K)|`$. Since $`J=B+q`$ we have $`m>7B`$. There are $`b`$ vertices of degree two and $`m-b`$ of degree three in $`K`$. Start a nonbacktracking walk on a uniformly random directed ordinary edge, choosing each continuation uniformly. The directed edge is uniform at every step: each edge leaving a site of degree $`d`$ has $`d-1`$ possible preceding edges, each continuing to it with probability $`1/(d-1)`$. At each step the probability of arriving at a degree-three site is $`3(m-b)/(3m-b)>9/10`$. The conditional entropy in bits of the next $`2B`$ steps given the initial edge is therefore greater than $`9B/5`$. From any fixed initial edge the continuations reach different endpoints, since the girth exceeds $`4B`$. Consequently $`m>2^{9B/5}`$. [The same counting argument for dipole sources](COHERENT-DIPOLES-OCCUPY-A-DENSE-SUBGRAPH-AT-EVERY-SINK.md#counting-sources-on-the-native-graph).

A radius-22 ball in a subcubic graph contains at most $`3\cdot2^{22}-2`$ vertices. Since $`B\ge19`$,

```math
                    2^{9B/5}>4B(3\cdot2^{22}-2).
```

The inequality holds at 19 and the left side grows faster per integer increment. At each selection stage there are fewer than $`4B`$ sites already used by sockets or earlier paths, since $`b+4R\le47b/15`$. Start at a vertex at least 23 steps from all of them and follow three nonreversing edges. Minimum degree two allows the walk, and the girth bound makes it a simple path and excludes every four-cycle. This constructs all the paths demanded by the extension theorem. Thus **every balanced nonzero word on $`K`$ extends**.

## Equality of boundary supports and a forced cut

Contract all of $`K`$ to a single vertex and discard the resulting loops. A supported word on the original graph descends by summing conservation over $`K`$. Conversely, a solution on the contraction prescribes a balanced nonzero word on $`K`$, which extends by the preceding argument. All exterior wire values are held fixed in the lift. The ordinary sites outside the contracted vertex belong to the absorbed forest, giving the order bound. Each supported word can be decided by a traversal of this forest: at each site propagate the possible parent-edge values from its children, the fixed labelled contacts and the freely chosen nonzero wires to the contracted vertex. Total balance handles that last vertex.

It follows that in a globally smallest bridgeless counterexample any proper connected induced cubic region with $`q`$ boundary edges satisfies

```math
                  |V(H)|\le153q+176f
                  \quad\text{or}\quad \lambda\le114q+132f .
```

Under both contrary inequalities the contraction strictly reduces the graph and preserves bridgelessness, since every remaining cut lifts. For minimality restricted to loopless cubic multigraphs, replace $`K`$ instead by a cycle with one port per vertex, using the two-parallel-edge cycle when $`b=2`$. Here $`b\ge2`$ by bridgelessness and $`|K|>7B\ge b`$. Cuts splitting the new cycle have at least two edges; all other cuts lift. A flow on this smaller cubic graph supplies a balanced word to the full section on $`K`$ and hence a flow of the original. The sign count $`f`$ can be minimized over all initial signings. The bounds still permit large regions with narrow internal cyclic cuts or many edges needed to make them bipartite.

## A bound depending only on the number of contacts

Under the same hypothesis $`\lambda>6B`$, every cubic piece has an exact physical representative of order at most

```math
                           \max(q+6,\,2q-3).
```

First suppose $`H`$ contains two vertex-disjoint cycles. The shorter of these has at most $`n/2`$ sites, where $`n=|V(H)|`$. Its ordinary cut width is at most its length, and its complement contains the other cycle. Thus $`n\ge2\lambda>12B`$, and the forest-and-vertex construction above applies automatically.

Write $`z`$ for its contracted vertex. Whenever a cycle has length at most four, contract it and discard the resulting loops. Each contraction preserves every boundary word: on an oriented cycle with prescribed demands of total zero all edge currents are translates of a single freely chosen residue. With fewer than five edges at least one of the five choices avoids zero everywhere. Additional edges internal to the contracted set can be given arbitrary nonzero values first. Every such cycle uses $`z`$, since deleting $`z`$ leaves a forest; continue to use $`z`$ for its image. The other sites retain cubic degree including their labelled boundary wires.

Let the final forest have $`m`$ sites and $`c`$ components. Let $`T`$ be the forest sites adjacent to $`z`$, with $`t=|T|`$, and let $`p\le q`$ count original boundary edges at forest sites. No parallel pair remains, so there are exactly $`t`$ ordinary wires to $`z`$. Degree counting gives $`t+p=m+2c`$. Two sites of $`T`$ in the same tree have distance at least three because shorter distances produce a triangle or four-cycle through $`z`$. Their closed forest neighborhoods are disjoint. With $`p_T`$ ports at these sites, adding the sizes of their neighborhoods gives $`3t-p_T\le m`$. In particular

```math
                  2m\le 3p+p_T-6c .
```

If some forest sites lie outside $`T`$, their induced forest has $`c_0\ge1`$ components. Each such site has at most one neighbor in $`T`$. Its group therefore has at least $`2c_0`$ ports by the cubic degree sum on that group, giving $`p_T\le p-2`$. It follows that $`m+1\le2q-3`$. If every forest site is in $`T`$, they are isolated in the forest and use two ports apiece, so $`m+1\le q/2+1`$. An empty forest leaves only $`z`$.

For completeness, if the original $`H`$ contains no disjoint cycles, it already has $`n\le q+6`$. Its cycle rank is $`\beta=(n-q)/2+1`$. For $`\beta\ge2`$ prune leaves, then suppress degree-two sites. The resulting connected cubic multigraph has cycle rank $`\beta`$, hence $`2(\beta-1)`$ sites. Any two vertex-disjoint cycles there expand to two disjoint original cycles. A loop in the kernel would leave a nonempty complement joined by a single wire; a cubic forest on $`r`$ sites with $`c`$ components would require $`r+2c`$ such wires. Thus the kernel is loopless. If its shortest cycle has length $`g`$, deleting it leaves a forest, and the same count gives at most $`2g-2`$ kernel sites (also when the complement is empty). For cubic girth five and six the elementary breadth-first lower bounds are ten and fourteen sites. Within either parity, increasing the girth by two doubles the lower bound and adds two: expand from one vertex for odd girth and from both ends of an edge for even girth. Each bound therefore exceeds $`2g-2`$ for $`g\ge5`$. Thus $`g\le4`$, the kernel has at most six sites and $`\beta\le4`$, proving $`n\le q+6`$. The inequality is immediate for $`\beta\le1`$.

In particular the order alternative in the minimum-counterexample theorem improves to $`|V(H)|\le q+6`$: if this fails there are two disjoint cycles, and wide internal cuts would permit the strict contraction or the smaller cubic cycle replacement. The remaining alternative is a cyclic cut of width at most $`114q+132f`$. The width hypothesis still depends on the number of monochromatic ordinary edges, whereas the size of the exact representative depends only on the boundary size.

## Simultaneous extension on small groups of contacts

There is a direct consequence whenever a connected region $`K`$ of the fragment realizes every balanced word on its boundary and deleting $`K`$ leaves a forest. This hypothesis can be certified by the width theorem above, or by any other full-support result. Partition the original contacts into groups of at most three. Suppose owners from different groups have ordinary distance at least five in the original fragment. Then every balanced word for which **each nonempty subset of one group's prescribed values has nonzero sum** extends. In particular a group can prescribe one common nonzero value to all its contacts. If all original port owners are distinct, **every balanced word extends**, including words with a zero subsum inside a group.

Use the exact contraction and the short-cycle reductions. Each remaining tree is an actual tree on original sites; any path inside it was already present in the original graph. Root one such tree arbitrarily. For a nonempty descendant branch with its parent edge, write $`h`$ for its number of true original ports. Apply the forest count above to this branch with the parent edge treated as one extra port. If it has any site outside $`T`$, its order is at most $`2h-2`$. If all sites meet the hub, the branch is a singleton with one true port. In particular every branch has $`h\ge1`$, and a branch with $`h=1`$ is a single hub neighbor with a true port.

When $`h\le3`$, the branch has at most four sites, so all its true ports belong to one group. Some true port is within distance two of the external parent. To see this, let $`v`$ be the branch root. If it has no port and no hub edge, it has two child branches. One has $`h=1`$ because together they have at most three ports. If $`v`$ has no port but meets the hub, it has a single child $`w`$. Should $`w`$ also lack ports, it has no hub edge and has two children, one a singleton hub neighbor with a true port. That gives two hub neighbors at distance two in the forest, already excluded. These alternatives prove the distance claim.

If a tree has at least four original ports, choose a deepest vertex whose descendant subtree has at least four. Its child branches each have at most three. A representative port from every child lies within distance two of that vertex. All these representatives and any ports on the vertex are thus within distance four of each other. They belong to one group, as do all the other ports of their branches. This puts at least four contacts in one group, a contradiction.

Consequently each tree has at most three true contacts. If all its sites meet the hub it is a single site with one hub wire and two ports. Otherwise the component bound gives $`m\le2p-4`$, while connectedness gives $`t=m+2-p\ge1`$. The only possibility is $`p=3,m=2,t=1`$. In both situations there is exactly one wire to the hub and all ports in the tree belong to one group. Direct each tree toward the hub and sum the prescribed currents below each edge. Every such sum involves a nonempty subset of the group's values and hence is nonzero. The hub equation follows from total balance. Undoing the contractions gives the original currents. Moreover, each of the two possible nonempty tree shapes has a site with two original ports: in the two-site tree this is the end away from the hub. Its sites survived every contraction and retained their original attachments. If all original owners are distinct, no tree remains at all, proving full support.

For the [rooted tests on a smaller cubic graph](A-ROOTED-DIPOLE-OBSTRUCTION-DESCENDS-THROUGH-TWO-AND-THREE-EDGE-CUTS.md#an-exact-reduction-on-a-physical-cubic-graph), remove the proposed source $`s`$ and open the marked edge $`e`$. The five contacts form groups of sizes three and two. If $`s`$ is at distance at least six from $`e`$, the two groups are at distance at least five in that exterior. When the cubic graph is simple these five owners are distinct, so the entire five-port section has full support. In particular prescribe minus one at all five outward contacts. This is balanced and each group meets the subset condition. Restoring $`s`$ gives its three outgoing ones; the subdivision of $`e`$ has outgoing values one, one and three on its new port. This proves the rooted requirement whenever the five-port exterior contains a connected full region with forest complement. All four failed rooted tests from a smallest counterexample meet this separation condition by the spacing bound in the linked proof. **In each such exterior every connected region with full boundary support leaves a cycle outside it.** This restriction also applies to regions whose full support is obtained independently of any initial vertex signing.

The [exact closure and support checks](verify_bundled_five_flow_core.py) include the absorbing paths, the size estimates and direct five-flow boundary comparisons on a cubic piece with bundled contacts.
