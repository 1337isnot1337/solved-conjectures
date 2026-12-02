# Preserving minimum cyclic cuts in simultaneous deletion cores

Let $`G`$ be a smallest cubic five-flow counterexample and $`p`$ its cyclic edge connectivity. Fix $`m\ge2`$ and $`0<\varepsilon\le1/2`$. A matching of size at least $`c_{m,\varepsilon}|V(G)|`$ can be chosen so that deleting **any** nonempty set of at most $`m`$ of its edges and suppressing the degree-two vertices gives a smaller bridgeless cubic graph $`Y`$ with the following properties.

* Its girth is at least eleven, its circular flow number lies in $`[5-\varepsilon,5]`$ and its cyclic edge connectivity is at least $`\min(p,11)`$. In particular it is cyclically six-edge-connected. Taking $`\varepsilon<1`$ excludes three-edge-colourability.
* If $`6\le p\le11`$, the cyclic edge connectivity is exactly $`p`$. **Every original cyclic $`p`$-edge cut survives** on the same physical crossing edges under the natural identification through suppression. Each side of every original minimum cyclic cut retains a cycle in an atom on that side.
* For a single deletion the smaller graph has circular flow number exactly five.

The constant is independent of graph order and of $`p`$. The [bounded-bond packing](BOUNDED-BONDS-THROUGH-AN-EDGE-AND-SIMULTANEOUS-DELETION-CORES.md) gives the circular lower bound. A simple selection from that packing could lose one unit of cyclic connectivity. The following uncrossing argument removes that loss at the minimum cyclic cuts.

## Minimum shores that no other minimum cut divides

In any connected cubic graph of cyclic edge connectivity $`p`$, consider cuts of size $`p`$ with a cycle on each shore. Their shores are connected: a disconnected shore would have a cyclic component of strictly smaller boundary, while the complementary cycle remains. Call an inclusion-minimal shore among all these cuts an atom. Assume **every shore of every such cut has more than $`4p-4`$ vertices**.

Consider two crossing cyclic $`p`$-cuts and their four nonempty corners. Each corner has boundary at most $`2p`$. An acyclic corner with $`c`$ components and $`s`$ vertices has boundary $`s+2c`$, so it has at most $`2p-2`$ vertices. Two adjacent acyclic corners would be one entire shore of an original cut on at most $`4p-4`$ vertices. Hence there are no adjacent acyclic corners, and at least one opposite pair of corners is cyclic on both sides. The boundary sizes of that opposite pair sum to at most $`2p`$, by submodularity of undirected cut size applied to appropriately oriented shores. Each is at least $`p`$ because its opposite corner contains a cycle. Each therefore has boundary exactly $`p`$, and each is another minimum cyclic shore.

Consequently no cyclic $`p`$-cut can cross the cut of an atom. Crossing would produce a smaller cyclic $`p`$-shore strictly contained in that atom. Nor can a cyclic $`p`$-cut divide an atom by nesting inside it, since again one of its shores would be strictly contained in the atom. In particular all atoms are pairwise disjoint: two intersecting non-nested atoms whose union is the whole graph would contain each other's complementary minimum shores properly. Each side of every cyclic $`p`$-cut contains an atom by finiteness. Every internal edge of an atom therefore avoids *all* minimum cyclic cuts.

For $`6\le p\le11`$ in a smallest counterexample the size hypothesis holds. Its girth is at least twelve and every minimum cyclic shore has at least 108 vertices by the [stationary nonbacktracking bound for these shores](THE-UNMARKED-INTERIOR-OF-A-MINIMUM-CYCLIC-SHORE.md#the-geometry-of-the-marked-vertices).

## How many edges are safe to delete?

Let $`a`$ be the number of atoms. There are at least two of them. Contract each whole atom to a vertex, preserving edge multiplicity. Every cyclic $`p`$-cut descends through these contractions. Fix one atom as a source. The minimum edge cut separating it from any other atom is exactly $`p`$: every such partition before contraction has a cycle on both sides, and the cut of the source atom attains the bound.

For a fixed target choose $`p`$ edge-disjoint source-to-target paths in the quotient. Every minimum terminal cut uses exactly one edge per path, since each path crosses and there are only $`p`$ boundary edges. On each fixed path there are at most $`L(p)`$ possible crossing positions, where $`L(p)`$ bounds the number of original vertex cardinalities with a cut of width at most $`p`$. Indeed, in increasing path order, take successive unions of source shores witnessing the different positions. The unions are minimum source shores by cut submodularity, and their original vertex counts increase strictly as the crossing position advances. Summing over all targets bounds the number of distinct edges in the union of *all* original cyclic $`p`$-cuts by $`(a-1)pL(p)`$. For a smallest counterexample $`L(p)`$ is the explicit order-independent [profile bound IP1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md).

Reserve one cycle in every atom. Call an edge available if it is outside the reserved cycles and neither of its endpoints is incident with an edge in a minimum cyclic cut. The edges of all minimum cyclic cuts, together with every edge incident to one of their endpoints, number at most $`5(a-1)pL(p)`$ by cubic degree. Within an atom they can exclude only edges incident with its own boundary owners, since every minimum cut leaves the atom intact. At most $`2p`$ internal atom edges are incident with those owners.

An atom on $`s`$ vertices has $`(3s-p)/2`$ internal edges and at most $`s`$ edges on its reserved cycle. It supplies at least $`(s-5p)/2`$ available edges. For $`6\le p\le11`$ and $`s\ge108`$ this is at least one and is at least $`s/5`$. If $`A`$ is the total number of available edges, then $`a\le A`$, the reserved cycles account for at most $`5A`$ edges, and
```math
                 |E(G)|\le (6+5pL(p))A .
```
This produces a positive fraction of edges whose deletion leaves every crossing edge of every minimum cyclic cut and both its owners untouched. The reserved cycles simultaneously certify the cyclicity of the shores.

## Simultaneous deletions

Choose
```math
 w=\max\left\{m+11,\;5\big(\lceil(m-1)/\varepsilon\rceil-1\big)+1\right\}.
```
When $`p\le11`$ start with the available edges just constructed. When $`p\ge12`$ start with all edges. From this set choose a matching $`M`$ avoiding any pair on a common bond of $`G`$ of width at most $`w`$. Also exclude pairs at endpoint distance at most $`12+2m`$. Each edge has at most a constant number of conflicts, from [the bond-counting theorem](BOUNDED-BONDS-THROUGH-AN-EDGE-AND-SIMULTANEOUS-DELETION-CORES.md#counting-physical-bonds-through-one-edge) and the cubic degree bound for a ball of fixed radius. Greedy selection gives the claimed positive density. There are only six cases $`6\le p\le11`$, so the density bound is uniform in $`p`$.

For $`\varnothing\ne R\subseteq M`$ of size at most $`m`$, the [simultaneous deletion result](BOUNDED-BONDS-THROUGH-AN-EDGE-AND-SIMULTANEOUS-DELETION-CORES.md#restoring-a-bounded-set-of-deleted-edges) gives a connected bridgeless $`H=G-R`$ and the smaller cubic $`Y`$ with $`5-\varepsilon\le\phi_c(Y)\le5`$. If $`|R|=1`$, every circular flow strictly below five on $`H`$ would give positive integral capacity on all directed cuts, which suffices to restore the sole wire with unit current. Hence this case has $`\phi_c(Y)=5`$.

A minimum cyclic cut of $`Y`$ has connected shores. Lift it to $`H`$ by keeping paths between like shores on that side, and splitting each path between opposite shores just once. This preserves width, connectivity and both cycles. Restoring the edges of $`R`$ therefore gives a bond of $`G`$. For any lifted cyclic cut of width at most eleven, the original width is at most $`11+m\le w`$. Hence at most one member of $`R`$ crosses it. If $`p\ge12`$ this excludes every cyclic cut of $`Y`$ of width below eleven. If $`p\le11`$ a cut of width below $`p`$ could lift only to an original cyclic $`p`$-cut crossed by one restored edge, which the construction forbids. Conversely each original cyclic $`p`$-cut still has all its physical crossing edges and both cycles in $`H`$. Its crossing owners have degree three, so suppression leaves those individual edges untouched. Each original shore contains a reserved cycle that stays cyclic under suppression. Thus each original cyclic $`p`$-cut is a minimum cyclic cut of $`Y`$. Any additional minimum cut of $`Y`$ lifts to a cyclic $`(p+1)`$-bond of $`G`$ with exactly one deleted edge crossing it.

Finally, a cycle of length at most ten in $`Y`$ would lift in $`H`$ to a cycle on at most $`10+2m`$ vertices. It contains marks of at most one deleted edge by the distance exclusion. If it contains both endpoints of that edge, it has length at most twelve. Its shorter arc between them together with the deleted edge gives a cycle of length at most seven in the simple graph $`G`$. Otherwise its length is at most eleven. Both outcomes contradict the girth bound of twelve for a smallest counterexample. This proves the girth assertion.

This selection proves the existence of smaller near-five cores without relying on a loss of cyclic six-connectivity. The circular flow numbers may attain five, and the stable minimum cuts do not themselves imply common boundary flows across the original wiring.

## A single boundary condition for many choices of deletion

Assume $`6\le p\le11`$ and fix one original minimum cyclic cut with its actual edges labelled and oriented in a fixed direction. Fix an integer $`t\ge2`$. For sufficiently large $`n`$, one shore contains disjoint nonempty packets of edges $`E_1,\ldots,E_t`$ and there is a single nowhere-zero boundary tuple $`\tau`$ with the following property. Deleting any nonempty union of these packets admits a five-flow inducing $`\tau`$. All these flows can be chosen identical on the other shore. With no deletions this same boundary tuple fails to extend over the chosen shore.

Use the finite-unions form of Folkman's theorem: for $`c,t`$ there is an integer $`F(c,t)`$ such that every $`c`$-colouring of the nonempty subsets of an $`F(c,t)`$-element set has $`t`$ disjoint nonempty sets all of whose nonempty unions have one colour. This form also follows by finite Ramsey homogeneity of each subset size followed by the Folkman–Rado–Sanders finite-sums theorem on the sizes: if the homogeneous sizes needed are $`1,\ldots,N`$, use an $`N`$ supplied by the finite-sums theorem, then choose disjoint sets of the resulting sizes. See Graham, Rothschild and Spencer, *Ramsey Theory*, second edition (1990), for the finite-sums theorem.

Apply the preceding matching theorem with deletion budget $`m=F(4^{11},t)`$, enlarged to two if needed. Every selected edge is strictly inside one of the two shores. Some shore therefore contains at least half of the positive-density matching, hence at least $`m`$ members once $`n`$ is sufficiently large in terms of $`t,\varepsilon`$. Keep exactly $`m`$ of them. For each nonempty subset choose one five-flow after those deletions, and colour the subset by the actual tuple induced on the cut. There are at most $`4^p\le4^{11}`$ colours. Folkman's theorem gives the required packets and tuple. Lift through the suppressed paths, and keep one fixed exterior flow realizing $`\tau`$ for all the deletions. If the original shore with no deletions accepted $`\tau`$, it would glue to this exterior flow and contradict the choice of $`G`$.

Put zero on each deleted edge, viewing each flow as a circulation on the original graph. Choose $`f_0`$ for the deletion of every packet and $`f_i`$ for the deletion of all packets except $`E_i`$. These are all nonempty deletion choices because $`t\ge2`$. The circulations $`f_i-f_0`$ vanish on the exterior and on every cut edge. Choosing one distinguished edge in each $`E_i`$ gives a diagonal restriction matrix with nonzero diagonal, so these $`t`$ circulations are linearly independent. For nonzero scalars $`c_1,\ldots,c_t\in\mathbb F_5`$,
```math
                      f_0+\sum_{i=1}^t c_i(f_i-f_0)
```
is nonzero on every packet edge, on all the cut edges and throughout the exterior. It must vanish somewhere within the chosen shore outside the packets. Thus the actual affine edge equations that block every scalar choice can be confined to that one physical shore, with the exterior flow fixed.
