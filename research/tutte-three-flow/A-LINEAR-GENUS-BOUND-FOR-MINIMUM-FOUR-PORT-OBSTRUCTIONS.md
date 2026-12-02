# A linear genus bound for minimum four-port obstructions

**Theorem.** There is a computable absolute constant B with the following property. If a four-port fragment with a four-edge-connected cap of Euler genus at most g misses a balanced ternary boundary type, some such fragment of genus at most g has at most $`B(g+1)`$ ordinary vertices. Its ordinary vertices can all be taken quintic. Consequently full four-port extension at each fixed genus reduces to a finite test.

Here genus refers to the cap, including its degree-four root. A ternary flow assigns nonzero values in $`\mathbb F_3`$ to all edges and has zero net current at each ordinary vertex. A balanced root type prescribes two signs of each kind on the four labeled incidences. The proof uses the precolored-disk bound of Dvořák and Kawarabayashi and the surface decomposition of Postle and Thomas. The physical contractions and the gluing argument preserve ternary boundary support and edge connectivity.

## Size minimization within one genus bound

Discard ordinary loops, which may be given arbitrary nonzero currents. At an ordinary vertex of degree $`d>5`$ put a d-cycle in a small disk, double every cycle edge and attach the old incidences in their cyclic order, one at each vertex. A doubled link realizes every ternary sum using two nonzero currents. Given balanced old signs, solve for the successive link sums around the cycle and realize them independently. Conversely summing the cycle's vertex equations recovers the old equation. The doubled cycle is internally four-edge-connected, so a cut splitting it already costs four and every other cut descends. This preserves genus and the entire root support while making every new vertex quintic.

Fix the genus bound g and minimize the number of ordinary vertices among nonfull caps of maximum degree five embeddable within it. Write G for a minimizer and z for its root. A nontrivial four-edge cut has connected shores by four-edge connectivity. Contracting the side away from z gives a smaller rooted cap with maximum degree five embedded in the same surface. Contracting the other side gives another such smaller cap with root degree four. Both are full by minimality, so any prescription at z lifts using the boundary trace on the contracted shore. Thus G has no nontrivial four-edge cut.

A degree-four ordinary vertex v can be eliminated while preserving genus. At most **one** of its three pairings can fail four-edge connectivity after splitting both pairs. Indeed a deficient cut in the split graph has under four ordinary crossings in $`G-v`$. If one side has zero, one, three or four v incidences, the smaller of the two old cut sizes obtained by placing v equals the split cut size. If there are two incidences on each side, the same holds when the two pairs both cross. Thus failure requires the two pairs to be separated, with at most three edges of $`G-v`$ across.

Two different failing pairings would give two crossing bipartitions. Their four corners each contain one v incidence and therefore have boundary at least three in $`G-v`$. Adding the two elementary cut identities shows that the sum of the four corner boundaries is at most twice the sum of the two cut sizes. Both sides must equal twelve. All four corner boundaries and both cut sizes are three. But each cut side is a union of two corners of odd boundary size, and hence has even boundary size. This contradiction also handles repeated neighbors, since two crossing pairings would still require four nonempty corners. At least one of the two pairings that are noncrossing in the disk at v is admissible. The four root labels survive, since a loop at the root would leave too few edges from it to the other survivors. The one-ordinary-vertex cap is full. Extending a split-edge current along its original two-edge path lifts every flow, contradicting minimality. Thus all ordinary vertices are quintic. In particular every proper nonempty subset of ordinary vertices has original edge boundary at least five.

The simple graph underlying G is two-vertex-connected. A cut vertex would need at least four physical edges to each of two components, exceeding its degree. Marking z and all its distinct neighbors gives between two and five marked vertices.

## A contraction minor for an arbitrary planar disk

Let P be a plane five-edge-connected cap with a degree-p root, no root loops, and connected ordinary interior. Work in the plane dual. A dual cycle is a primal bond, so the dual has girth at least five. The p edges incident with the root form a bond and therefore form a simple dual facial cycle C. Take C as the outer boundary. A balanced ternary port assignment integrates around C to a proper three-coloring, unique up to adding a constant. Such a coloring extends to the full dual precisely when the given flow trace extends in the primal. Differences of adjacent face colors are the directed currents, and conservation on the sphere gives the converse by integration.

Take an inclusion-minimal dual subgraph X containing C with exactly the same set of extending colorings on C as the full dual. If X differs from C then it is C-critical. Every proper intermediate subgraph offers some C-coloring lost on X. X is connected, since a component disjoint from C is a three-colorable planar graph of girth at least five and could be deleted. For $`p\ge10`$, Dvořák and Kawarabayashi's Theorem 5 gives at most $`18p-160`$ edges and $`(37p-320)/3`$ vertices in a critical X. For $`p\le9`$, their Theorem 19 leaves only a cycle, a cycle with a chord, or a cycle with a single interior vertex of degree three. Thus in all cases $`|E(X)|\le18p`$ and $`|V(X)|\le37p/3`$. [Dvořák and Kawarabayashi, Theorems 5 and 19](https://arxiv.org/pdf/1109.2976).

The plane dual of X is a physical cap obtained by contracting ordinary edges of P and discarding loops. To see this directly, merge faces of the full dual across the deleted edges. Each merged region of X corresponds to one contracted vertex. The outer face and its p labeled edges remain intact. The new cap stays five-edge-connected, and its full boundary support agrees with P by construction. Euler's formula and the inner face lengths give $`3F(X)\le2|V(X)|+1-p`$. Therefore its number of ordinary vertices is
```math
 F(X)-1 \le \frac{2|V(X)|-p-2}{3} < 8p.
```
When a maximum degree of five is required, expand each ordinary vertex of degree above five by the doubled ring. The resulting number of ordinary vertices is at most the sum of the ordinary degrees before expansion, hence at most $`2|E(X)|\le36p`$. All changes take place inside the disk and preserve the cyclic sequence of external ports. Expanding preserves four-edge connectivity, which is the threshold used in the size minimization.

For $`p\le7`$ the only possibility is X equal to C. A chord would form a cycle of length at most four. A degree-three interior vertex requires cyclic gaps of size at least three between its neighbors and hence $`p\ge9`$. Thus a single free vertex realizes every ternary trace. At eight ports the only other possibility is an antipodal chord. Its dual consists of two ordinary vertices joined by one edge, each with four consecutive ports. In particular the nonfull capped five- and seven-poles in the shared-neighbor reduction are nonplanar, including both capped pieces after deleting the cut vertex. [The two-edge cut and its pieces](THE-ONLY-TWO-EDGE-CUT-IN-THE-SEVEN-PORT-REMAINDER.md). [The smaller piece's missing pairs](THE-SEVEN-PORT-SUPPORT-AFTER-REMOVING-THE-CUT-VERTEX.md).

## A uniform bound on contractible disks

Consider the simple underlying graph of G in any embedding of Euler genus at most g. Recover all its physical multiplicities in thin strips along the simple edges. Turn each marked vertex into a one-vertex ring by removing a small open disk in a sector at that vertex whose closure meets the graph just there. The genus is unchanged. Write R for the number of marked vertices, so $`2\le R\le5`$.

Consider a closed curve bounding an open disk and meeting the embedded graph only in vertices. Suppose its boundary has q vertex visits, counted with repetitions as in the definition of a hyperbolic family. The interior contains no marked vertex. Each connected component A of the ordinary graph strictly inside the disk has all its outgoing edges ending on the boundary. The sum of the component boundary sizes is at most $`5q`$ with physical multiplicities. Each A has a planar cap. Keep the drawing inside the open disk and send its exposed incidences to the point at infinity of that disk. Multiple edges can be drawn alongside their simple representatives. Every ordinary subcut of this cap is an original cut of G, of size at least five. Applying the preceding replacement yields
```math
 |A|\le36|\delta_G(A)|.
```
Otherwise replacing A would give a smaller witness in the chosen genus and degree bound. Its connectivity follows by first contracting physical edges of G to the dual core and then expanding high degrees. This argument applies also when other components lie in the same disk. The contractions and expansions preserve an embedding and every incidence outside A.

If the disk contains a graph vertex, then $`q\ge2`$. For zero visits this follows from connectedness and the marks outside the disk. For one visit the unique boundary vertex separates that interior vertex from at least one other marked vertex. This contradicts two-vertex connectivity. Consequently the number of vertices strictly inside is at most $`180q\le360(q-1)`$.

This verifies the disk inequality with absolute Cheeger constant $`c=360`$. Use the family of all the indicated embeddings of these minimum-order witnesses within the fixed genus bound g, with the same root and neighbor marks. Cutting the surface along a closed curve disjoint from the graph and capping the new boundary circles preserves the abstract graph, its marks and embeddability within the same bound. Include the resulting embeddings, allowing components of the surface without graph vertices. The disk proof applies in each because it depends only on the minimum and the new embedding. Thus the family meets the curve-cutting closure hypothesis. [Postle and Thomas, Definitions 5.1 and 6.19 and treatment of one-vertex rings](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf).

## Removing repeated annular pieces without changing the root response

Postle and Thomas's sleeve-decomposition theorem, in the cited version's Theorem 6.30, gives the graph as a base on at most $`702d(c+1)(g+R)`$ vertices with at most $`3(2g+R)`$ annular pieces. Write
```math
 d=\lceil3(2c+1)\log_2(8c+4)\rceil,\qquad k=2d,\qquad
 \ell=4(c+1)(10d+3).
```
Each piece has disjoint nested cycles $`C_0,\ldots,C_n`$, all of length at most k. Its two ends are $`C_0,C_n`$, and at most $`\ell`$ vertices belong to the closed annulus between consecutive cycles. None of the original one-vertex rings lies inside such a piece or on its two cycle rings. Retain physical multiplicities when working on the simple decomposition. [Postle and Thomas, Definitions 6.26–6.27 and Theorem 6.30](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf#page=47).

For $`1\le i\le n`$ take the prefix of the annulus from $`C_0`$ to $`C_i`$. Its terminals are the vertices of both cycles. Number each cycle consecutively, with a consistent circumferential orientation. Assign the boundary cycle edges, including all parallel copies, to the exterior at both ends of a prefix. Every other edge in that annulus belongs to the prefix, with its multiplicity. This gives an edge-disjoint union with an exterior, intersecting only in the named terminal vertices.

Record the length of the second ring and the physical prefix degree of every terminal, from zero to five. Record also the following two finite data sets.

* For every assignment of nonzero ternary currents to the prefix edges that conserves current at its nonterminals, record its vector of net outward currents at the named terminals. Keep the set of all such vectors.
* For each subset S of the terminals, record the smallest prefix cut size over vertex subsets meeting the terminals in exactly S, truncated at four.

The first ring stays fixed, so the number of different records is at most
```math
 N=k\,6^{2k}\,2^{3^{2k}}\,5^{2^{2k}}.
```
If two prefixes at $`i<j`$ had the same record, glue the earlier prefix to the exterior of the later one, matching names on both rings. The cyclic order lets this be done in the original annulus. Ring-edge multiplicities at the two exposed ends come from the exterior. The recorded degrees keep the maximum degree at most five. The marks, four-port root and its labels lie in the exterior. A prefix can be joined to a given exterior orientation exactly when its divergence vector cancels the exterior vector. The two records therefore give exactly the same supported root types.

To check connectivity, consider any cut of the new cap and its trace S on both terminal lists together. If S is nonempty and proper, the smallest cut for this trace is the sum of the independent prefix and exterior minima. Truncation at four preserves whether the sum is less than four. The old cap had no such deficient cut. If the cut places all terminals on the same side, a nonempty opposite-side portion of either piece has its entire boundary in that piece. Its boundary has size at least four, because that piece occurred in an original four-edge-connected cap. This handles cuts separating vertices entirely inside a single annular piece. Loops, if present, can be discarded. The new cap is four-edge-connected.

The earlier prefix has strictly fewer vertices than the later one, since the boundary cycles are disjoint. The two terminal lists have equal respective lengths, so replacement strictly reduces the total order. This violates minimality. Therefore $`n\le N`$, and each annular piece has at most $`N\ell`$ vertices. Counting vertices before the gluing identifications gives, for example,
```math
 |V(G)|\le702d(c+1)(g+5)+3(2g+5)N\ell
 \le \bigl(3510d(c+1)+15N\ell\bigr)(g+1).
```
This gives the asserted absolute computable B. The proof preserves support as a set of boundary assignments; no equality of flow multiplicities is needed.

Finally a closed four-edge-connected graph with no three-flow in genus at most g yields a rooted witness within that same genus bound. In a small wedge between two consecutive incidences at a vertex, introduce a degree-four root through which the two chosen edges pass. Each old edge is still represented by its own two-edge path, so every cut splitting old vertices costs at least four, and the new singleton cut costs four. Any prescribed four-type in which each old edge's two half-edges cancel would lift to a three-flow of the original graph. Such a type is therefore absent. Discard loops before choosing the two incidences. Thus a positive answer to the finite rooted test at genus g also excludes a closed counterexample there. The bound supplies no upper limit on the genus of a counterexample.
