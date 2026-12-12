# The intrinsic tree of cyclic seven-cuts

In a simple four-edge-connected quintic graph, **every crossing pair of cyclic seven-edge cuts has a cyclic cut of width at most six as a corner**. A cyclic cut has a cycle on both shores. Two cuts cross when all four intersections of their shores are nonempty. Thus at cyclic edge connectivity at least seven the seven-cuts are pairwise compatible and determine a tree of physical splits. Every width-eight cut crosses seven-cuts along at most one path in this tree.

In a globally vertex-minimum four-edge-connected counterexample that is simple and quintic and has cyclic edge connectivity at least seven, each seven-cut shore of order less than $`(n-2)/4`$ has one of at most **six** ternary boundary supports up to port relabeling. Such shores take at most six orders, and any chain of them has length at most six.

## Uncrossing

Write the intersections of the two shores as $`A,B,C,D`$, with the original shores $`A\cup B`$ and $`A\cup C`$. Write $`d(X)=|\delta(X)|`$. Direct counting gives

```math
 d(B)+d(C)=14-2|E(A,D)|,\qquad
 d(A)+d(D)=14-2|E(B,C)|.
```

Every corner has a whole original cyclic shore in its complement. Assume that no cyclic corner has width at most six. If $`B,C`$ both contain cycles, both have width seven and $`E(A,D)`$ is empty. Comparing $`d(B)`$ with $`d(A\cup B)`$ gives $`|E(A,B)|=|E(A,C)|`$. Comparing $`d(C)`$ with the same original cut gives $`|E(B,D)|=|E(C,D)|`$. Hence $`d(A),d(D)`$ are even. A nonempty even-width forest corner has even order and thus at least two vertices. Its width is $`3|X|+2c(X)\ge8`$, where $`c(X)`$ counts components. An even-width cyclic corner also has width at least eight. This contradicts $`d(A)+d(D)\le14`$.

By symmetry neither opposite pair can have both corners cyclic. Choose a forest from each opposite pair. They are adjacent, so their union is an entire original shore. Each has width at most ten because its opposite corner has width at least four. Hence each has at most two vertices. A seven-cut shore on at most four vertices would have odd order one or three. A singleton has width five, while three vertices would require four internal edges, impossible in a simple graph. This proves the corner theorem.

Even when there are smaller cyclic cuts, partition the vertices according to membership in all cyclic cuts of width at most six. The seven-cut traces on any one resulting part are compatible splits. A crossing on this part would put one of its vertices in each of the four physical corners, contrary to the smaller cyclic corner just proved. In the absence of smaller cyclic cuts the whole vertex set is one part.

## A path for every width-eight cut

Assume now cyclic edge connectivity at least seven. Both shores of a seven-cut induce connected graphs, since every nonempty proper cut has width at least five. Each seven-bank $`X`$ owns at most two ports per vertex. Indeed $`|X|\ge5`$ by the small-shore calculation above. If $`v`$ owned at least three ports then $`d(X\setminus\{v\})=7+5-2\deg_{\delta(X)}(v)\le6`$. The remaining shore has at least four vertices and cannot be a forest at this width. Its complement still contains the other bank's cycle.

In an internal split of $`X`$ of width at most three, the side owning at most three ports has physical width at most six and must be a singleton by the forest formula. Its internal degree is at least three by the port bound. Thus **every** internal cut has width at least three, and at width three a doubly ported singleton is isolated.

Root the compatible seven-splits at a physical vertex, take the shores away from the root, and use their inclusion tree together with a top node. Place each physical vertex at the smallest node containing it. Each seven-split is represented by one tree edge, even when a tree node carries no physical vertices. For a physical cut $`T`$, the tree edges crossed by that split are exactly the common edges of the minimal subtrees spanning the sites of $`T`$ and of its complement. Their intersection is connected, possibly empty or a single node. At each leaf of a nonempty common edge subtree take the outward seven-bank across its incident edge. These banks are disjoint, and the physical cut splits each one. This includes the single-edge case, where the two outward banks are complementary.

A width-$`w`$ cut thus has at most $`\lfloor w/3\rfloor`$ leaves in its crossed subtree. A width-eight cut can cross seven-cuts only along a single path. At widths nine through eleven, three leaves require at least $`12-w`$ end banks where the cut isolates a doubly ported vertex inside that bank.

Bottom-up pairing in the inclusion tree pairs all the physical vertices and sends at most one vertex from any node to its parent. Every seven-bank has odd order, so it splits exactly one final pair. For any independently specified second perfect matching of the sites, the union of the two abstract matchings is a disjoint union of even cycles. Alternating signs along them gives a bisection with imbalance one on every seven-bank. It also satisfies the physical orientation test on all cuts of width below seven, which have a forest shore. This produces one signing passing every cut through width seven while leaving the second pairing free for wider cuts. [The two-pairing orientation test](PAIRING-THE-ODD-VERTICES-ACROSS-MINIMUM-ODD-CUTS.md#protecting-a-second-set-of-cuts).

## Six supports for small seven-banks in a minimum

For a seven-bank $`X`$ encode its physical boundary support by a graph $`A_X`$ on its seven labeled ports. An edge is the pair of minority positions in an extendible trace, up to reversing all signs. Write $`B_X`$ for its complement. Capping either bank at one vertex preserves four-edge connectivity. Wiring two ports at **different owners** and then capping the remaining five ports also preserves four-edge connectivity. In fact an ordinary shore of the cap can lose only two edges, only if it contains both owners. Such a proper shore of $`X`$ could formerly have had width at most five only if it was a singleton. The whole ordinary side now has width five.

Suppose $`pi,pj`$ are missing minority pairs and $`i,j`$ have different owners in $`X`$. Wiring $`i,j`$ leaves a five-pole missing minority $`p`$: its opposite wire ends would otherwise give one of the two forbidden original pairs on unwiring. Two copies of this nonfull five-pole give a nonfull four-pole with four-edge-connected cap on $`2|X|`$ ordinary vertices. Two copies of that four-pole plus two vertices yield a closed four-edge-connected graph without a three-flow. Thus $`n\le4|X|+2`$ by global vertex minimality. [Five-to-four conversion](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#two-conversions-from-five-ports-to-four). [Four-to-closed conversion](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md).

For $`|X|<(n-2)/4`$, each vertex of $`B_X`$ consequently has all its neighbors at one physical owner. Interchanging coowned port labels preserves every trace. Since there are at most two labels per owner, each connected component of $`B_X`$ is an isolated vertex, a single edge, a three-vertex path or a four-cycle. Indeed bad adjacencies between distinct owner classes form a complete bipartite graph on those two classes, with no other bad edges incident there. A bad adjacency within one class is an isolated edge.

There are at most two isolated vertices in $`B_X`$. The support of the opposite bank is contained in $`B_X`$ on the matched labels, since a common trace would extend to a flow on $`G`$. With three isolated labels, two have different owners in that opposite bank. Wire those two there and cap the five remaining ports. A flow in this smaller four-edge-connected graph would give an opposite-bank minority pair containing exactly one of the wired labels, which is impossible. The component orders of $`B_X`$ must therefore be among

```math
   4+3,\quad4+2+1,\quad3+3+1,\quad3+2+2,\quad
   3+2+1+1,\quad2+2+2+1 .
```

Each list specifies a single abstract support graph. Banks of the same abstract support have the same order in a globally minimum obstruction: a relabeled copy of the smaller could replace the larger, preserving four-edge connectivity since both retained interiors are bridgeless, and a three-flow would lift. This yields the six orders and the depth bound for small banks. For all seven-banks the same splice bounds chain length by the previously obtained $`1042`$ nonempty proper support types. [Support comparison for physical seven-port splices](SPLICING-AND-TRANSPORT-ACROSS-TIGHT-SEVEN-CUTS.md#removing-a-physical-interval).

The tree can still have many disjoint small banks of one type. The argument supplies no general signing that controls every wider cut.

## Directed paths in every opposite cap

Keep a bank $`X`$ below the order threshold, and contract it to a single vertex $`v`$ to form the opposite cap $`H`$, deleting the resulting loops. The cap is smaller and four-edge-connected, hence has a modulo-three orientation. All such orientations have the following restrictions at the seven-valent root. Reverse the whole orientation if needed so that the root has five outgoing and two incoming edges. Write $`i,j`$ for the incoming labels and $`P`$ for the five outgoing labels. Since the cap and $`X`$ have disjoint supports, $`ij`$ belongs to $`B_X`$.

A directed cycle through the root can be reversed. If it uses incoming $`i`$ and outgoing $`k`$, the new minority pair is $`jk`$ and therefore belongs to $`B_X`$. The cycle using incoming $`j`$ has the corresponding restriction with $`i`$ in its place. At most $`\deg_{B_X}(i)+\deg_{B_X}(j)-2\le2`$ outgoing edges can be on directed root cycles. **At least three of the five outgoing edges lie on no directed cycle in every orientation.** In particular the smaller flowable cap has circular flow number exactly three by the strong modulo-three orientation characterization. [Han, Lai, Li and Wu, *Contractible graphs for flow index less than three*, Theorem 2.2](https://doi.org/10.1016/j.disc.2020.112073).

In $`H-v`$, take all vertices reachable from the heads of the outgoing edges on no root cycle. This set $`R`$ is successor-closed even in $`H`$, since otherwise one of these edges could return to the root. It contains the heads of precisely those outgoing root edges and the tails of neither incoming edge. Every vertex in $`R`$ has positive outdegree and hence $`R`$ contains a directed cycle. Its physical cut consists only of incoming edges in $`H`$ and has width divisible by three by conservation. The same cut in the original graph has a cycle in $`X`$ on the other shore. Its width is therefore at least nine.

There is a second obstruction at **every** ordinary target $`z`$. Take directed paths starting with distinct edges of $`P`$, staying off the root thereafter and ending at $`z`$. No four such paths can be edge-disjoint. Otherwise reverse any three of them. At their two endpoints the net change of integer divergence is a multiple of three and at all internal vertices it vanishes. The two outgoing edges omitted by the three reversals become the new minority pair. As the omitted edge varies among the four original paths, this forces four neighbors of the fifth label in $`B_X`$.

Furthermore, for each $`z`$ there is a label $`p_z`$ of $`P`$ such that **every triple** of edge-disjoint paths to $`z`$ uses $`p_z`$. When no triple exists, take any label. Otherwise the subsets of $`P`$ routable to $`z`$ form a matroid of rank three. For example, give each label a distinct source arc, use the ordinary arcs at capacity one and apply the augmenting-path argument for integral flows. If one independent set is smaller than another, put their union of source arcs into the network and augment from the smaller flow. A simple augmenting path starts with an unused source arc and cannot cancel any previously used source arc. This proves the exchange axiom. The complementary pairs of routable triples are the bases of the dual rank-two matroid. Its nonloops split into parallel classes, with an edge for every pair from different classes. All those edges lie in $`B_X`$ by triple reversal. Since $`B_X`$ has no triangle and has maximum degree two, there are precisely two nonempty classes, each of size at most two. One of the five labels is therefore a dual loop, proving the assertion. Equivalently, the directed network from the five ports to each target has a separating cut of capacity at most three. After omitting a suitable single port, it has one of capacity at most two. These capacities count arcs in the separating direction.

## A physical cut outside the discarded bank

Let $`\tau(H)`$ be the fewest edges whose deletion makes the opposite cap bipartite. Some proper cyclic cut has a proper shore contained in the exterior and physical width at most $`3\lceil4\tau(H)/5\rceil`$. This bound excludes all the edges internal to the discarded bank from the bipartization parameter.

For the proof, consider any loopless connected graph with one vertex of degree seven and all others of degree five. It has even order. Choose a maximum cut with the larger class first, breaking a tie arbitrarily. Write $`a,b`$ for the two internal edge counts, $`2r`$ for the class-size difference and $`s=1`$ or $`-1`$ according as the seven-valent root lies in the first or second class. Degree sums give $`a-b=5r+s`$. Each vertex has at most two same-color incidences, except the root which can have three. When $`r\ge1`$, the first class has at least $`4r`$ internal edges. Greedily selecting disjoint edges there discards at most four per choice, so there is a matching of size $`r`$. Move one nonroot endpoint of each of its edges to the other class, obtaining a bisection. For $`r=0`$ keep the existing cut. The first class now has at most $`a-r`$ internal edges. Its internal edge count exceeds that of the second by exactly $`s`$, again by degree sums. Both counts are therefore at most

```math
 m=a-r+\frac{1-s}{2}\le\frac{4(a+b)+4}{5}.
```

Since $`a+b=\tau(H)`$, this gives $`m\le\lceil4\tau(H)/5\rceil`$. For each cut choose its shore omitting the root. If $`d`$ is its width and $`\Delta`$ is the difference of its color counts, the signed sum of degrees gives $`5|\Delta|\le2m+d`$. The complementary shore has the same absolute imbalance. Every forest shore on $`u`$ vertices and $`c`$ components has width at least $`3u+2c`$, including when it contains the root. Thus all forest cuts satisfy $`3|\Delta|<d`$, and so does every cut of width greater than $`3m`$. If every cyclic cut had this greater width, the integral outdegree orientation theorem would realize the divergences $`+3,-3`$ of the bisection with strict cut inequalities, giving a strongly connected modulo-three orientation. The preceding root-cycle obstruction rules this out in $`H`$. The cyclic shore avoiding its root is proper in the exterior and has the same physical width in the original graph. [Signed degree estimates and the orientation criterion](CYCLIC-EDGE-CONNECTIVITY-AND-EDGE-BIPARTIZATION-IN-QUINTIC-GRAPHS.md#strict-and-weak-cut-conditions).

Neither the directed capacity bound nor the undirected bound controls the order of the exterior when its bipartization number is unbounded.
