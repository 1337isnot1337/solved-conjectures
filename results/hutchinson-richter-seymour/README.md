# The width threshold for four-coloring Eulerian triangulations depends on the surface

[Issue #1494](https://github.com/1337isnot1337/solved-conjectures/issues/1494) · Lean and written proof · 11 December 2026

Hutchinson, Richter and Seymour prove that for **each fixed closed orientable surface** there is a threshold of representativity beyond which all Eulerian triangulations are four-colorable. Immediately after (1.2) on [page 226](https://web.math.princeton.edu/~pds/papers/coleul/paper.pdf#page=2) they ask whether the threshold can be uniform, suggesting 100 as a possibility. [Kotrbčík et al., §5](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=18) ask this again.

**Answer.** No absolute threshold works. Even requiring every vertex degree to be divisible by six, one can prescribe any width of at least three and any chromatic number of at least five simultaneously, in every sufficiently large genus. The threshold for four-colorability must grow at least logarithmically in the genus, even with a fixed bound on maximum degree.

**Lean status:** full for the theorem below and the negative answer, with only the standard axioms and no assumed theorem. The upper bounds are not formalized. [Scope, definitions and modules](FORMALIZATION.md)

The [upper bound](UPPER.md) gives a sufficient width of $`9000g^3`$ in genus g and improves this to $`O(g^2\log^2(2g))`$ using general Gaussian transference estimates. The [lattice and surface lemmas](PERIODS.md) support that argument. The construction below is independent of these upper bounds. See the [verification notes](AUDIT.md).

Here width means representativity, the minimum number of points at which an essential simple closed curve meets the embedded graph. Essential means not null-homotopic. In a triangulation the width is the minimum length of an essential graph cycle. Indeed, for a curve meeting the graph in finitely many points, choose one endpoint for each edge-interior hit and keep each vertex hit fixed. Homotope each intervening arc in its closed triangular face to the edge or vertex between the chosen corners. This gives a homotopic closed walk no longer than the number of hits. Splitting it at repeated vertices leaves at least one essential cycle. Conversely an essential graph cycle can be traced through its vertices, moving the open edges slightly into incident faces, with just one hit per vertex.

## Theorem

For integers $`k\ge 5`$ and $`r\ge 3`$, put $`d=\lceil 16k\log(2ek)\rceil`$, using natural logarithms. For **every** integer $`g\ge 9d^r`$ there exists a finite simple triangulation T of the closed orientable surface of genus g such that

```math
\mathop{\mathrm{rep}}(T)=r,\qquad
\chi(T)=k,\qquad
6\mid\deg_T(v)\quad(v\in V(T)),\qquad
\Delta(T)\le 24d+84.
```

The proof gives an embedding method for arbitrary high-girth graphs. It has three steps. Preserve the starting graph in an even-degree graph with one face, put six corners of that face at the same vertex, and fill it by a triangular grid that preserves all short essential distances.

## 1. A graph with large girth and prescribed chromatic number

We give the estimates for completeness, using the usual random graph and deletion argument of [Erdős](https://users.renyi.hu/~p_erdos/1959-06.pdf). Take

```math
N=4d^{r-1},\qquad p=d/N,\qquad s=\lceil N/(2k)\rceil .
```

In the independent-edge random graph on N vertices with edge probability p, the expected number of cycles of length below r is at most

```math
\sum_{i=3}^{r-1}\frac{d^i}{2i}\le \frac{d^{r-1}}{3}=\frac{N}{12}.
```

The inequality follows by summing a geometric series with ratio at most one half backwards, including the case of an empty sum. The expected number of vertices of degree above $`4d`$ is at most $`N/4`$ by Markov's inequality. The probability that the two counts together reach $`N/2`$ is thus at most $`2/3`$.

The probability of an independent set of size s is at most

```math
\binom Ns (1-p)^{\binom s2}
\le \exp\left(s\left(\log(2ek)-\frac{d(s-1)}{2N}\right)\right)
\le (2ek)^{-s}\lt 1/3.
```

Here $`s-1\ge N/(4k)`$. Choose an outcome avoiding both events and delete the high-degree vertices and one vertex per short cycle. More than half the vertices survive, with independence number less than $`N/(2k)`$. Thus the surviving graph needs more than k colors. Select an induced subgraph G minimal under vertex deletion subject to needing at least k colors. It is connected, has chromatic number exactly k since one vertex adds at most one color, and satisfies

```math
|V(G)|\le N,\qquad |E(G)|\le 2dN=8d^r,\qquad
\Delta(G)\le4d,\qquad \mathop{\mathrm{girth}}(G)\ge r.
```

## 2. An orientable embedding with one face

If G has even order add a single leaf, so the resulting connected graph J has odd order n. Write m for its edge count. For each edge of J keep the edge and add a separate path of length r between its endpoints, using fresh internal vertices. Call this graph H. It is simple, contains G as an induced subgraph, has all degrees even, and has girth at least r. Any cycle using a new internal vertex contains its whole path.

**One-face construction.** Start with a thickening of a spanning tree of J, a disk. Temporarily regard each added path as a second edge. Pair every original nontree edge with its second edge. The remaining second edges form a copy of the spanning tree. Pair them at shared endpoints, possible since their number $`n-1`$ is even. To see this, root the tree and work up from the leaves. At a vertex pair the unpaired child edges, using its parent edge for a final odd child if necessary. At the root the count is even.

Add one pair at a time, preserving an orientable thickening with one boundary circle. For a pair with common end v choose two consecutive tiny intervals on a free boundary arc at v. Choose the intervals at their other ends, also consecutive there if the other ends agree. Order the two attachments at v so that the pairs of intervals alternate around the circle. Attach the first band preserving orientation. It splits the boundary into two circles. The second, also attached preserving orientation, joins those circles. The boundary is again connected and the genus has increased by one. There is always free boundary at each vertex, and the attaching intervals can be made arbitrarily small.

Restore the subdivisions. Capping the boundary by a disk gives an orientable cellular embedding of H with one face. Its genus is the number of pairs,

```math
h=m-\frac{n-1}{2}\le 8d^r+1.
```

**Making six equal sides.** Choose a vertex v of G other than the neighbor of the possible new leaf. A one-face torus graph based at a vertex consists of two cycles with only that vertex in common, of lengths a and b at least r. Use the face word that goes around the two cycles in turn and then around their reverses in the same order. This is the usual subdivided square presentation of a torus. Its boundary walk has length $`2(a+b)`$.

Two orientable one-face embeddings can be joined at a vertex by identifying the chosen vertex disks along small free boundary intervals. This concatenates the walks, preserving one face and adding the genera. In particular we can insert a whole torus walk at a chosen occurrence of v.

First add $`g-h-6\ge0`$ of these torus graphs in a chain, each with both lengths r. Attach the first at v and each subsequent one at a fresh internal vertex of a cycle of the preceding graph. Let M be the resulting number of edges. The single boundary walk has length $`2M`$. Start it at v and set

```math
L=2M+4r.
```

Add six more torus graphs at v, consecutively at the chosen occurrence. Give the first lengths r and r, the other five lengths r and $`M+r`$. The old walk followed by the first new walk has length L. Each of the next five walks also has length L. This produces the desired genus g and a single face with six consecutive sides of length L, all side endpoints mapping to v.

Write B for the resulting embedded graph. It remains simple, of girth **exactly r** since the new cycles attach at cut vertices. Its degrees are even, at least two and at most $`8d+28`$. Indeed each chain attachment adds four at its chosen vertex, the six final attachments add 24 at v, and the doubling gave maximum degree at most $`2(4d+1)`$. At v the degree before the attachments was at most $`8d`$ by its choice. All other vertices of J receive no attachments. A k-coloring of G extends to B since we only add a leaf, paths of length at least two with given endpoint colors, and cycles with one given color.

## 3. A triangular lattice disk

Take a regular hexagon of side L in the unit triangular lattice with sides along lattice edges. Use all its unit triangles. Glue the perimeter to the unique facial walk of B, side by side, without identifying any interior points of the hexagon. This subdivides the capped disk, hence gives a triangular map on the same orientable surface.

**Distance fact.** If a lattice path of length less than L joins perimeter vertices, they can be joined on the perimeter with no more edges. In axial coordinates use the six unit steps

```math
\pm(1,0),\quad\pm(0,1),\quad\pm(1,-1)
```

and the region $`\max(|x|,|y|,|x+y|)\le L`$. Nonadjacent sides have mutual lattice distance at least L. For example, on the side $`x=L`$ one has $`-L\le y\le0`$ and $`0\le x+y\le L`$. The three nonadjacent sides have $`y=L`$, $`x=-L`$ or $`x+y=-L`$, respectively. Each coordinate function changes by at most one per step. The other cases follow by symmetry. On a single side or two adjacent sides the short perimeter route uses at most two consecutive lattice directions, both increasing the same signed coordinate function by one per step. So this route is geodesic.

**Simplicity.** A lattice edge between perimeter vertices can only be a perimeter edge. A lattice vertex in the interior cannot be adjacent to two different occurrences of the same boundary vertex. Otherwise the distance fact gives a closed subwalk of the boundary walk of length one or two. B has no loops or parallel edges, and an immediate reversal on a face walk would require a vertex of degree one. Hence no loops or multiple edges occur after gluing. All faces have distinct corners. Two triangles using the same three edges would exhaust a connected closed surface consisting of just two triangles, which is impossible here.

**Degrees.** Every interior vertex has degree six. A straight perimeter occurrence contributes two edges to the interior, a hexagon corner only one. A vertex of B of degree b occurs b times on the facial walk, once per sector. Thus its new degree is $`3b`$ unless it is v, where it is $`3b-6`$. These degrees are all divisible by six, and the maximum is at most $`24d+84`$.

**Width.** A simple essential cycle of length less than r cannot lie inside the open disk. Break it at its visits to B. Each excursion through the disk lifts to a path in the hexagon of length less than L. Replace it by the perimeter path from the distance fact, with the same two **occurrences** as endpoints. The replacement is homotopic relative to its endpoints in the disk before gluing. We obtain an essential closed walk in B of length less than r, impossible by the girth bound. Conversely a length-r cycle of B is essential. A simple separating cycle in B would have points of its unique open face on both sides, contrary to connectedness of that face. Thus the width is exactly r.

### Extending a coloring with five or six colors

Here is the extra step that makes the theorem work down to five colors. For seven or more colors one can simply color the interior in any order, since every interior degree is six.

First color the graph B up to the last six torus graphs, extending any k-coloring of G. Let c be the color of the neighbor immediately following v on the old facial walk, starting at the chosen occurrence. It differs from the color at v. On each of the twelve cycles of the final six torus graphs, give the first neighbor of v in the forward traversal color c. These are distinct fresh vertices. The coloring extends around each cycle since the rest is a path back to v of length at least two. In the torus word the last traversal is the reverse of the second forward cycle. Thus the neighbors immediately before and after **each of the six marked corners** both have color c, including at the join to the old walk. There is no prescription at unmarked occurrences of v.

Delete the perimeter of the lattice hexagon. The remaining graph is the plane triangular lattice disk of radius $`L-1`$. Remove from each vertex list the colors already used by its neighbors on the deleted perimeter. A vertex strictly inside the smaller hexagon keeps all k colors. A noncorner on its boundary sees two old perimeter neighbors. A corner sees three, consisting of the old corner and the two neighbors just given the same color. For instance $`(L-1,0)`$ sees $`(L,0)`$, $`(L,-1)`$ and $`(L-1,1)`$. Consequently every vertex of the new outer cycle has at least $`k-2\ge3`$ colors available.

Apply the boundary form of [Thomassen's five-list-color theorem](https://doi.org/10.1006/jctb.1994.1062). A plane near-triangulation is list-colorable when its interior lists have size at least five and its outer-cycle lists size at least three. In the formulation with two adjacent precolored boundary vertices, choose any two distinct allowed colors on a boundary edge first. This fills the disk compatibly with the chosen coloring of B. The induced copy of G forces the chromatic number to be exactly k.

## Consequences

Taking $`k=5`$ already answers the uniformity question. For instance, $`r=100`$ gives counterexamples to the specific suggested threshold. For all sufficiently large g take $`r=\lfloor\log(g/9)/\log d\rfloor`$. Any threshold guaranteeing four-colorability in genus g must be larger than r. Taking $`k=6`$ or $`k=7`$ gives logarithmic lower bounds for the thresholds guaranteeing five or six colors.

The [upper and lower estimates](GROWTH.md) give the order of the logarithm of the maximum chromatic number as a function of both genus and width. They do not give a logarithmic upper bound for the four-color threshold.

Grünbaum edge coloring is a different question. Four vertex colors suffice for it, but a high chromatic number alone never certifies a failure of the edge-coloring condition.

See the [source and scope check](SOURCES.md) for earlier results on high-width quadrangulations and the distinction between vertex and edge coloring.

The project is directed by Cinna Davis. OpenAI Codex developed the construction and the upper bound, then a second session checked the arguments and extended the construction to five and six colors. A later session wrote the [Lean proof](FORMALIZATION.md) of the construction. The upper bound is a written proof only. No external refereeing has been done. If you use this work, please credit its authors and the cited ingredients, and cite [Cinna Davis](https://itsdavis.com/) and this [specific proof](https://github.com/1337isnot1337/solved-conjectures/issues/1494).
