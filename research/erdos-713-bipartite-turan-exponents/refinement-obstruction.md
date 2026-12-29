# Limits of refining a sparse support graph

**Partial result toward Erdős #713.** A size-amplification construction that only spreads edges across the existing adjacency pattern of a growing sparse graph cannot reach the known lower bound for the [mixed quadrilateral chain](mixed-side-counterexample.md). This holds even if the bipartite graph replacing each individual edge is chosen independently and need not be a complete blow-up or a tensor product.

Let $F$ be a simple graph on $n$ vertices. An $r$-fold refinement of $F$ has one independent set of $r$ vertices over each vertex of $F$. Edges between two sets are allowed only when their vertices of $F$ are adjacent. Let $H$ be the mixed quadrilateral chain. For every $H$-free $r$-fold refinement $G$,

```math
 e(G)\le \left\lfloor\frac{4r}{3}\right\rfloor e(F)
 +\sqrt{2}\,r^{3/2}\sum_{u\in V(F)}\sqrt{d_F(u)}+O(nr).
```

The absolute constant in the error term is independent of $F$ and $r$. The structure that yields the first term is a disjoint union of single edges and two-edge stars between each pair of sets. Each two-edge star has paired leaves and a singleton center.

## Cleaning each set of the refinement

Apply the [paired-vertex reduction](paired-vertices.md) to $G$ at cost $O(nr)$ edges. It yields a partition into matched pairs and singleton vertices. Every quadrilateral uses one matched pair and two singletons. Two vertices from different groups therefore have at most two common neighbors. Three common neighbors would put two of them in distinct groups, and they would give a quadrilateral without a matched pair. There are no edges inside a matched pair.

A matched pair can have at most one common neighbor that is itself matched. In fact if it has two common neighbors and one is matched, the resulting quadrilateral uses at least three matched vertices, which is forbidden. Delete one edge at such a common neighbor whenever it exists, costing at most one edge per pair. Deletion preserves the restrictions already obtained.

Fix the set $U$ over a base vertex $u$. At a vertex $v$ outside $U$, divide the neighbors of $v$ in $U$ into their groups. Keep a largest group, deleting the other $\ell_v$ neighbors in $U$. If there are $m_v$ neighbors and the group sizes are $m_i$, the number $\beta_v$ of unordered pairs of neighbors in different groups satisfies

```math
 2\beta_v=m_v^2-\sum_i m_i^2\ge m_v\ell_v\ge\ell_v^2.
```

Every pair of vertices of $U$ in different groups contributes to at most two of the counts $\beta_v$. Only the $rd_F(u)$ vertices over neighbors of $u$ can contribute. Consequently Cauchy–Schwarz bounds the number of edges marked for deletion by

```math
 \sum_v \ell_v\le \sqrt{rd_F(u)\cdot 4\binom r2}
 \le \sqrt 2\,r^{3/2}\sqrt{d_F(u)}.
```

Perform these markings for every base vertex, then delete their union. The resulting restriction is that each vertex has neighbors in at most one group in any one set. The degree of a vertex across a fixed pair of sets is at most two, and degree two requires a matched pair across from it. Such a center is a singleton, by the earlier deletion. Its leaves can have no other neighbor in the center's set, because that would require two neighbors in different groups there. The two-edge star is therefore a whole component. Every remaining nontrivial component is a single edge. Every component uses at least $3/2$ vertices per edge. The two sets have $2r$ vertices together, which proves the floor bound on the edges over one base edge. Summing and restoring deletions proves the assertion.

## Consequence for size amplification

If $F$ is itself $H$-free and $n\to\infty$, the [coupled degree bound](coupled-degree-count.md) gives $e(F)\le(\sqrt{7/6}/2+o(1))n^{3/2}$. Cauchy–Schwarz gives $\sum_u\sqrt{d_F(u)}\le\sqrt{2ne(F)}$. For every integer $r\ge2$ the ratio $\lfloor4r/3\rfloor/r^{3/2}$ is at most $4/(3\sqrt3)$, using the exact value for $r=2$ and $4/(3\sqrt r)$ otherwise. Thus, uniformly in integer $r\ge2$,

```math
 \frac{e(G)}{(nr)^{3/2}}
 \le \frac{4}{3\sqrt3}\cdot\frac{\sqrt{7/6}}{2}+o(1).
```

The coefficient is below $0.416$, whereas the [lower construction](paired-vertices.md#a-matching-inside-the-doubled-set) gives a coefficient above $0.518$ at all large sizes. A scalable near-best construction must use a different support, unequal fiber sizes, or a mechanism that places edges over nonedges of the old graph. The partial-duplication lower construction has unequal fibers of size one and two and is outside this obstruction. The argument leaves the leading limit for $H$ undetermined. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).

The general setup is related to Zarankiewicz problems on multipartite host graphs. The argument here uses the structure of quadrilaterals in the mixed-chain problem to bound arbitrary refinements of a sparse host. [Han and Zhao, multipartite Turán numbers](https://arxiv.org/abs/2405.16561)
