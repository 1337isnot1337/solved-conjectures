# Repairing parity equations on a quartic bipartite graph

**Partial result for [#887](https://github.com/1337isnot1337/solved-conjectures/issues/887).** Let $G$ be a finite simple 4-regular bipartite graph. The sides have equal size $n$. Write $M$ for the $n\times n$ biadjacency matrix and $k$ for its nullity over the two-element field.

**Theorem.** If $k\le2$ then $G$ has a proper conflict-free 5-coloring. More generally, the same conclusion holds for any $k$ if on each side every odd set meeting every opposite neighborhood evenly has size greater than $10k-6$. The two sufficient conditions can be applied component by component.

This addresses the degree-four case of [Caro, Petruševski and Škrekovski, Conjecture 6.4](https://arxiv.org/abs/2203.01088). It follows the [parity approach discussed in the issue](https://github.com/1337isnot1337/solved-conjectures/issues/887) and is separate from the [two reserved colors test](https://github.com/1337isnot1337/solved-conjectures/blob/a5564eb81a03843736fa401d23f51fd2dc75406c/research/proper-conflict-free-coloring/RESERVED.md) and the results for large degrees and random regular graphs. The general degree-four question remains open here.

## The fifth color

Call a set on one side a **dependency** when every vertex on the opposite side has an even number of neighbors in it. These are the two binary kernels, each of dimension $k$. A dependency is odd when its cardinality is odd.

Choose centers on both sides at pairwise graph distance at least three. Require that every odd dependency meets the neighborhood of some opposite center. Give the centers color five. All vertices adjacent to a center now have a singleton color in their neighborhood.

For each side separately, take the rows of the corresponding biadjacency matrix indexed by vertices without a center neighbor, including the centers themselves. Solve the binary equations with these rows and right hand side all ones. An inconsistency would be a sum of an odd number of retained rows equal to zero, an odd dependency missed by all centers. The columns of opposite centers are zero on these rows. Thus we can use the solution bits on the other vertices, with colors one and two on one side and three and four on the other. Every retained row sees a split of one and three, and the coloring is proper.

## Nullity at most two

Work in a connected component. Each component has positive nullity since the whole side is a dependency, so each has nullity at most two. We keep $n$ for the side size in this component.

If $n$ is odd, on either side the odd dependencies consist of the whole side and possibly one more set $U$. If present, $U$ has at least three vertices since a singleton cannot be a dependency. Each opposite neighbor sees at most four of them. In fact **at least five choices of center** meet all odd dependencies. For $|U|=3$ there are six neighbors by evenness, and for $|U|\ge5$ use $|N(U)|\ge|U|$ by regularity. Without $U$ every vertex qualifies. Choose one center, then an opposite center avoiding its four neighbors.

If $n$ is even, on either side either there is no odd dependency or there are exactly two, complementary odd sets $U,V$. This follows since the whole side is an even dependency. Call a vertex opposite this partition mixed if it meets both parts. It has two neighbors in each. Some mixed vertex exists by connectivity. One mixed center suffices to hit the two sets.

If both sides need centers, choose one mixed center $x$ first. If all mixed candidates opposite $x$ are adjacent to it, let $b$ be their number, so $1\le b\le4$. Let $U,V$ be the partition on the side containing $x$. The number of opposite vertices with all neighbors in $U$ is $|U|-b/2$ by counting incidences. This number is positive since $|U|\ge3$, hence $|U|\ge5$ by simplicity and oddness. At most $4-b$ such vertices are adjacent to $x$. Since $5-b/2>4-b$, choose one avoiding $x$, and do the same for $V$. The two new centers have disjoint neighborhoods and are both nonadjacent to $x$. This completes the exceptional case.

For example, take two copies of the residues modulo $n\ge5$ and join $i$ on the left to $i,i+1,i+2,i+3$ on the right. A kernel vector repeats every four positions by subtracting consecutive equations. For odd $n$ the nullity is one. For $n\equiv2\bmod4$ the nullity is two and both parity classes are odd dependencies. In both families the unmodified all-ones systems are inconsistent on **both** sides.

## Larger nullity

Choose centers to hit the odd dependencies on one side first, then on the other. At any stage the dependencies disjoint from the neighborhoods of the centers chosen to hit them form a subspace. If an odd one $U$ remains, selecting a center adjacent to $U$ strictly lowers this dimension. Thus at most $k$ centers per side will be needed.

Suppose $t\le k-1$ centers have already been chosen on the side opposite $U$. They miss $U$. Each rules out at most twelve other candidates by a common neighbor. Each such candidate sees at least one vertex outside $U$, hence at most **two** in $U$ by evenness. There are also at most $k$ centers on the side of $U$, each excluding four candidates by adjacency. Thus excluded candidates receive at most $24t+16k$ edges from $U$. But $4|U|>24(k-1)+16k$ by hypothesis. Some admissible choice remains, proving the claim.

## Checks

Run `python3 research/proper-conflict-free-coloring/check_bipartite.py` from the repository root. The [checker](check_bipartite.py) solves the retained systems and checks properness and every singleton directly on example families. This is a written proof with finite diagnostics, without Lean verification.
