# A grid exterior can be reconstructed from its triangles

**Research result, 12 December 2026.** Consider a Conway graph with a distinguished induced three-by-three rook grid. Keep only the remaining 90 points and the triples forming triangles entirely on them.

**Claim.** The resulting abstract triple system determines the whole graph, up to naming the grid points. It does not need nine prescribed groups of ten or the edges that still belong to triangles through the grid. In particular there is no freedom to switch those missing edges alone. This does not guarantee that such a triple system exists or that a hypothetical graph contains a grid.

## The test

Let $D$ be the simple graph given by the union of the edges of the retained triples. Set

```math
F(x)=\{y\ne x:(D^2)_{xy}=0\}.
```

The unique missing neighbor $m(x)$ of $x$ is the unique minimizer on $F(x)$ of $`(D^3)_{xy}`$. In fact it has value $`13-\lvert F(x)\rvert`$ and all other candidates have value at least 12.

To use the criterion on proposed data, form this matching, rejecting any failed test or inconsistency. Add it to $D$ and apply the [degree-13 reconstruction](EXTREMAL.md#degree-13). Check the entire resulting adjacency and that deletion of the designated grid leaves the proposed triples. The minimization alone is a necessary test.

## Which pairs have no two-step walks?

Each exterior point sees exactly one grid point by [the grid argument](EXTREMAL.md#degree-13). The group of ten seeing a grid point $i$ induces a perfect matching. Let $M$ be the union of the nine matchings, and write $`B=D+M`$ for the exterior graph. Each point lies on six exterior triangles, so $D$ is 12-regular and there are 180 triples. There are no $D$-edges within groups.

Let $R$ denote the grid adjacency. For $i\ne j$ each point in group $i$ has $`2-R_{ij}`$ neighbors in group $j$, as follows by counting common neighbors with the grid point $j$.

Every edge of $D$ has a common neighbor in $D$. A matched pair has its unique common neighbor in the grid. Two distinct points in the same group that are not matched have exactly one common neighbor in $D$, since their other common neighbor is their grid point and they have no common neighbor in their own group.

Consequently $F(x)$ consists of $m(x)$ and possibly points $y$ of other groups nonadjacent to $x$ whose two common neighbors with $x$ are $m(x)$ and $m(y)$. These are exactly the other groups' points satisfying

```math
m(y)\in N_D(x),\qquad y\in N_D(m(x)).
```

Indeed, these conditions preclude adjacency of $x,y$, since $m(y),y$ already have their common neighbor in the grid. The same argument precludes adjacency of $m(x),m(y)$. The two indicated common neighbors exhaust the allowance. Thus

```math
\lvert F(x)\rvert-1=(DMD)_{x,m(x)} .
```

## The middle edge of a three-step walk

Extend $D$ by zeros to the grid and set $X=A-D$ for the full graph $A$. Each exterior row of $X$ consists of the mate and the grid neighbor. Expanding $`(A-X)(A+I)(A-X)`$ with $`A^2+A=12I+2J`$ on the exterior block gives

```math
D^3+DMD+D^2=12D-12M+20J+\left.X(A+I)X\right|_{\rm exterior}.
```

The constant 20 is $`2\cdot14-2\cdot2-2\cdot2`$. For a matched pair the final term is four because its two selected sets are $`\{i,m(x)\}`$ and $`\{i,x\}`$, contained in a single triangle. Thus

```math
(D^3)_{x,m(x)}=12-(DMD)_{x,m(x)}=13-\lvert F(x)\rvert .
```

For another candidate $`y\in F(x)`$ in group $j$ with $x$ in group $i$, the final term equals $`R_{ij}`$. The two mates are nonadjacent, and neither sees the other's grid point. Hence $`(D^3+DMD)_{xy}=20+R_{ij}`$.

A walk counted by $DMD$ must use a matched pair in a single group outside $i,j$. Since $M$ is a matching, that group can contribute at most the smaller of the two available degrees. Thus

```math
(DMD)_{xy}\le\sum_{h\notin\{i,j\}}\min(2-R_{ih},2-R_{jh})=8+R_{ij}.
```

There are seven possible groups. Each contributes at most one plus an extra one when $h$ is nonadjacent to both grid points. There are $`1+R_{ij}`$ such groups in the rook graph. We conclude $`(D^3)_{xy}\ge12`$. When there is another candidate, the mate's value is at most 11. This proves the claim.

The [finite checker](extremal.py) computes the capacity bound for all grid pairs. The distinction from the [84-point case](README.md#before-the-labels-are-known) is essential. Here the missing edges stay inside groups and form a perfect matching. On 84 vertices the missing edges form a two-factor and the group capacity argument above does not apply.

## A second recovery by taking a kernel

The real kernel of $D$ alone also recovers the nine groups. Two vertices are in the same group if and only if every vector in $`\ker D`$ has equal entries there.

Indeed, the subspace of vectors constant on each group and its orthogonal complement $W$ are invariant under both $M$ and $B$. On $W$ we have $`B^2+B=12I`$. Thus $`\lVert Bv\rVert\ge3\lVert v\rVert`$ on $W$. Subtracting $M$ leaves $`\lVert Dv\rVert\ge2\lVert v\rVert`$ there. On the group-constant subspace $D$ acts by $`2J-2I-R`$, whose kernel is the four-dimensional space of three-by-three arrays with all row and column sums zero. This follows by writing the rook adjacency as the sum of the row sum and the column sum at each position minus twice the entry there. All kernel vectors have total sum zero by regularity.

Such arrays distinguish any two grid positions. One can choose a two-by-two subgrid through the first position omitting the second and give it alternating signs, with zeros elsewhere. This proves the test. Within each recovered group $m(x)$ is the only other vertex sharing no $D$-neighbor with $x$.
