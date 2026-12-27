# Counting compatible orientations by cuts of a four-factor

This note concerns <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Let $H$ be a connected loopless 4-regular multigraph on $2k$ vertices, $k\ge1$, and $M$ a perfect matching on those vertices. Use separate copies of all edges.

Consider the orientations of $H$ with odd outdegrees. Call a vertex positive if its outdegree is three, negative if it is one. Write $\sigma_v=1,-1$ respectively. These signs sum to zero. An orientation is compatible if the endpoints of every edge of $M$ have opposite signs. It extends uniquely to an orientation of $H+M$ with four edges at each vertex agreeing in direction there, one of them in $M$. Simply orient $M$ from positive to negative. This yields a nowhere-zero 3-flow by the usual integer lifting.

## The formula

For each $X$ which is a union of pairs of $M$, let $Y$ be its complement. Write $c_X,c_Y$ for the numbers of connected components in the two induced subgraphs. Put $d=|\delta_H(X)|$. Form the $c_X$ by $c_Y$ binary matrix $A$ of the edge counts between components on opposite sides, reduced modulo two. Write $a,b$ for the binary column vectors of parities of the component orders on the two sides. Put $r=\mathrm{rank}_{\mathbb F_2} A$.

Set $m_X=0$ if either of the following systems is inconsistent. Otherwise take any solutions $u,v$.

```math
Av=a,\qquad A^{\mathsf T}u=b,\qquad
m_X=(-1)^{u^{\mathsf T}Av} 2^{c_X+c_Y-1-d/2-r}.
```

The sign is well-defined, since $u^{\mathsf T}Av=u^{\mathsf T}a=b^{\mathsf T}v$. In particular $m_X=m_Y$, and $m_{\varnothing}=m_{V(H)}=1$ with the empty matrix convention.

**Proposition.** The number of compatible orientations, counting the two global directions separately, is

```math
2^{k+1}\sum_X m_X .
```

To prove this, take a uniformly random odd orientation. There are $2^{2k+1}$ choices. After orienting all edges outside a spanning tree arbitrarily, work inward from its leaves to enforce each outdegree parity. The root parity follows since the total outdegree and number of vertices are both even.

The indicator of compatibility is $2^{-k}\prod_{pq\in M}(1-\sigma_p\sigma_q)$. Thus it suffices to show

```math
m_X=(-1)^{|X|/2}\mathbb E\prod_{v\in X}\sigma_v
=\mathbb E\,\mathrm i^{\sum_{v\in X}\sigma_v},
\qquad \mathrm i^2=-1 .
```

The second equality holds pointwise inside the expectation. Let $B$ be the bipartite multigraph formed by contracting the components on each side and discarding their internal edges. It is connected and every degree $d_j$ in $B$ is even. Give each of its edges a bit, one if it points from $X$ to $Y$ and zero otherwise. If the bits form a vector $z$, the exponent of $\mathrm i$ is $|z|-d/2$ by summing the divergences and dividing by two.

At vertex $j$ of $B$ the sum of incident bits modulo two must be

```math
t_j=|C_j|+d_j/2 \pmod 2 ,
```

where $C_j$ is the original component. Indeed its internal edge count is $2|C_j|-d_j/2$, and incoming and outgoing boundary counts have equal parity. Every assignment satisfying these constraints extends the same number of ways, by the spanning tree argument within each component. There are $2^{d-c_X-c_Y+1}$ such assignments since $B$ is connected.

To compute the expectation over these assignments, expand each parity indicator as $(1+(-1)^{t_j+\sum_{e\ni j}z_e})/2$. For a subset $U$ of the vertices of $B$ let $D$ be the size of its cut and $e_B(U)$ its number of internal edges. The contribution of this choice of nonconstant terms is

```math
2^{-d-1}(-1)^{\sum_{j\in U}t_j}
\mathrm i^{-d/2}(1+\mathrm i)^{d-D}(1-\mathrm i)^D
=2^{-d/2-1}(-1)^{\sum_{j\in U}|C_j|+e_B(U)}.
```

Here $D$ is even, and $D/2=\sum_{j\in U}d_j/2-e_B(U)$. Writing membership in $U$ as vectors $u,v$ on the two sides, the sum is therefore

```math
2^{-d/2-1}\sum_{u,v}(-1)^{u^{\mathsf T}a+b^{\mathsf T}v+u^{\mathsf T}Av}.
```

Summation over $u$ restricts $v$ to $Av=a$ and supplies a factor $2^{c_X}$. If this system is consistent, summing $(-1)^{b^{\mathsf T}v}$ on its solution space vanishes unless $b$ lies in the row space of $A$. Otherwise it gives $2^{c_Y-r}$ times the stated sign. This proves the formula.

## Restrictions on negative terms

A negative contribution requires a partition of $H+M$ into four odd sets $X_0,X_1,Y_0,Y_1$ with an odd number of edges between every two sets. Moreover every edge between $X_0,X_1$ and every edge between $Y_0,Y_1$ must belong to $M$, and all other edges between sets must belong to $H$.

Indeed split the components by their bits in $u,v$. Since $u^{\mathsf T}a=b^{\mathsf T}v=1$, the two selected unions have odd orders, as do their respective complements on each side. The edge count from $X_1$ to $Y_1$ is odd. All row and column sums of $A$ vanish modulo two, so the three remaining cross counts are also odd. On each side the matching pairs on that side give the required odd count between the two sets.

Suppose now that $H$ is 4-edge-connected. For a negative term each component has boundary at least four, hence $c_X+c_Y\le d/2$. Also $r\ge1$, so $|m_X|\le1/4$. Consequently, **if there are at most three unordered cuts into unions of matching pairs with a negative term, a compatible orientation exists**. Indeed the trivial unordered cut contributes one and all other terms total at least $-3/4$ after complementary choices are counted once. More generally it suffices that the sum of the magnitudes of the negative terms over unordered cuts be less than one.

If every cut of size four isolates one vertex, a negative term of magnitude $1/4$ requires all the components to be singletons. Thus $X,Y$ give the bipartition of $H$. There is at most one such unordered cut. All other negative terms have magnitude at most $1/8$, so six or fewer negative unordered cuts suffice under this stronger hypothesis. For example the value $-1/4$ really occurs when $H$ is the complete bipartite graph with four vertices in each class, the matching is internal to those classes, and $X$ is one entire class. Then $A$ is the all-ones matrix of rank one, and both right-hand sides are all ones.

The criterion does not bound the number of negative terms in general. Even a zero total for one prescribed matching would only rule out compatibility with that matching.
