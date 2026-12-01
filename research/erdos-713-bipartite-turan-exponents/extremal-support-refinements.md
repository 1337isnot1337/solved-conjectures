# Refinements of asymptotically extremal quadrilateral-free supports

**Partial result toward Erdős #713.** Let $H$ be the [mixed quadrilateral chain](mixed-side-counterexample.md). Suppose $F_N$ is an $N$-vertex quadrilateral-free graph with $(1/2+o(1))N^{3/2}$ edges. Replace each vertex by an independent set of between one and $K$ vertices, for a fixed $K$, and allow edges between two sets only if their base vertices are adjacent. If the resulting $n$-vertex graph $G$ is $H$-free, then

```math
 \frac{e(G)}{n^{3/2}}
 \le \frac{1+2r-r^2}{2(1+r)^{3/2}}+o(1),\qquad r=\sqrt{10}-3.
```

This is the existing lower coefficient, about $0.51803$. It is attained asymptotically by the [partial duplication construction](paired-vertices.md#a-matching-inside-the-doubled-set) with $K=2$. Thus bounded variation in the fiber sizes, and arbitrary choices for the edges over each base edge, cannot improve that construction on an asymptotically extremal $C_4$-free support. The theorem leaves open the use of less dense but nonuniform supports and the existence of the unrestricted leading coefficient.

## Exact packing over one support edge

There is a wider local construction on any $C_4$-free support. In fiber $i$ designate $x_i$ pairs and $y_i$ singleton vertices, with $s_i=2x_i+y_i$. Over each support edge $ij$ put a disjoint union of ordinary edges and two-edge stars with paired leaves and a singleton center. These choices can be made independently on each support edge. A quadrilateral must have repeated opposite images in the support, since adjacent images differ and the support is $C_4$-free. Each such opposite pair is a designated pair and its two common neighbors are singleton centers. Hence the resulting graph belongs to the [paired class](paired-vertices.md#all-remaining-quadrilaterals-have-one-matched-pair), and is $H$-free.

The maximum number of edges over $ij$ in this construction is exactly

```math
 L_{ij}=\min\{s_i+\min(x_j,y_i),\ s_j+\min(x_i,y_j)\}.
```

If there are $u$ stars with leaves on side $i$ and $v$ stars with leaves on side $j$, their edge contribution is $2u+2v$. The remaining vertices can support a matching of size $\min(s_i-2u-v,s_j-u-2v)$. The sum is $\min(s_i+v,s_j+u)$, which increases in each of $u,v$. The largest possible $u=\min(x_i,y_j)$ and $v=\min(x_j,y_i)$ can be chosen together because paired vertices and singleton vertices are disjoint. This proves the formula.

## Cleaning an arbitrary refinement

The [refinement obstruction](refinement-obstruction.md) used equal sizes. Its cleanup also works with unequal sizes. Apply the paired-vertex reduction and remove any common neighbor of a matched pair that is itself matched, as in that proof. The cost is $O(n)$. For the fiber over $i$, at most $K d_{F_N}(i)$ external vertices can have neighbors in it. At each external vertex keep only its neighbors from one group of the fiber. Counting pairs of neighbors from different groups as in the equal-size proof bounds the number of marked edges at this fiber by

```math
 \sqrt{4\binom{s_i}{2}K d_{F_N}(i)}.
```

Therefore all the deletions cost $O_K(N+\sum_i\sqrt{d_{F_N}(i)})=O_K(N^{5/4})$. The second inequality uses Cauchy–Schwarz and $e(F_N)=O(N^{3/2})$. Over each support edge, each remaining component is a single edge, a two-edge star of the prescribed form, or an isolated vertex. Pairs split between fibers may reduce the possible star counts. For the upper bound it suffices to use the following estimates depending only on sizes $s,t$.

- When $s=t=1$, the edge count is at most one.
- When precisely one of $s,t$ is one, the edge count is at most two.
- When both $s,t\ge2$, the count is at most $s+t-2$. The star forest bound is $\lfloor2(s+t)/3\rfloor$. It implies the claim directly for $s+t\ge6$, and gives the required bounds of two and three when $s+t$ is four and five.
- For all $s,t$, the star forest bound gives at most $2(s+t)/3$.

## Mixing of the support

For the adjacency matrix $M$ of $F_N$, each off-diagonal entry of $M^2$ is zero or one. By convexity of degrees, $\sum_v d(v)(d(v)-1)=(1+o(1))N^2$, so only $o(N^2)$ off-diagonal entries are zero. Also $\sum_v(d(v)-\sqrt N)^2=o(N^2)$, by the degree moment upper bound and the given edge count. In particular the maximum degree is $o(N)$. If $J$ is the all-ones matrix, the off-diagonal part of $M^2-J$ has Frobenius norm $o(N)$ and the diagonal part has operator norm $o(N)$. Thus $\lVert M^2-J\rVert_{op}=o(N)$. On vectors perpendicular to the constant vector this gives $\lVert Mv\rVert=o(\sqrt N)\lVert v\rVert$, while on the constant vector the stated variance bound gives the corresponding degree approximation. Therefore

```math
 \lVert M-N^{-1/2}J\rVert_{op}=o(\sqrt N).
```

In particular, the number of ordered support edges from any vertex set $U$ to any vertex set $V$ is $|U||V|/\sqrt N+o(N^{3/2})$, uniformly in the sets. This argument applies to every asymptotically extremal $C_4$-free support. For background on the exact polarity construction, see [Füredi and Simonovits](https://arxiv.org/abs/1306.5167).

## Optimizing the sizes

Let $S$ be the size of a uniformly chosen fiber, let $T$ be an independent copy, and put $\mu=\mathbb E S=n/N$, $t=\mathbb P(S\ge2)$ and $u=\mathbb E[(S-2)_+]$. Thus $\mu=1+t+u$. Apply mixing to each of the finitely many pairs of size classes. The cleaned edge count, divided by $N^{3/2}/2$, is bounded by the mean local edge bound for $S,T$, with error $o(1)$. The first three local estimates give

```math
 1+2t-t^2+2tu=1+2\mu t-3t^2
```

as an upper bound for that mean. The baseline is two unless both fibers are singletons. When both fibers have size at least two, the expected extra contribution from $S-2$ and $T-2$ is at most $2tu$. Independently, the fourth estimate bounds the mean by $4\mu/3$.

For $1\le\mu\le3/2$, the quadratic $1+2\mu t-3t^2$ is increasing up to $\mu/3$, and $t\le\mu-1\le\mu/3$. Its maximum thus occurs at $u=0$, giving the coefficient $(1+2r-r^2)/(2(1+r)^{3/2})$ with $r=\mu-1$. Differentiation gives its unique maximum at $r=\sqrt{10}-3$. For $3/2\le\mu\le2$, the unrestricted quadratic maximum is $1+\mu^2/3$. After dividing by $2\mu^{3/2}$ this decreases on the interval, and is below $0.477$ at $\mu=3/2$. For $\mu\ge2$ the star forest estimate gives $2/(3\sqrt\mu)\le2/(3\sqrt2)<0.472$. This proves the claimed bound on the normalized edge count, with all deleted edges contributing $o(n^{3/2})$.

The argument also forces the size distribution of any sequence attaining this coefficient within the refinement class. The strict maximum gives $\mu\to1+r$. In that range, the loss in the quadratic bound relative to $t=\mu-1$ is $u(3-\mu-3t)$, whose coefficient stays bounded below by a positive constant. Hence $u\to0$, and all but $o(N)$ fibers have sizes one and two, in proportions tending to $1-r$ and $r$. Moreover all but $o(N)$ size-two fibers must be designated pairs, and all but $o(N)$ size-one fibers must be singleton groups in the cleaned graph. Otherwise mixing gives a positive fraction of the size-one–size-two support edges with a wrong group on one side. Each of those edges can support only one edge in the cleaned graph, making the bound strict by a constant amount.
