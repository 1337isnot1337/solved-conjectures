# Gluing on both sides can increase the leading coefficient

**Partial result toward Erdős #713.** This disproves a potential reduction by exact coefficients. The conjecture asks whether an asymptotic coefficient exists for each fixed bipartite graph.

Let $H$ consist of a central $C_4$ with one $C_4$ attached at each of two adjacent vertices. Each attached cycle has three new vertices. Then

```math
\liminf_{n\to\infty}\frac{\mathrm{ex}(n;H)}{n^{3/2}}
\ge \frac{221}{392}\left(\frac{14}{15}\right)^{3/2}>\frac12.
```

Every block of $H$ is a $C_4$, whose coefficient is $1/2$. The same lower bound holds for any fixed connected graph made by gluing $C_4$ blocks at single vertices with an articulation vertex in each of its bipartition classes.

## Construction

Take a $C_4$-free simple graph $F$ on $N$ vertices with $(1/2+o(1))N^{3/2}$ edges. Such graphs exist at every sufficiently large $N$ by the classical quadrilateral asymptotic. Choose a set $X$ of $m=\lfloor N/14\rfloor$ vertices, and put $Y=V(F)\setminus X$. Keep the edges within $Y$. Replace each $x\in X$ by two nonadjacent vertices with the same neighbors in $Y$, and discard all edges within $X$. Write $G_X$ for the resulting graph on $N+m$ vertices and call the two vertices over $x$ twins. [Füredi, New asymptotics for bipartite Turán numbers](https://doi.org/10.1006/jcta.1996.0067)

Every quadrilateral in $G_X$ uses one pair of twins and two vertices of $Y$. Indeed, project the quadrilateral to $F$. Four different images would give a quadrilateral in $F$. Adjacent vertices have different images, so a repeat must occur on an opposite pair and that pair consists of twins. Both neighbors of this pair lie in $Y$ and have distinct images.

In any connected union of quadrilateral blocks, all edges lie on quadrilaterals. In an embedding into $G_X$, each such edge therefore joins a vertex over $X$ to a vertex of $Y$. The bipartition of the union agrees globally with the two types, up to interchange. An articulation vertex over $X$ would have to use its unique twin in every quadrilateral block containing it. Two blocks containing that articulation have no other common vertex, which makes the embedding impossible. A union with an articulation in both classes therefore cannot appear in $G_X$.

## Edge count

Take $X$ uniformly among the $m$-subsets. An edge with two endpoints in $Y$ contributes once, an edge meeting $X$ in one vertex contributes twice, and an edge inside $X$ contributes zero. Hence

```math
\mathbb{E}[e(G_X)]
=e(F)\frac{(N-m)(N-m-1)+4m(N-m)}{N(N-1)}.
```

With $p=m/N$, the multiplier is $1+2p-3p^2+O(1/N)$. Some $X$ has at least this expectation. At $p=1/14$, the multiplier tends to $221/196$ and $(N+m)/N$ tends to $15/14$. The resulting coefficient is the one in the statement. To check it against $1/2$, square the ratio and use $221^2=48841>47250=14\cdot 15^3$. Consecutive values of $N+\lfloor N/14\rfloor$ differ by at most two, so adding isolated vertices gives the lower bound for all sufficiently large $n$. Every vertex of the forbidden union belongs to a cycle, so the new isolates create no copy.

## Consequence for the research route

[One-sided gluing](one-sided-gluing.md) gives equality of leading coefficients when all articulation vertices lie in one class and the blocks are quadrilaterals. The construction here shows that a reduction to the maximum block coefficient cannot handle bipartite graphs in general. Edge-realization constructions and the existence of a limiting coefficient for the mixed-side graph remain separate questions. [Dong–Gao–Liu's order-of-growth gluing theorem](https://arxiv.org/abs/2501.12953) concerns the growth order.
