# Four common color neighborhoods in every large counterexample

This extends the [pair restrictions](README.md) for [Erdős–Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7), [Erdős 811](https://www.erdosproblems.com/811), [issue 1827](https://github.com/1337isnot1337/solved-conjectures/issues/1827). The [six-color analysis of 6l5uar](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L384-L421) identifies a split into two triples at pairs with unusually few color agreements. We count how often **different splits must coincide at the same pair**.

**Theorem.** Put $n=6d+1$ with $d\ge300$. Suppose each vertex of $K_n$ has degree $d$ in each of six colors, and there is no rainbow $`K_{2,3}`$. There are at least $n^2/4000$ ordered pairs of distinct vertices $x,y$ such that in at least four colors the neighborhoods of $x$ and $y$ agree outside $`\{x,y\}`$. In particular there is a fixed set of four colors and a set of at least $1+n/15000$ vertices with this property for every pair in the set.

Thus for any vertex outside this set, either all its edges into the set have one common color among the four, or they use only the two remaining colors. The same alternatives hold for the internal edges as a whole. This allows variation in the two remaining colors and leaves the general problem open.

## The matrix of a pair

Use all ordered pairs, **including the diagonal**, with uniform expectation $E$. For colors $i,j$ let $A_i$ be the symmetric zero-diagonal adjacency matrix of color $i$ and put

```math
 B_{ij}(x,y)=\frac{(A_iA_j)_{xy}}{d},\qquad
 h(x,y)=\sum_i B_{ii}(x,y).
```

Here $dh$ counts common neighbors at which the two colors agree. Every row and column sum of $B$ is 1 except that, for $x\ne y$, the row and column of the edge color have sum $1-1/d$. In particular $0\le h\le6$ and $Eh=6d/n$.

Draw a graph on the six colors with an edge $ij$ when $i\ne j$ and $B_{ij}+B_{ji}>0$. A perfect matching would give the three required common neighbors, necessarily distinct since each witnesses only one unordered color pair. For $x=y$ the graph is empty.

Let $k=k(x,y)$ count unordered partitions into two triples with no edge crossing. We need two bounds.

1. If $k=0$, then $h\ge1-1/d$.
2. For every pair, $`\sum_{ij}B_{ij}^2\ge5/3-2/d`$.

Indeed, by [Tutte’s perfect matching theorem](https://doi.org/10.1112/jlms/s1-22.2.107), deleting some $s$ colors leaves at least $s+2$ odd components, by parity. Hence $s\le2$. For $s=0$ there is an isolated color or two triples. For $s=1$ there are at least two isolated colors after deletion. For $s=2$ all four remaining colors are isolated after deletion. In each case other than two triples, the isolated rows can send off-diagonal mass only to the deleted columns, whose total capacity is at most $s$. This proves the first bound.

For the second bound, let $r_i$ be one plus the degree of color $i$. By Cauchy–Schwarz the sum of squares is at least $`\sum_i 1/r_i-2/d`$, allowing for the one possible deficient row. An isolated color gives a reciprocal sum of at least $1+5/6$, and two triples give at least $6/3$. When $s=1$, two isolated rows after deletion have $r_i\le2$, and the other four have $r_i\le6$. When $s=2$ the bound is $4/3+2/6$. All suffice.

Symmetry gives the following identity by counting the same colored four-cycles with repetitions allowed and changing the opposite pair used as roots.

```math
 E h^2
 =\frac{1}{n^2d^2}\sum_{i,j}\mathop{\mathrm{tr}}(A_i^2 A_j^2)
 = E\sum_{i,j} B_{ij}^2
 \ge \frac53-\frac2d.
```

Indeed $`\sum_{x,y}(A_iA_j)_{xy}^2=\mathop{\mathrm{tr}}(A_j A_i^2 A_j)`$. No commutativity of the color matrices is required.

## Counting all splits

For a partition $P$ into two triples, merge colors within each side to form a binary coloring. Write $x\sim_P y$ when these binary rows agree outside $`\{x,y\}`$. This is an equivalence relation. For distinct $x,y,z$ with $x\sim_P y$ and $y\sim_P z$, testing the two equalities at the third vertex makes the triangle monochromatic in the binary coloring. All other coordinates agree by transitivity of equality. The same observation gives monochromatic internal edges in each class.

Fix a class $C$ of size $m$. At a vertex $z$ outside $C$, the edges to $C$ use at most three colors. At $z$ inside $C$, the edges to the other members likewise use at most three. The sum of the squared color counts at $z$ is therefore at least $m^2/3$ or $(m-1)^2/3$, respectively. These squares count ordered pairs in the class agreeing at $z$, including equal vertices. Thus

```math
 \sum_{x,y\in C}h(x,y)
 \ge \frac{(n-m)m^2+m(m-1)^2}{3d}
 \ge \left(2-\frac1{3d}\right)m^2.
```

A pair belongs to a common class precisely for the $k$ partitions counted above. Sum the inequality over classes and all ten partitions to obtain

```math
 E[k(h-2)]\ge-\frac{E k}{3d}\ge-\frac{10}{3d}.
```

## How much overlap is necessary?

A split partitions the connected components of the color graph into two groups of total size three each. If there is a component of size three, a possible split is unique. A larger component permits none. With components of size at most two, the possibilities with three, two, one or zero two-vertex components give $k=0,2,4,10$, respectively. In particular $k=4$ or $10$ forces at least four isolated colors. An isolated color is exactly a common color neighborhood outside the pair.

Put $L=0$ for $k\le2$, $L=1$ for $k=4$ and $L=4$ for $k=10$. We claim

```math
 h^2\le 31h-30-15k(h-2)+120L+\frac{30}{d}.
```

For $k=0$, the difference before the error is $(h-1)(30-h)$, at least $-30/d$ by the first bound. For $k=1$ the difference is $h(16-h)$. For $k=2$ it is $(6-h)(h+5)$. For larger $k$ the additional loss compared with $k=2$ is at most $60(k-2)=120L$. This proves the claim.

Taking expectations and using $Eh\le1$ gives

```math
 \frac53-\frac2d\le E h^2\le 1+\frac{80}{d}+120E L.
```

The diagonal contributes $4/n$ to $E L$. For distinct vertices, $k=10$ gives **six** common color neighborhoods, so we must account for its weight four. In particular the proportion among all ordered pairs that are distinct and have at least four common neighborhoods is at least

```math
 \frac14\left(\frac{2/3-82/d}{120}-\frac4n\right).
```

For each fixed choice of four colors, agreement outside the pair in all four is an equivalence relation by the same binary argument applied separately to each color. Each pair of weight four belongs to all fifteen relations, so **counting incidences** of distinct pairs and choices of four colors gives at least

```math
 n^2\left(\frac{2/3-82/d}{120}-\frac4n\right)\ge\frac{n^2}{1000}
```

for $d\ge300$. A largest class of size $m$ gives an upper bound $15n(m-1)$ on these incidences. This proves the class size assertion. The internal and external descriptions follow by testing the four colors separately.

Written by Cinna Davis and OpenAI Codex, 14 December 2026. This is a necessary condition, without Lean verification or independent review.
