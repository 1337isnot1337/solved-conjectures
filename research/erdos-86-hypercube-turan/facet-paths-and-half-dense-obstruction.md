# Alternating paths and forced empty squares in half-dense facets

In a split into two square-free facets $H_0,H_1$, write $I$ for their common edges and $J$ for edges absent from both. The [empty-square objective](extremal-facet-covers.md) is

```math
b=\min\{e(J[C]) : C\text{ is a minimum vertex cover of }I\}.
```

It has an alternating-path packing interpretation. There are also pairs of facets of density exactly one half in arbitrarily large dimension for which $b$ is at least $1/24-o(1)$ of all edges of the base cube.

## A cut and a path packing

Let $U,V$ be the even and odd parity classes of the base cube, and choose a maximum matching $M$ in $I$. Create a directed network with these vertices and with a source and a sink. Give the following arcs capacity $\lvert J\rvert+1$.

- From the source to every unmatched vertex of $V$.
- From every unmatched vertex of $U$ to the sink.
- From $v$ to $u$ for each $uv\in I$, with $u\in U$ and $v\in V$.
- From $u$ to $v$ for each $uv\in M$.

Give the arc from $u$ to $v$ capacity one for each $uv\in J$. The minimum cut has capacity $b$.

Indeed, for a cut with source side $S$, associate the cover $C=(U\cap S)\cup(V\setminus S)$. The large-capacity arcs ensure that $C$ covers $I$, that it excludes unmatched vertices, and that exactly one endpoint of each matched edge lies in $C$. Conversely, every minimum cover has these properties by König's theorem and the disjointness of the matched edges. Such covers correspond exactly to cuts crossing only unit arcs, and those crossing arcs count $e(J[C])$. At least one such cut exists and costs at most $\lvert J\rvert$, so a minimum cut crosses only unit arcs.

By integral max-flow min-cut, $b$ is the maximum size of a collection of alternating paths from unmatched odd vertices to unmatched even vertices. Odd-to-even steps use edges of $I$. Even-to-odd steps use edges of $M$ or $J$. Each $J$ edge may be used at most once across the collection. Paths may share vertices and edges of $I$. Each path uses at least one edge of $J$ because a path using only $I$ and $M$ would augment $M$. Thus a packing satisfying the stated conditions has size at most $\lvert J\rvert$ and is feasible with the large capacities above.

## Two facets with a positive forced fraction

Split the $3m$ coordinates into three ordered blocks of size $m\ge2$. The parities of the blocks give a projection of $Q_{3m}$ onto $Q_3$, with the first block contributing the least significant bit of the quotient index. Each physical edge projects to an edge of $Q_3$. In each facet, assign a phase in $`\{0,1\}`$ to each quotient edge. For a physical edge in block $i$, retain it when the lower of its two block-$`i`$ weights has parity equal to that phase. Use the following phases.

| Quotient block | Quotient edges in order | Phases for $H_0$ | Phases for $H_1$ |
| --- | --- | --- | --- |
| 1 | $01,23,45,67$ | $1,0,0,0$ | $0,1,1,0$ |
| 2 | $02,13,46,57$ | $1,1,1,0$ | $0,0,1,0$ |
| 3 | $04,15,26,37$ | $0,0,1,0$ | $1,1,1,0$ |

Each fiber over a quotient edge has half its physical edges retained in each facet. For each physical direction in its block, the other $m-1$ bits of that block range freely, and half have either parity. Both facets therefore have density exactly one half.

Within a single block, a square has two consecutive lower weights across its four edges, all with the same quotient edge. Only one of the two weights has the prescribed phase parity. For a square across two blocks, its parallel edges in each block have identical lower block weight. If the two corresponding quotient edges have different phases, those parallel edges cannot both be retained. The following table records the phase changes of the two parallel pairs in each quotient square. The table uses its vertex with both free bits zero as the base.

| Free blocks | Base | Changes for $H_0$ | Changes for $H_1$ |
| --- | --- | --- | --- |
| 1, 2 | 0 | $(1,0)$ | $(1,0)$ |
| 1, 2 | 4 | $(0,1)$ | $(1,1)$ |
| 1, 3 | 0 | $(1,0)$ | $(1,0)$ |
| 1, 3 | 2 | $(0,1)$ | $(1,1)$ |
| 2, 3 | 0 | $(0,1)$ | $(1,0)$ |
| 2, 3 | 1 | $(1,0)$ | $(0,1)$ |

Every row has a phase change for each facet, so both facets are square-free.

The equal-phase quotient edges are $46,26,57,37,67$. In particular $I$ projects to two disjoint two-leaf stars joined by the edge between their centers $6,7$. Write $V_t$ for the fiber over quotient vertex $t$, each of size $L=2^{3m-3}$. The union $V_6\cup V_7$ covers $I$.

Across each star edge the common graph has a matching missing only $O(L/\sqrt m)$ vertices of either fiber. To see this, fix all physical bits outside the edge's block, consistent with their required parities. The allowed edges within the block form disjoint adjacent layer pairs $w,w+1$ with $w$ of the specified phase parity. The matching between each layer pair saturates the smaller layer by biregularity and Hall's theorem. The number of uncovered vertices in the block is at most

```math
2+\sum_{w=0}^{m-1}\left|\binom{m}{w}-\binom{m}{w+1}\right|
= O(2^m/\sqrt m),
```

where the two extra vertices allow for unpaired boundary layers. The bound follows from unimodality of the binomial coefficients and the central binomial coefficient estimate. Summing over the fixed outside strings gives the claimed fiber estimate.

Let $C$ be any minimum cover of $I$ and put $A_t=V_t\setminus C$ for $t=6,7$. In each of the two leaf fibers of $t$, at least $lvert A_t\rvert-O(L/\sqrt m)$ matching partners of $A_t$ must belong to $C$. These four leaf fibers are disjoint. With the cover vertices in the two center fibers, this yields

```math
2L\ \ge\ \lvert C\rvert
\ \ge\ 2L+\lvert A_6\rvert+\lvert A_7\rvert-O(L/\sqrt m).
```

Hence $C$ contains all but $O(L/\sqrt m)$ vertices of the center fibers. On the quotient edge $67$, exactly $mL/2$ physical edges are absent from both facets by the equal phase and the half-density property. Each omitted center vertex meets at most $m$ such edges. It follows that every minimum cover satisfies

```math
e(J[C])\ge mL/2-O(mL/\sqrt m)
       =\bigl(1/24-O(m^{-1/2})\bigr)\,(3m)2^{3m-1}.
```

The normalized degrees of both facets converge in mean square to one half. At any vertex, the contribution from block $i$ is either its weight $w_i$ or $m-w_i$. Its deviation from $m/2$ is at most $\lvert w_i-m/2\rvert$, whose square has mean $m/4$ under the uniform vertex distribution. Cauchy–Schwarz bounds the mean squared deviation of the full degree from $3m/2$ by $9m/4$.

This gives a single-split obstruction to bounding the forced-empty fraction from half density and degree concentration. The averaged question for unrestricted extremizers, and the full conjecture, remain open.
