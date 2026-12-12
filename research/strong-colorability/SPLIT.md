# Strong coloring after adding a graph of small maximum degree

**Partial result for [the ordinary strong colorability conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1770).** All the packings below use exactly the width of the prescribed partition. There is no bound on the order of the graph. We impose a structural condition on the edges. The general $2d$ conjecture remains open.

A row is a part of the prescribed partition. Pad rows with isolated vertices to common width $k$, and ignore edges within rows. A strong coloring is a partition into $k$ independent transversals, each meeting every row once. Isolates added here may also form singleton pieces. The **pieces** in the next result are independent of the choice of rows.

## 1. Two full packing results

**Theorem A.** For every $`0\lt\gamma\lt1`$ there are $`\sigma>0`$ and $k_0$ with the following property. Partition the vertices of a graph into pieces of size at most $`(1-\gamma)k`$. If every vertex has at most $`\sigma k`$ neighbours outside its own piece, then every partition into rows of size at most $k$ has a strong coloring with $k$ colors, assuming $`k\ge k_0`$.

In particular, for each fixed $`\epsilon>0`$, pieces of size at most $2d$ and at most $`c_\epsilon d`$ external neighbours per vertex suffice for **every** $`k\ge(2+\epsilon)d`$ for large $d$ and suitable $`c_\epsilon>0`$. No degree condition inside a piece is needed. Theorem 6 of [Peng and Wu on small-degree remainders](https://doi.org/10.5281/zenodo.25036525) treats a disjoint union of such pieces and a low-degree remainder. Here the added edges may run between the pieces themselves.

**Edge-coloring formulation.** In a bipartite multigraph with degrees at most $k$ on the left and $`(1-\gamma)k`$ on the right, specify any pairs of edges in conflict, each edge involved in at most $`\sigma k`$ pairs. For $`k\ge k_0`$ there is a proper $k$-edge-coloring in which every conflicting pair receives different colors. Use the edge set as the vertices, left stars as rows, right stars as pieces and conflicts as edges between them. Pairs already sharing an endpoint impose no extra condition. Conversely complete each piece to a clique and represent each vertex by one edge of the row-piece incidence multigraph.

**Theorem B.** Fix $`\epsilon>0`$. Let $`k\ge (2+\epsilon)d`$ and let a graph of maximum degree at most $d$ be given with rows of width $k$. Suppose deleting a graph of maximum degree at most $t$ leaves a graph whose row-interaction components each have at most

```math
 \exp(c_\epsilon W)\quad\text{rows},\qquad W=\frac{k}{t+1}.
```

Two rows interact when some remaining edge joins them. For a suitable $`c_\epsilon>0`$ and all $`W\ge W_0(\epsilon)`$, the original instance has a strong $k$-coloring.

Thus even after adding a matching connecting arbitrarily many such components, each original component may still have exponentially many rows in $k$. When $t=0$ this order regime is due to [Peng and Wu, Theorem 1 and Corollary 2](https://doi.org/10.5281/zenodo.25035559). The conclusion of Theorem B is for the specified rows. Theorem A concerns every partition.

## 2. Splitting with forbidden pairs

The main lemma separates the added edges while retaining nearly proportional degrees and piece sizes. The number of rows plays no role.

**Lemma.** Fix $`0\lt\delta\lt1`$. On the same vertices with rows of width $k$, take two graphs $F,H$ with maximum degrees at most $t,k$ respectively, and a partition into pieces of size at most $k$. Assume $F$ has no edges within rows. Put

```math
 W=k/(t+1),\qquad A=\lceil10^6/\delta\rceil.
```

For all sufficiently large $W$ in terms of $`\delta`$, one can split the vertices into bins. Each bin $U$ has the same number $s$ of vertices from each row, possibly different for different bins, with

```math
 W/(3A)\le s\le 2W/A.
```

Every bin is independent in $F$. Moreover, for each piece $P$ and each $`x\in U`$,

```math
 |P\cap U|\le s\left(\frac{|P|}{k}+\delta\right),
 \qquad
 |N_H(x)\cap U|\le s\left(\frac{\deg_H(x)}{k}+\delta\right). \tag{1}
```

We use two scales. First we reduce the width while preserving normalized loads, as in the bisections of [Peng and Wu](https://doi.org/10.5281/zenodo.25036525). Then a random permutation in each row separates **all** exceptional edges. For this last step it matters that we can estimate high factorial moments even after conditioning on avoidance of a set of forbidden assignments.

### 2.1. Reducing the width

Start at width $k$. At any current width $`u>2W^3`$, divide each current row independently and uniformly into halves of widths $`\lfloor u/2\rfloor,\lceil u/2\rceil`$. Monitor the current piece sets and the current neighbourhoods in both graphs of vertices still present. All these sets have size at most $2u$, as justified inductively below. For each set $S$ and each child of width $v$, require a child count at most

```math
 |S|v/u+u^{2/3}. \tag{2}
```

For fixed $S$ the count is a sum of independent hypergeometric counts. Its upper tail is bounded by the binomial exponential moment with $|S|$ trials and probability $v/u$. Indeed for any specified $a$ points in a row the probability of their inclusion is at most $`(v/u)^a`$, so the moment bound follows by expanding the product. Hoeffding's bound gives failure probability at most $`\exp(-u^{1/3})`$. Each event uses at most $2u$ row variables. Each row meets at most $`u(4u+1)`$ monitored sets because a vertex belongs to one piece and at most $2u$ current neighbourhoods of each graph. The symmetric local lemma therefore gives (2) simultaneously.

The load divided by width increases by at most $`3u^{-1/3}`$ on one split. Since each child width is at most $2u/3$, the total increase down to width $v$ is at most

```math
 \frac{3v^{-1/3}}{1-(2/3)^{1/3}}\le 30v^{-1/3}.
```

Initial normalized loads are at most one. Every new width is at least $`W^3-1`$, so this proves the claimed bound by two throughout for large $W$.

At a final node of this stage the width $u$ satisfies $`W\le u\le2W^3`$. If any split was used, $`u\ge W^3-1`$. The current maximum degree $`\tau`$ of $F$ satisfies $`\tau\le32u/W`$, and the normalized piece and $H$ loads have increased by at most $`\delta/2`$. If no split was used these bounds follow directly at width $k$.

### 2.2. Permutations within the reduced rows

Work separately at each final node. Take $`g=\lceil Au/W\rceil`$ bins with integer widths as equal as possible summing to $u$. For large $W$, $`g\le u`$ and the widths are in the asserted interval since $`Au/W\le g\le (A+1)u/W`$. Partition the $u$ slots of every row into the corresponding bins. Assign vertices to slots by independent uniform permutations, one per row.

Use two kinds of bad events.

- For each edge of $F$ and each pair of slots in the same bin, forbid the event that its endpoints take those slots. These events are called edge events. Their individual probability is $u^{-2}$.
- For each current piece or neighbourhood in $H$ and each bin of width $s$, let $S$ be the monitored set, $`a=|S|/u\le2`$ and $X$ its bin count. The load event is $`X>(a+\delta/2)s`$.

We prove inductively that any subfamily can be avoided with positive probability, and that conditional on such avoidance each other edge event has probability at most $`2u^{-2}`$ and each other load event at most $u^{-6}$. This form of the induction lets us work directly with the permutations.
### 2.3. A conditional bound for prescribed assignments

Suppose we condition on avoiding a family $`\mathcal D`$ of $m$ events. Its avoidance has positive probability by the earlier induction bounds when $m>0$, by first avoiding $m-1$ of them. For $m=0$ this is automatic.

Let $C$ prescribe $l$ compatible vertex-slot assignments, meaning a partial bijection in each affected row. We show

```math
 \Pr(C\mid\text{avoid }\mathcal D)\le e^{\delta l/32}\Pr(C). \tag{3}
```

Call an edge event near if it mentions a prescribed vertex or a prescribed slot in the same row. Call a load event near if its monitored set meets a row of $C$. All others are far. Force $C$ one assignment at a time by swapping the prescribed vertex into its required slot. Conditional on the assignments already forced, the new permutation is uniform subject to those assignments and the new one. Each target permutation has the same number of preimages, one per possible former slot of the vertex being placed. A far edge event already true cannot be destroyed, since neither its vertices nor their required slots can be moved away from each other by the forcing. Far load counts do not change. Consequently

```math
 \Pr(\text{avoid far}\mid C)\le\Pr(\text{avoid far}).
```

This is the canonical-event coupling behind the [Lu–Székely permutation local lemma](https://doi.org/10.37236/981). We included the argument to handle the load events too.

Per prescribed assignment, at most $`2\tau u s_{\max}`$ edge events are near, where $`s_{\max}\le2W/A`$. For its vertex there are at most $`\tau`$ incident edges and at most $`u s_{\max}`$ possible slot pairs. For its slot there are at most $`u\tau`$ edges from its row and $`s_{\max}`$ possibilities for the opposite slot. At most $`u(2u+1)g\le3u^3`$ load events are near per affected row.

After avoiding the far events, charge the near events of $`\mathcal D`$ in any order. Before each such charge fewer than $m$ events have been avoided. Bayes' rule, the preceding coupling and the induction bounds show that the inflation factor for $C$ is at most

```math
 \begin{aligned}
 &(1-2u^{-2})^{-2l\tau u s_{\max}}(1-u^{-6})^{-3lu^3}
 \\ &\quad\le\exp\left(l(8\tau s_{\max}/u+6/u^3)\right)
 \\ &\quad\le\exp\left(l(512/A+6/u^3)\right)
 \le e^{\delta l/32}.
 \end{aligned}
```

This proves (3), also when all events are far. Taking $l=2$ gives the required edge-event bound.

For a load event take $`l=\lfloor\delta s/8\rfloor`$. Use $`(X)_l=X(X-1)\cdots(X-l+1)`$. For each ordered list of $l$ distinct points of $S$ the event that all enter the bin is a disjoint union of prescriptions. Before conditioning it has probability at most $`(s/u)^l`$. Thus (3) gives

```math
 \mathbb E[(X)_l\mid\text{avoid }\mathcal D]\le e^{\delta l/32}(as)^l.
```

On the load event the falling factorial is at least $`((a+3\delta/8)s)^l`$. For $`0\lt a\le2`$ the conditional probability is therefore at most

```math
 \left(\frac{e^{\delta/32}a}{a+3\delta/8}\right)^l
 \le e^{-\delta l/10}\le u^{-6}.
```

Indeed $`\log(1+3\delta/16)\ge3\delta/19`$, and $l$ grows at least linearly in $W$ for fixed $`\delta`$, whereas $`u\le2W^3`$. An empty set needs no test. This completes the induction. Avoiding all events gives the independent bins and (1) after the errors from the two scales are added. Bins in different nodes are distinct.

## 3. Applying the split

For Theorem A take $F$ to consist of all edges between pieces and take $H$ empty. Use $`\delta=\gamma/2`$. Choose $k_0$ large and $`\sigma`$ small enough that $`W=k/(\Delta(F)+1)`$ exceeds the lemma's threshold. Each piece inside a bin meets it in at most $`(1-\gamma/2)s`$ vertices. In that bin make a bipartite multigraph on rows and pieces with an edge for each vertex, using its row and piece as endpoints. The maximum degree is $s$. By Kőnig's edge-coloring theorem it has a proper $s$-edge-coloring. Equivalently one can pad both shores with vertices and edges to make a regular bipartite multigraph and successively remove perfect matchings using Hall's theorem. This gives distinct colors within each row and piece. Edges of $F$ already have endpoints in different bins. Use disjoint palettes for different bins. Their sizes sum to $k$.

For Theorem B let $F$ consist of the deleted edges and $H$ of the rest. Take singleton pieces and choose $`\delta`$ so that

```math
 \frac{1}{2+\epsilon}+\delta\le\frac{1}{2+\epsilon/2}.
```

Inside each bin the maximum degree is at most $`s/(2+\epsilon/2)`$ by (1). Use [Peng–Wu, Theorem 1](https://doi.org/10.5281/zenodo.25035559) with slack $`\epsilon/2`$, writing $a_0>0$ for its exponential rate. For $`W\ge W_0`$ the width exceeds its minimum. On any original component of $H$ in the row-interaction graph the order $n'$ inside the bin satisfies

```math
 \log(n'+1)\le c_\epsilon W+\log(2s)\le a_0 s
```

by taking $`c_\epsilon\le a_0/(6A)`$ and increasing $W_0$, since $`s\ge W/(3A)`$. Thus each component admits the required full packing inside this bin. Reuse its palette across components and use distinct palettes across bins. This proves Theorem B.

The proof of Theorem A is independent of the exponential-order theorem. Theorem B uses its full packing conclusion. A general graph need not have either a partition into pieces with few external edges per vertex or a low-degree deletion leaving the required row components.

[Sources and checks](SPLIT-CHECKS.md) · [Earlier separate-palette result](AUDIT.md)
