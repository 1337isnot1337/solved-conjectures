# A matching bound across a block of directions

Split a square-free cube graph between two coordinate sets $A,B$ of sizes $m,k\ge1$. Write $p_d$ for the extremal square-free density in dimension $d$, and $p_A,p_B$ for the graph's densities in the two groups of directions. Let $x$ index a vertex of the $A$-cube and $z$ a vertex of the $B$-cube.

For an $A$-edge $e=xy$, let $\theta_e$ be the probability that its two copies at $z,z'$ are both retained when $zz'$ is a uniformly sampled $B$-edge. Then

```math
p_B \le p_k-2^{-m}\max_M\sum_{e\in M}(\theta_e+2p_k-2)_+,
```

where the maximum runs over matchings of $A$-edges. This uses square constraints across every direction of $B$ simultaneously.

Indeed, let $r_x$ be the density of the retained $B$-edges in the fiber at $x$. Each $r_x\le p_k$. If both $A$-edges at $z,z'$ survive, the two $B$-edges above $x,y$ cannot both survive. Averaging the sum of their two indicators over $zz'$ gives $r_x+r_y\le2-\theta_e$. Pair the fibers along a matching. Each pair saves at least $(\theta_e+2p_k-2)_+$ from the bound $2p_k$. Sum over all pairs and include the bound $p_k$ for each unpaired fiber.

In particular, if an $A$-edge is absent at at most a fraction $\tau$ of the $B$-vertices, then $\theta_e\ge1-2\tau$. Both endpoints of a uniformly sampled $B$-edge have the uniform vertex law by regularity, so this follows from the union bound.

There is a stronger pair constraint for $k\ge2$. Put $s=r_x+r_y$ for the two $B$-fibers along an $A$-edge. Then

```math
s+\frac{((s-1)_+^2-1/k)_+}{4(1-1/k)}\le 2-\theta_e.
```

For the proof, let $u$ be the fraction of edges outside the union of the two $B$-fibers. Every empty square in either fiber contains an edge outside their union, since the other fiber is square-free. Its fraction of empty squares is at most $4u$ by counting each edge in $k-1$ squares. The [signed-degree identity](extremal-facet-covers.md#two-ways-to-optimize-tied-covers) and Jensen give $(2r_x-1)^2\le 1/k+4(1-1/k)u$ and the same bound for $r_y$. If $s>1$, the larger of $r_x,r_y$ is at least $s/2$. Finally the overlap of the fibers is at most $1-\theta_e$ by square avoidance, giving $u\le2-\theta_e-s$ and the result.

## A restriction on near-extremal graphs

Suppose square-free graphs tend to the extremal limit $p_\infty=\lim_d p_d$, and that both $m/n$ and $k/n$ stay bounded away from zero. Regard the $A$-direction facets as graphs indexed by the entire $B$-vertex string. Suppose these facets can be approximated by two templates in the following sense. There are two $A$-cube subgraphs and an arbitrary assignment of each $B$-vertex to one of them. The average fraction of $A$-edges on which the actual facet differs from its assigned template tends to zero. Then $p_\infty=1/2$. The result includes parity assignments to the two templates. It places no restriction on the internal $B$-direction selectors.

To prove this, first $p_A,p_B\to p_\infty$. Their weighted average tends to $p_\infty$, they are individually bounded by $p_m,p_k$, and both weights are bounded below. Replace each template of positive assignment weight with the actual facet in its class that is closest to it. The new templates are square-free. The average discrepancy at most doubles by the triangle inequality and the minimum-discrepancy choice. If a label is unused, use just the remaining template.

Write $v_i$ and $a_i$ for the assignment weights and template densities, where at most two classes are used. The nonnegative sum

```math
\gamma=\sum_i v_i(p_m-a_i)
```

tends to zero because the average template density differs from $p_A$ by at most the approximation error. If a label has weight tending to zero, ignoring it costs a vanishing additional discrepancy along that sequence. More uniformly, discard any label of weight less than $\sqrt{\gamma+1/n}$, reassigning its vertices to the other label. At most one is discarded for large $n$. The remaining original label weights are all at least $\sqrt{\gamma+1/n}$, so their densities satisfy $a_i\ge p_m-\sqrt{\gamma+1/n}$. After the possible reassignment, the average discrepancy remains $o(1)$.

Assume $p_\infty>1/2$. Let $I$ consist of the $A$-edges retained in every remaining template. Inclusion-exclusion gives at least $(2p_\infty-1-o(1))m2^{m-1}$ such edges when there are two templates. With one template the same lower bound follows from its density tending to $p_\infty$. Write $u=o(1)$ for the average error fraction and choose $\tau=\sqrt{u+1/n}$. Discard edges of $I$ that are absent from more than a fraction $\tau$ of the actual $B$-facets. Since these edges are always present in the assigned template, the discrepancy bound removes at most $(u/\tau)m2^{m-1}=o(m2^{m-1})$ edges. Every remaining edge has $\theta_e\ge1-2\tau$.

The remaining graph is bipartite and has maximum degree at most $m$. Its minimum vertex cover has size at least its edge count divided by $m$. By König's theorem it has a matching of size at least $(p_\infty-1/2-o(1))2^m$. The block bound, with $p_k\to p_\infty$, then gives

```math
p_\infty\le p_\infty-(2p_\infty-1)(p_\infty-1/2),
```

which is impossible. The known density-one-half construction gives the reverse inequality $p_\infty\ge1/2$.

More generally, in any near-extremal sequence with both fractions bounded below, almost every $A$-edge satisfies

```math
\theta_e\le 2-2p_\infty-\frac{(2p_\infty-1)^2}{4}+o(1).
```

Indeed, $r_x\le p_k$ and $\mathbb E_xr_x=p_B\to p_\infty$, so $r_x\to p_\infty$ in probability. Both endpoints of a uniform $A$-edge are uniform vertices. Use the stronger pair constraint on these typical edges.

The restriction isolates a sufficient condition involving many coordinate splits. A single large common matching in one split does not give the required persistence across a whole block. In the unrestricted problem it remains to control how the common graphs vary across the block, or to show that some proportional block has the two-template approximation property.
