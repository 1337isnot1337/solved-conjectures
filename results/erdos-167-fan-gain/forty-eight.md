# A bounded-list obstruction to the fan gain

OpenAI Codex and Cinna Davis, 26 December 2026 UTC.

We use the question of Vamshi Jandhyala at https://hexagonmath.org/pdf/2612.03499v1#page=16 , with the definitions at https://hexagonmath.org/pdf/2612.03499v1#page=5 and the gain at https://hexagonmath.org/pdf/2612.03499v1#page=6 . We adapt the unrestricted construction of OpenAI Codex and Cinna Davis at https://github.com/1337isnot1337/solved-conjectures/blob/13f2a7a4d889abb51932f7de410f3d7a4815d335/research/erdos-167-fan-gain/README.md . The two changes are a bound on cuts in a graph of maximum degree 20 and a way to share two pairs of colors at centers of high degree.

**Theorem.** There is a triangle-free base H with lists of size at most 48 such that every maximum packing and every permitted T have gain strictly less than $`|D|`$. In fact the corresponding graph satisfies τ = ν. Thus the obstruction concerns equation (2) alone.

## A graph with few edges across each cut

There is a finite simple triangle-free graph F on n vertices with maximum degree at most 20 such that for every set W of its vertices

```math
 8|W|-e_F(W)<5n/2,                                           \tag{1}
```

where $`e_F(W)`$ counts edges with both ends in W.

Take a uniform pairing of 20 labeled half-edges at each of n vertices, allowing loops and multiple edges for now. Fix W, put $`x=|W|/n`$ and let y be the number of edges of the cut divided by $`10n`$. We show that with high probability no cut has

```math
 y\ \ge\ 1/2+(2/5)x-1/10000.                                 \tag{2}
```

Write $`p=(x,1-x)`$ and

```math
 P=\begin{pmatrix}x-y/2&y/2\\y/2&1-x-y/2\end{pmatrix}.
```

This is the distribution of the two sides of a random oriented edge. For a feasible value of y the probability of that value is at most

```math
 \exp(-10n I+O(\log n)),\qquad
 I=\sum_{i,j}P_{ij}\log\frac{P_{ij}}{p_i p_j}.
```

All logarithms are natural and zero numerator terms contribute zero. To verify the estimate, let A and B be the numbers of half-edges on the two sides and c the number of crossing edges. The favorable pairing count is

```math
 \binom Ac\binom Bc c!\,(A-c-1)!!(B-c-1)!!.
```

Divide by $`(20n-1)!!`$ and use $`(2r-1)!!=(2r)!/(2^r r!)`$, including r = 0. Stirling's estimate gives the expression above with uniform logarithmic error.

For a cut satisfying (2), necessarily $`0<x<1`$. Put

```math
 \rho=\frac{y-2x(1-x)}{2x(1-x)}.
```

We have $`\rho>37/100`$, since the right side of (2) minus $`2.74x(1-x)`$ equals $`0.0149+0.4z+2.74z^2>0`$ for $`z=x-1/2`$. Set $`Z=(\sqrt{(1-x)/x},-\sqrt{x/(1-x)})`$, of mean zero and second moment one under p. We have $`P_{ij}/(p_i p_j)=1-\rho Z_i Z_j`$. The numbers $`\rho Z_i Z_j`$ have absolute value at most one, by nonnegativity of the diagonal entries and $`\rho\le1`$. The latter follows by multiplying the two diagonal constraints. Expanding $`(1-u)\log(1-u)`$ at zero gives, with absolute convergence even at the endpoints,

```math
 I=\sum_{k\ge2}\frac{\rho^k}{k(k-1)}
         \left(\sum_i p_i Z_i^k\right)^2
   \ge \rho^2/2+\rho^4/12 .
```

The fourth moment is at least one. Hence $`10I>0.7>\log 2`$. A union bound over the at most $`2^n`$ choices of W and $`10n+1`$ values of y proves the assertion.

For each of lengths one, two and three the expected number of cycles of that length in the pairing model is bounded by a constant. Indeed there are $`O(n^j)`$ choices of the vertices and half-edges of a cycle of length j and each specified collection of j pairs occurs with probability $`O(n^{-j})`$. Here a loop counts as a cycle of length one and a parallel pair as one of length two. We can therefore choose a pairing with no cut satisfying (2) and at most $`\sqrt n`$ such short cycles. In the multigraph, counting a loop as one internal edge, we have

```math
 8|W|-e(W)=-2|W|+5ny < 5n/2-n/2000.
```

Deleting one edge per short cycle increases the left side by at most $`\sqrt n`$ for every W. For sufficiently large n this yields (1).

## Sharing a color on two incident edges

Take ten disjoint copies of F and call their union Q. Its N vertices will be called centers. Give each edge of Q a color p by the following grouping. At any vertex of degree 20 group two disjoint pairs of incident edges. At degree 19 group one pair. Each edge is in at most one pair anywhere. To do this, orient the graph with indegrees and outdegrees differing by at most one, and group only outgoing edges. Such an orientation comes from temporarily adding an extra vertex adjacent to every odd-degree vertex and orienting Euler tours, then removing the extra edges.

Assign a fresh color p to each pair and a fresh color p to each remaining singleton edge. At x let r be the number of these different incident colors. We have r ≤ 18. Any color repeated at x occurs exactly twice there, and there are at most two such colors. This holds even for a vertex that is the outer endpoint of many pairs chosen elsewhere, since it cannot be both outer endpoints of one pair. Adjacent centers x,y have just one common p color, namely the color of their edge. The other two vertices of a pair of incident edges cannot be adjacent in the triangle-free graph Q.

At each x order its p colors as $`p_1,\ldots,p_r`$, placing the repeated colors at the ends. If there is just one repeated color, put it at either end. For each consecutive pair create a fresh leaf adjacent to x with list $`\{p_i,p_{i+1}\}`$. There are no such leaves for r ≤ 1. For each vertex of F connect its ten copies as a complete bipartite graph with parts of size five. This finishes the base H. It is triangle-free. A triangle using only connecting edges would lie in a bipartite graph, and a triangle mixing these edges with Q edges cannot return both to its starting copy and to its starting vertex of F.

For each edge e of Q take a new private color $`c_e`$. For every connecting edge take two new colors private to that edge. At each center include its r colors p, the private colors of incident Q edges and both private colors of each incident connecting edge. This gives at most $`18+20+10=48`$ colors. Lists of adjacent centers intersect exactly in the two intended choices on their edge. Add one independent vertex per color, joined to the base vertices listing it. Every triangle consists of a base edge and one of its two choices.

There is a full proper coloring of H. Use $`c_e`$ on each Q edge, one private choice on each connecting edge, and $`p_i`$ on the leaf with list $`\{p_i,p_{i+1}\}`$ at x. This gives $`|E(H)|`$ edge-disjoint triangles, and all base edges together cover every triangle. Thus τ = ν = $`|E(H)|`$ and every maximum packing is a full proper coloring.

## All maximum packings

Fix any full coloring. At x write $`U_x`$ for its missing colors and $`R_x`$ for their closure, inserting the color of an incident edge whenever its opposite end misses a color in the current set. Missing sets stay fixed during the closure. Let D consist of the base edges whose ends miss a common color. Every connecting edge belongs to D, so each center has positive D-degree. The conflict graph B on positive-degree vertices joins two if their fans intersect but neither fan contains the color of their edge.

If r > 0, the leaf edges use r − 1 distinct p colors at x. Denote the remaining color by s(x). Designate all incident Q edges bearing that p color. When r = 0 designate none. Write $`a_x`$ for the number designated and $`l_x`$ for the number of D edges to leaves at x. A D edge to a leaf can only use s(x) as the shared missing color. A repeated color lies at an end of the ordering and there is at most one leaf containing it. A singleton color occurs at most twice on the leaves. Consequently

```math
 a_x+l_x\le3.                                                \tag{3}
```

Every p color at x lies in $`R_x`$. Indeed s(x) is missing or is used by a Q edge e. In the latter case the two ends of e both miss $`c_e`$, so the rule inserts s(x). If $`s(x)=p_j`$, each leaf indexed below j must use its first choice and each leaf indexed at least j its second choice. This follows successively outward from the omitted color. The rule therefore reaches all the other p colors along the path of choices.

Every Q edge in D is designated at both ends. This holds whether it takes its p color or the private color. A Q edge designated at neither end is a conflict. Both fans contain its p color, which is used at each end on a leaf edge. The edge itself has its private color, and neither end misses either of the two common colors. Thus no insertion on that edge can take place, and properness prevents its private color from entering either fan any other way.

Let T be any allowed set and W its set of centers. Write $`D_L`$ and $`D_Q`$ for the leaf and Q parts of D. The leaves in T contribute at most $`|D_L|`$ to the degree sum. The Q part of that sum less $`|D_Q|`$ is at most $`|D_Q[W]|`$. Of the internal Q edges every nonconflict is designated at least once, and each member of $`D_Q[W]`$ is a nonconflict designated twice. Hence

```math
 |D_Q[W]|+e_Q(W)-|E(B[T])|\le\sum_{x\in W}a_x.
```

There are $`5N/2`$ connecting edges, all in D. Subtracting $`|D|`$ from the gain, then using (3), gives

```math
 \sum_{x\in T}d_D(x)-|E(B[T])|-|D|
 \le 5|W|-5N/2+\sum_{x\in W}(l_x+a_x)-e_Q(W)
 \le 8|W|-5N/2-e_Q(W)<0 ,
```

where the last inequality sums (1) over the copies. This proves the claimed uniform failure.
