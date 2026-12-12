# The two orientation bounds

Use the [notation of the theorem](README.md). The graph $H$ is connected, simple and cubic. For each fixed distance $R$ all but $o(n)$ vertices have a tree as their radius-$`R`$ neighborhood, since a failure puts a vertex within distance $R$ of a cycle of bounded length. The same statement holds for edges. We use this observation with fixed radii first and then take limits in those radii.

## Acyclic orientations

In an acyclic orientation all members of a parallel bundle must agree. Choose one fair direction independently for each bundle and one per individual path edge. A core edge can be traversed in a specified direction with probability at most $1/2$, independently on different edges. A directed cycle would traverse a cycle of the core, using coherent directions on every path there.

Only $o(n)$ core edges in expectation belong to such cycles. Indeed in a tree neighborhood, after traversing one edge, the probability of continuing for $L$ more steps is bounded by $s_L$ where

```math
 s_0=1,\qquad s_{L+1}=1-(1-s_L/2)^2 .
```

The two branches are independent, and $s_L$ decreases to zero. Take a union bound over the two traversal directions of an edge and discard $o(n)$ exceptional neighborhoods for each fixed $L$. Then send $L$ to infinity.

Thus a fraction $1-o(1)$ of the assignments have at most $o(n)$ affected core edges, by Markov's inequality. Forget the affected edges in the directed core of coherent traversals. The remaining digraph admits a topological order. Direct the affected bundles and single edges according to this order. On each affected path of length at least two, reverse only its first edge in a fixed listing of the path. This breaks coherence. The resulting orientation is acyclic. Recording the affected subset and one bit per affected core edge suffices to recover the input. For any $r=o(n)$,

```math
 \sum_{j\le r}\binom{3n/2}{j}2^j=\exp(o(n)),
```

by the binomial estimate $\binom mj\le(em/j)^j$. This proves the first inequality of (2), even with unbounded path lengths. It extends the critical branching observation for cubic graphs to the replacements here. For the earlier unweighted result see [Bencs and Csikvári, Theorem 1.4 and the attribution just below it](https://arxiv.org/pdf/2105.06798#page=3).

## Strong orientations and mixed bundles

A strongly connected orientation must be coherent on each path. Suppress the paths, and first keep only two fixed edges per bundle. Call the resulting graph $F$. It is bridgeless because each core bridge is doubled. Every strong orientation of $F$ extends after restoring the paths and orienting any additional parallel edges arbitrarily. We therefore need only prove

```math
 \log C(F)\ge (|S|+2|P|)\log2-\sum_v\eta_{a_v}-o(n).
 \tag{5}
```

Orient the edges of $F$ independently and uniformly. Call a doubled edge *mixed* if its copies have opposite directions. The set $M\subseteq P$ of mixed edges has independent membership with probability $1/2$. Conditional on $M$, every other core edge has an independent fair direction. The two possible mixed assignments give the same reachability.

We first count orientations with few small source and sink components, then show that this suffices for the exponential rate of $C(F)$.

### Local calculation after contraction

Fix $K\ge3$. Contract all components of $(V(H),M)$, including isolated vertices as singletons. Constrain a contracted vertex if its component has at most $K$ vertices and induces a tree in $H$. A constrained vertex from a tree of size $j$ has degree $j+2$ in the contracted graph, counting single core edges. There are no loops there. All other contracted vertices will be unconstrained. A defect is a constrained vertex with all its incident directions the same, either all in or all out.

Let $N_j=N_j(M)$ count the constrained vertices of size $j$ and $B$ the number of defects. Uniformly in $M$, for every fixed $\epsilon\gt0$,

```math
 \log\mathbb P(B\le\epsilon n\mid M)
 \ \ge\ \sum_{j=1}^K N_j\log(1-2^{-j-1})-o(n).
 \tag{6}
```

Here are details to account for dependence between orientations around adjacent components. Put $Z(s)=\mathbb E[(1-s)^B\mid M]$ for $0\le s\le1-\delta$ with $\delta\gt0$ fixed. At each constrained vertex $v$, let $h_v(s)$ be its defect probability in the weighted law with the factor at $v$ omitted. Direct differentiation gives

```math
 \frac{d}{ds}\log Z(s)=-\sum_v\frac{h_v(s)}{1-s h_v(s)}
 \tag{7}
```

over the constrained vertices. We show that the average absolute difference between $h_v(s)$ and $2^{1-\deg v}$, with the sum divided by $n$, tends uniformly to zero.

For a fixed radius $R$, all but $o(n)$ constrained roots have a tree neighborhood through constrained vertices up to this radius. Indeed a cycle or parallel-edge pair there lifts to a cycle within a bounded distance in $H$, with both bounds depending only on $K,R$. Each visited component is a tree of at most $K$ vertices and the degree is bounded by $K+2$. Take one representative per root. Edges ending at unconstrained vertices carry no condition at that end, even if several have the same unconstrained endpoint.

Condition on the orientations outside such a tree, leaving the incident edges ending at unconstrained vertices free. On removing the root factor, the incident branches become independent under this conditioning. A message along a parent edge is its probability of a specified direction from the branch below it, with only the factors in that branch used. If a nonroot vertex has $k$ children and the probabilities from their branches of pointing away from that vertex are $b_1,\ldots,b_k$, its message for the parent edge pointing away from that same vertex is

```math
 \frac{1-s\prod_i b_i}
 {2-s\prod_i b_i-s\prod_i(1-b_i)}.
```

This sums the two possible parent-edge weights. Boundary probabilities can start anywhere in $[0,1]$ and unconstrained leaves send $1/2$. If the inputs lie in $[u,1-u]$ with $0\le u\le1/2$, the output and its complement are at least

```math
 \frac{1-s(1-u)^k}{2-s((1-u)^k+u^k)}
 \ \ge\ u+\delta(1/2-u).
```

The minimum follows by monotonicity in each input. For the last inequality use $(1-u)^{k+1}-u^{k+1}\le1-2u$ for $k\ge1$, by factoring out $1-2u$ and bounding the remaining sum by $((1-u)+u)^k$. After subtracting $u$ the numerator is at least $\delta(1-2u)$ and the denominator at most two.

Iterating through the tree makes the incident probabilities uniformly close to $1/2$ as $R$ grows. The degree bound makes the defect probability close to $2^{1-\deg v}$ under every fixed exterior condition, hence also after averaging. This proves the estimate used in (7). The denominators there are at least $\delta$, so integration gives

```math
 \log Z(1-\delta)
 =\sum_{j=1}^K N_j\log(1-(1-\delta)2^{-j-1})+o(n).
```

This is at least $n\log(3/4)-o(n)$. Choose $\delta$ so small that $\delta^\epsilon\lt e^{-2}$. The contribution to $Z(1-\delta)$ from $B\gt\epsilon n$ is then negligible, whereas every other weight is at most one. Replacing $1-\delta$ by one on the right only lowers the bound, proving (6).

### Averaging over mixed edges

Use a different product law on $M$, with inclusion probability $p=11/20$, writing $q=1-p$. Its log likelihood ratio to the original law has expectation $|P|D$, with $D$ as in the [main proof](README.md). Apply Jensen's inequality to the expectation of the conditional probability in (6) times the inverse likelihood ratio. Thus

```math
 \log\mathbb P(B\le\epsilon n)
 \ \ge\ -|P|D+\sum_{j=1}^K\mathbb E_p N_j\log(1-2^{-j-1})-o(n).
 \tag{8}
```

Since $H$ is simple,

```math
\begin{aligned}
 \mathbb E_p N_1&=\sum_v q^{a_v},
 \\ \mathbb E_p N_2&=\sum_{uv\in P} p q^{a_u-1}q^{a_v-1}
 \le\sum_v \tfrac12 a_v p q^{2a_v-2}.
\end{aligned}
```

For the total number of constrained vertices we use

```math
 \sum_{j=1}^K\mathbb E_p N_j
 \le n-p|P|+\frac4{1331}n+o(n).
 \tag{9}
```

In fact the number of components of $M$ is $n-|M|$ plus its cycle rank. The latter is increasing under edge additions, so bound it by that of independent percolation on **all** core edges. Give the edges independent uniform arrival times and keep arrivals through $p$. The expected cycle rank is the sum over edges of the integral from zero to $p$ of the probability that the endpoints are already connected without that edge at time $t$.

Off $o(n)$ exceptional edges, for any fixed depth $L$, a connecting path has to survive to depth $L$ in both disjoint binary branches. The probability is bounded by $s_L(t)^2$, where $s_0(t)=1$ and $s_{L+1}(t)=1-(1-t s_L(t))^2$. Iteration decreases to zero through $t=1/2$ and to $(2t-1)/t^2$ above it, as follows by solving for the fixed points. Bounded convergence gives an upper bound on the limiting expected cycle rank per vertex of

```math
 \frac32\int_{1/2}^p\frac{(2t-1)^2}{t^4}\,dt
 =\frac{(2p-1)^3}{2p^3}=\frac4{1331}.
```

This proves (9). To use the three estimates in (8), first charge $\log(16/15)$ per constrained vertex, then charge the positive differences for sizes one and two. This gives exactly

```math
 \log\mathbb P(B\le\epsilon n)\ge-\sum_v\eta_{a_v}-o(n).
 \tag{10}
```

### Passing to strong connectivity

A source or sink strongly connected component of the oriented $F$ of order at most $K$ induces a tree in the core, except for $o(n)$ such components touching bounded-length cycles. On a tree all its internal edges must be mixed for strong connectivity, since the paths inside a strongly connected component stay inside it. Conversely no mixed edge can leave a strongly connected component. Hence each such small source or sink on a tree contributes a defect. Components larger than $K$ number at most $n/K$.

If $B\le\epsilon n$, take one vertex from each source or sink component, a set of at most $(\epsilon+1/K)n+o(n)$ representatives. Identifying all of them gives a strongly connected orientation since every node in the acyclic component graph can reach a sink and is reachable from a source.

We can include the representatives in a connected subtree of $H$ of arbitrarily small relative size. For a fixed integer $r$ choose a maximal set of centers at pairwise distances greater than $2r$. Their radius-$`r`$ balls are disjoint. Except for $o(n)$ centers these have $3\cdot 2^r-2$ vertices. Every vertex lies within distance $2r$ of a center, so the graph on centers joining pairs at distance at most $4r+1$ is connected, by following the edges of $H$. Connect the centers along a spanning tree of this graph and add paths from the representatives to their centers. Passing to a tree gives at most

```math
 n\left(\frac{4r+1}{3\cdot2^r-2}+2r(\epsilon+1/K)\right)+o(n)
```

edges. Given any small $\beta\gt0$, choose $r$ large, then $K$ large and $\epsilon$ small, to get at most $\beta n$ edges for all large $n$.

For a fixed such tree choose one fixed physical copy of each of its edges in $F$, obtaining an edge set $J$. Orientations that become strong on contracting $J$ number at most $2^{|J|} C(F/J)$, retaining any loops outside $J$ as two orientation choices each. Also $C(F/J)\le C(F)$ by deletion–contraction at $(0,2)$ along the forest. Contraction preserves bridgelessness and the remaining forest edges never become loops. The further identifications beyond the representatives preserve strong connectivity.

Consequently the count in (10), after multiplying by $2^{|S|+2|P|}$, is bounded above by $C(F)$ times

```math
 \sum_{j\le\beta n}\binom{3n/2}{j}2^j.
```

The limiting upper bound for the logarithm of this factor per vertex tends to zero as $\beta$ decreases to zero. Taking $n$ to infinity first with the chosen parameters fixed proves (5) and completes (2).
