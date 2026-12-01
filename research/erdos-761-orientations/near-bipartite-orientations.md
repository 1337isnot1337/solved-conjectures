# Hereditary edge bipartization can coexist with full dichromatic number

**Partial result for Erdős 761.** For every integer $s\ge3$, integer $g\ge3$ and real $\epsilon>0$, there is a finite simple graph $G$ with an orientation of dichromatic number exactly $s$, ordinary chromatic number $s$, and girth greater than $g$. Its fractional chromatic number is at most $2+\epsilon$. Every subgraph on $n$ vertices can be made bipartite by deleting at most $\epsilon n$ edges. Its maximum degree is bounded by a function of $s$ alone.

Rödl constructed graphs of unbounded ordinary chromatic number under this hereditary **edge** deletion condition. Harutyunyan and Puig i Surroca proved the full chromatic lower bound for orientations of Borsuk graphs near the antipodal limit. The argument below combines a finite spherical net with a bounded-degree sparse lift. It enforces the edge-deletion, arbitrary girth, and orientation requirements simultaneously. We do not need to identify Rödl's particular graphs with a spherical net. [Rödl](https://doi.org/10.1007/BF02579434) · [Harutyunyan–Puig i Surroca](https://arxiv.org/abs/2309.16565)

## A bounded-degree lift of any base

Let $F$ be any finite graph of chromatic number $s$ and maximum degree $\Delta$. Put $q=s-1$, $\alpha=1/(8q)$, and fix an integer $C>4/\alpha^2$. There is a finite graph mapping to $F$, of maximum degree at most $8C\Delta$ and girth greater than $g$, that has an orientation of dichromatic number $s$.

Replace each vertex by a fibre of $N$ clones for $N$ a large multiple of $8q$. Put no edges within fibres. Between fibres over adjacent vertices, include each potential edge independently with probability $C/N$ and give each included edge an independent fair direction.

With probability tending to one, between every choice of $\alpha N$ vertices on each side of any base edge there is an arc in each direction. The probability of failure is at most

```math
2|E(F)|4^N(1-C/(2N))^{\alpha^2N^2}
\le 2|E(F)|\exp\big(N\ln 4-C\alpha^2N/2\big)=o(1).
```

The sum of all degrees in a fixed fibre is a sum of independent Bernoulli variables of mean at most $C\Delta N$ and variance at most $C\Delta N$. With probability tending to one every fibre has degree sum at most $2C\Delta N$, since $F$ is fixed while $N$ grows. Also the expected number of undirected cycles of lengths three through $g$ is bounded by $\sum_{j=3}^g(C|V(F)|)^j$, independently of $N$. With probability tending to one there are fewer than $N/8$ such cycles.

Choose a realization with all three properties. Delete vertices of degree greater than $8C\Delta$ (at most $N/4$ per fibre) and one vertex from each short cycle (fewer than $N/8$ further deletions in total). Each fibre still has at least $N/2$ vertices. Any choices of surviving subsets inherit the arc property.

If a $q$-dicolouring existed, assign each base vertex a most frequent colour in its fibre. Each assigned colour occupies at least $N/(2q)$ vertices there. Suppose adjacent base vertices choose the same colour. Take $2\alpha N$ vertices of that colour on each side. Were their induced digraph acyclic, linearly order these $4\alpha N$ vertices topologically. In the first half, at least $\alpha N$ are on one side, so in the last half at least $\alpha N$ are on the opposite side. The arc property supplies an arc from this last subset back to the first, a contradiction. The fibre choices would properly $q$-colour $F$. Thus the lift needs at least $s$ acyclic classes. Pulling back a proper colouring of $F$ gives the upper bound for both parameters.

## A base with uniformly inexpensive cuts

Let $d=s-2$ and take a maximal $\eta$-separated net on the unit sphere in $\mathbb R^{d+1}$, with Euclidean chord distance. Join distinct net points $u,v$ when $\lVert u+v\rVert\le 2\eta$. Take $0<\eta<1/2$. All neighbours of $u$ lie within distance $2\eta$ of $-u$. Disjoint open ambient balls of radius $\eta/2$ about them fit into a ball of radius $5\eta/2$, giving maximum degree at most $5^{d+1}$.

This graph has chromatic number $d+2$ for all sufficiently small $\eta$. A proper $(d+1)$-colouring would cover the sphere by $d+1$ closed sets, taking the union of the closed $\eta$-balls about net centres of each colour and restricting to the sphere. By the Lusternik–Schnirelmann antipodal covering theorem one set contains antipodal points, putting two same-coloured centres within $2\eta$ of being antipodal. They are distinct and adjacent. For the matching upper bound use the $d+2$ closed spherical Voronoi cells of a centred regular simplex. No one cell contains antipodes, since a simplex vertex maximizing the inner product both at $x$ and at $-x$ would make all the simplex inner products equal at $x$, impossible for a unit vector. Compactness gives a positive minimum of $\lVert u+v\rVert$ over pairs in each cell. For sufficiently small $\eta$, assigning each net point to any containing cell is a proper colouring.

Apply the lift. Its vertices inherit net positions and its maximum degree is bounded by $M=8C5^{d+1}$ independently of $\eta$. Cut by a hyperplane through the origin with uniformly random unit normal $w$. Every edge has endpoints on the same side with probability at most $2\arcsin(\eta)/\pi$, by the angle formula for the random hyperplane. Hence, on **any fixed** $n$-vertex subgraph, the expected number of same-side edges is at most $Mn\arcsin(\eta)/\pi$. Choose $\eta$ so small that this is at most $\epsilon n$. Some cut witnesses the deletion bound for each subgraph.

For the fractional colouring choose all vertices whose net position $u$ satisfies $\langle w,u\rangle>\eta$. This set is independent, since two selected points would have $\lVert u+v\rVert>2\eta$. Each vertex is selected with the same probability tending to $1/2$ as $\eta$ decreases to zero. Choose $\eta$ sufficiently small also for that probability to be at least $1/(2+\epsilon)$. The distribution on the finitely many independent sets, scaled by its reciprocal inclusion probability, gives the fractional bound.

## Why counting all colourings misses these witnesses

Let $H$ be any $n$-vertex graph with a bipartition leaving $m$ edges inside the two parts. Remove their endpoints temporarily. One of the two clean sides contains a set $Z$ of at least $(n-2m)/2$ vertices. In the original graph $Z$ is independent and its vertices have no edges to their own original side. Start with the two side colours and give any subset of $Z$ a third colour. All $2^{|Z|}$ labelled colourings have the same $m$ monochromatic edges. Orient those edges consistently with any one linear order. This single event, of probability $2^{-m}$ under independent fair edge directions, makes every one of these colourings a dicolouring.

Thus the expected number of labelled three-dicolourings of a uniform orientation is at least $2^{n/2-2m}$. For $\epsilon<1/4$ this is exponentially large on **every** nonempty subgraph of the constructed graphs, even though for $s\ge4$ some orientation of the whole graph has zero such colourings. In particular one cannot always prove the conjecture by extracting a subgraph on which the expected total number of three-dicolourings is below one. Which rare orientations work in a general graph remains open.

### The same obstruction at two colours, including biased orientations

Fix $0<\tau\le1/2$. The graph can be chosen so that on **each** nonempty subgraph $H$, for **every** independent-edge orientation law in which each of the two directions of each edge has probability at least $\tau$, the expected number of labelled two-dicolourings is at least $2^{c|V(H)|}$. Here $c>0$ depends only on $s$ and $\tau$. This applies at the first unknown threshold, forcing dichromatic number three. The lower bound concerns the expectation of the number of colourings, and the same graph has an orientation of dichromatic number $s$.

To see this, keep the two colours of a bipartition with $m$ same-side edges and condition on those edges all following a prescribed linear order. This event has probability at least $\tau^m$. The original two-colouring is then a dicolouring. At least $n-2m$ vertices touch none of the conditioned edges. Each is a source with conditional probability at least $\tau^M$, since its degree is at most $M$ and all its incident edges remain independent. Write $Y$ for the number of these sources. In each realization, flip the colours on any subset of the sources. A source belongs to no directed cycle, so this produces at least $2^Y$ distinct two-dicolourings. By convexity of the exponential, their unconditional expectation is at least

```math
\tau^m 2^{(n-2m)\tau^M}.
```

The degree bound $M$ was fixed before choosing the mesh. In the spherical construction one can therefore impose an edge-deletion budget $m\le\rho n$ smaller than the requested $\epsilon n$, choosing

```math
0<\rho\le\min\left(\epsilon,\frac{\tau^M}{2(2\tau^M+\log_2(1/\tau))}\right).
```

The displayed expectation is at least $2^{n\tau^M/2}$, uniformly over the subgraph and the orientation law. A uniform first-moment proof on an extracted subgraph, even with an arbitrary fixed allowance for edge bias, consequently cannot establish the full theorem.

### Full dichromatic number with exponentially high probability

For prescribed $s,g,\epsilon,\tau$ the two phenomena can occur under the **same** orientation law on the same fixed graphs. There are arbitrarily large such graphs for which every independent orientation law with directional probabilities in $[\tau,1-\tau]$ gives dichromatic number $s$ with probability at least $1-\exp(-c'|V(G)|)$, and yet gives exponentially many labelled two-dicolourings in expectation on every nonempty subgraph. Here the bound on maximum degree may depend on $s$ and $\tau$. Both exponential constants are positive and independent of the order along the family. The majority step for blow-ups is also used for dense fibres by Mohar and Wu. [Mohar–Wu, Section 3](https://arxiv.org/abs/1510.05982)

Choose $C$ large enough that $C\tau\alpha^2>\ln4+1$, then set the degree bound and choose the mesh and deletion budget as above. In the random undirected lift over this fixed net, independently mark each included edge with probability $2\tau$ and orient the marked edges fairly. Before conditioning on the undirected host, a particular direction across potential clone vertices has probability $C\tau/N$. The probability that any two prescribed-size opposite subsets anywhere lack a marked arc in some direction, summed over all such choices, is at most

```math
2|E(F)|\exp\big(N\ln4-C\tau\alpha^2N\big).
```

Consequently the conditional failure probability given the undirected host is at most $\exp(-N/2)$ for a proportion tending to one of hosts, by Markov's inequality. The undirected degree and short-cycle bounds also hold for a proportion tending to one. Fix a host satisfying all three conditions and make the earlier deletions using the undirected host alone. Every required pair of surviving subsets is also a pair of subsets of the original fibres. Hence with probability at least $1-\exp(-N/2)$ the marked arcs alone rule out a $(s-1)$-dicolouring on the surviving vertices. Every completion of those partial directions retains that conclusion. Since the surviving graph has at most $N|V(F)|$ vertices, one may take $c'=1/(2|V(F)|)$.

For any product law as in the claim, couple the orientations to this same marked experiment. On unmarked edges choose directions independently so that the final probability of one prescribed direction is $p_e$: when $\tau<1/2$ use probability $(p_e-\tau)/(1-2\tau)$. When $\tau=1/2$ all edges are marked already. This gives the specified independent law for each choice of its probabilities. The event certified by the marked arcs is common to all completions. The two-colour expectation lower bound applies separately to every subgraph of this fixed host.

Thus even for the whole graph, the probability that any two-dicolouring exists can be exponentially small while its expected number is exponentially large. Counting distinct labelled colourings gives too much weight to the orientations admitting many of them.
