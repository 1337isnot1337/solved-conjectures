# Two-sided switch loads for clustered graph packing

**Status:** Structural partial for Bollobás–Eldridge–Catlin. Direct written audit only. No independent review, formal verification, priority claim, or general BEC resolution.

Use the red blocks and blue columns of the [one-sided switch-load result](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7653798571). Red block $i$ has an equitable proper $L$-coloring with $k_i$ vertices per color, its own $k_i$ rows, and a hard bipartite allowed graph between its colors and the $L$ columns. The sum of $k_i$ is $s$, and $k_i\le K$. Each blue column has $s$ vertices, and now also has its **own hard bipartite allowed graph** between its vertices and the $s$ rows. All allowed graphs have perfect matchings. In each allowed graph delete pairs that belong to no perfect matching.

For an available pair $ab$ in any of these factors, minimize over all perfect matchings $f$ containing $ab$ the number of sources $z$ with both $zb$ and $af(z)$ allowed. Require this minimum $M(ab)$ to be at least four; the pair gets weight $1/(M(ab)-3)$. Unavailable pairs have weight zero. Let red and blue row and column weight sums in their respective allowed graphs be bounded by $H_R$ and $H_B$. The minima are minimum-cost matching certificates as in the one-sided theorem.

For a red vertex $u$, let $r(u)$ be its fixed row rank in its block; for a blue vertex $x$, let $c(x)$ denote its column. Write $a(u,x)$ for the weight of assigning the color of $u$ to $c(x)$, and $b(u,x)$ for the weight of assigning $x$ to $r(u)$. Write $g(u,x)=a(u,x)b(u,x)$. Call a pair with positive $g$ a feasible first pair; some such pairs may be locally feasible without occurring in an actual packing. For each such pair define
```math
Q(u,x)=\sum_{v\in N_R(u),\,y\in N_B(x)}g(v,y),
```
omitting terms with $v$ in the same red block as $u$ and $y$ in the same blue column as $x$. Let $Q$ be the maximum, or zero if an empty collection is encountered. Then a packing respecting **both** families of lists exists whenever
```math
16H_RH_B(K+1)Q\le1 .
```
The stronger directly checkable certificate is that the sum of the masses defined below over the endpoints of each collision is at most one quarter; the uniform bound is a sufficient way to verify it.

## Proof

Independently take a uniform allowed matching in each red and blue factor, and identify the red and blue occupants of each cell. Forbid canonical edge collisions. Same-block red endpoints have distinct colors and cannot both use the same column, so the omitted terms cannot be collisions. Inconsistent assignments in any factor are discarded. Join events sharing a source or target endpoint in any common factor, treating the four red and four blue endpoints as incidences with their respective factor.

Fix an event and condition on avoiding arbitrary nonneighbors, assuming positive avoidance probability. Switch out of each prescribed pair by a swap with an eligible partner in its original matching, just as in the one-sided proof and [Coulson–Perarnau](https://arxiv.org/abs/1711.02916). At most three sources per choice are excluded by other prescribed sources and previous partners: each factor contains at most two prescribed pairs. All swaps are disjoint. Every new assignment pair touches an event endpoint, so no avoided nonneighbor appears. Reading the new preimages of prescribed targets recovers every partner, then inverting the swaps recovers the original assignment. Thus the product of the four prescribed weights bounds conditional collision probability; for first pair $(u,x)$ and second pair $(v,y)$ it is $g(u,x)g(v,y)$.

Define an endpoint mass to be the sum of these conditional bounds over incident events. With a fixed first pair the mass over second pairs is at most $g(u,x)Q(u,x)$. Multiplicities from oriented representations only increase an upper bound. The sums of $g$ over candidates for the first pair are bounded as follows.

- Red domain: at most $k_i$ red vertices of the fixed color. For each, sum over columns using its red row weight sum and over blue vertices using the blue column weight sum at its fixed row. The bound is $k_i H_RH_B$.
- Red range: the red block and column are fixed. Sum over the colors with their red weight sum for that column, at most $k_i$ red vertices per color, and over the blue candidates bounded by $H_B$ for each row. The bound is $k_i H_RH_B$.
- Blue domain: the first blue vertex is fixed. Sum its blue weights over rows; in each row the red block and rank are fixed, leaving one candidate per color and red column weight sum at most $H_R$. The bound is $H_RH_B$.
- Blue range: the grid cell is fixed. The weighted sum over blue vertices is at most $H_B$ and over red vertices at that row and column at most $H_R$. The bound is $H_RH_B$.

Counting at most four endpoints on each side, every event sees an adjacent mass sum at most $4H_RH_B(K+1)Q$. Give each event twice its bound as local-lemma weight. The uniform gate bounds the adjacent weight by one half. It also bounds each event's own weight below one, by the mass of any of its endpoints. For the stronger certificate, take the mass over all incident events at each of an event's endpoints, including the event itself; the same conclusions follow. The product of complementary adjacent weights is at least one half, so the conditional lopsided local lemma gives the required packing.

## Regime with two independent families of incomplete short lists

In each red factor use patches of size $P\ge30$, with internal minimum allowed degree $0.8P$; in each blue factor use patches of size $T\ge30$, with internal minimum allowed degree $0.8T$. Assume the indicated patch sizes divide the corresponding orders. The patch argument from the one-sided result gives $H_R,H_B\le2$ and each pair weight bounded by $2/P$ or $2/T$ on the respective side. Therefore it is enough that for each first pair there are at most $PT/[256(K+1)]$ compatible neighbor pairs: red neighbor $v$ can use $c(y)$ and blue neighbor $y$ can use $r(v)$, counting with the stated same-column omission. One can use independent incomplete patch graphs on both sides, including graphs with no complete rectangles of side proportional to their patch sizes. This certificate depends on the intersection of the red and blue restrictions; it does not demand low total blue degree or require that either side be replaced by complete lists. At $L=s+2$ with both maximum degrees $s$ this is a restricted exact-threshold packing result. The joint-load certificate is additional; there is no claim that the exact degree-product bound supplies it in general.

This uses the established switching and local-lemma mechanisms, not a claim of priority for those techniques. The unresolved full-statement scope remains bounded by the primary results of [Kim–Liu](https://arxiv.org/abs/2612.10346v1), [Lin–Yang](https://arxiv.org/abs/2612.05794v1), and the [Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044).
