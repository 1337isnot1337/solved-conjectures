# The three-factor obstruction for every even order

[Erdős #425(ii)](https://www.erdosproblems.com/425) · [Issue #1163](https://github.com/1337isnot1337/solved-conjectures/issues/1163) · [Sources and scope](sources.md)

**Research result, 11 December 2026.** This is a partial theorem with a written proof. The extremal question in the last section is open. No Lean verification or independent review is claimed.

Fix an even integer $`r\ge4`$. Call $`A\subseteq[1,n]\cap\mathbb N`$ admissible if distinct $`r`$-element subsets have distinct products, even if they overlap. Write

```math
\alpha=\frac12+\frac1{2r},\qquad
\beta=\frac12-\frac1{2r},\qquad
\gamma=\frac1r .
```

**Theorem.** Apart from at most $`\pi(n)+O_r(n^\alpha)`$ members, an admissible set has the following description.

1. Each remaining integer has a representation $`xyz`$ with
   $`n^\gamma\lt x,y,z\lt n^\beta`$ and $`xy,xz,yz>n^\alpha`$.
2. With separate copies of the integers for the three coordinates, the triples form a linear three-partite hypergraph. That is, two distinct triples agree in at most one place.
3. There are no two disjoint nonempty collections of at most $`r`$ edges each with the same degree at every vertex. We call such a pair a **trade**.

In particular the conjectured bound holds for sets in which every number either has a prime divisor greater than $`n^\alpha`$ or splits into two factors at most $`n^\alpha`$ each. This includes sets of primes and semiprimes. The coefficient of $`\pi(n)`$ is one. The proof separates that coefficient from the error term before counting triples.

## A bound with leading coefficient one

We may assume $`|A|\ge 2r`$. Equal products of two different $`j`$-subsets for $`1\le j\le r`$ would persist after padding both by the same $`r-j`$ unused elements. Consequently, in any bipartite graph made by representing distinct members as products $`uv`$ once each, the girth exceeds $`2r`$. The two alternating edge sets of a shorter cycle would have equal products.

For a bipartite graph of girth greater than $`2r`$ with side sizes at most $`s,t`$ and $`e`$ edges we use

```math
e\le s+t+2s^{1/2+1/r}t^{1/2}. \tag{1}
```

Here either side can be designated first. Repeatedly remove vertices of degree at most one. At most $`s+t`$ edges disappear. If a nonempty core remains with $`m`$ edges, start a walk of length $`r=2k`$ with a uniform edge oriented from the first part to the second. Continue uniformly without immediately retracing an edge. At each step the oriented edge is uniform in its direction, since each possible continuation from a vertex of degree $`d`$ receives contributions from $`d-1`$ predecessors with transition probability $`1/(d-1)`$.

The entropy of the walk is the sum of the initial $`\log m`$ and the conditional entropies of the choices. A departure after the first step from a part of size at most $`s`$ contributes at least

```math
\frac1m\sum_v d_v\log(d_v-1)
\ge \frac1m\sum_v d_v\log d_v-\log 2
\ge \log\frac{m}{2s}
```

by minimum degree two and convexity of $`u\log u`$. The same applies to the other part. These walks are simple and uniquely determined by their ordered endpoints, since otherwise there would be a cycle of length at most $`2r`$. Both endpoints are in the first part. Thus

```math
\log m+(k-1)\log\frac{m}{2s}+k\log\frac{m}{2t}
\le 2\log s.
```

Exponentiation proves (1). This is the usual non-returning-walk argument for the irregular Moore bound. Keeping the discarded edges separate will matter.

## Two types already within the error budget

**Large primes.** For each $`a`$ with a prime divisor $`p>n^\alpha`$, that divisor is unique. Use the edge $`(a/p,p)`$. For $`P=2^j n^\alpha`$, $`j\ge0`$, group the edges with $`P\lt p\le 2P`$. Take $`s=n/P`$ and let $`t`$ be the actual number of primes in this interval used by the group. The sum of the $`t`$ terms in (1) is at most $`\pi(n)`$. The $`s`$ terms sum to at most $`2n^\beta`$. Since $`t\le 2P`$, the nonlinear terms sum to

```math
O_r\left(\sum_{j\ge0}n^{1/2+1/r}(2^jn^\alpha)^{-1/r}\right)
=O_r(n^{1/2+\beta/r})=o(n^\alpha).
```

**Two bounded factors.** For every integer admitting a representation $`uv`$ with $`u\le v\le n^\alpha`$, choose one such representation. Partition by $`S/2\lt u\le S`$ with $`S=2^{-j}\sqrt n`$, $`j\ge0`$. In (1) we may take $`s=S`$ and $`t=\min(n^\alpha,2n/S)`$. To avoid summing the cap $`n^\alpha`$ over many small scales, put all $`u\le n^\beta`$ in a **single** group with $`s=n^\beta,t=n^\alpha`$, using the dyadic groups only above this cutoff. The single group contributes $`O_r(n^\alpha)`$. In the other groups the linear terms sum to $`O(n^\alpha)`$ by geometric summation, and the nonlinear terms sum to

```math
O\left(\sum_{j\ge0}\sqrt n\,(2^{-j}\sqrt n)^{1/r}\right)
=O_r(n^\alpha).
```

## Compressing the remaining factorizations

For a remaining $`a`$, start with its prime factors, with multiplicity. All are at most $`n^\alpha`$. Repeatedly merge two factors if their product is at most $`n^\alpha`$. At termination at least three factors remain, since even a single factor would give an allowed split using 1. Four factors would give two disjoint pairs each of product greater than $`n^\alpha`$, impossible since $`2\alpha>1`$. Thus exactly three remain. Their pair products imply each is less than $`n^{1-\alpha}=n^\beta`$, and then each is greater than $`n^{\alpha-\beta}=n^\gamma`$.

Order one such triple for each remaining integer. To make it linear, consider the first two coordinates as a single vertex $`(x,y)`$ and join it to $`z`$. Discard from consideration for the moment every pair vertex of degree one. In the graph on the repeated pairs, let the edge count be $`E`$. There are at most $`E/2`$ pair vertices and at most $`s=n^\beta`$ third coordinates. The same alternating product argument applies with the pair vertex weighted by $`xy`$, even if different vertices represent the same integer. Hence

```math
E\le s+E/2+2s^{1/2+1/r}\sqrt{E/2},
\qquad E=O_r(s^{1+2/r})=O_r(n^{\alpha-1/r^2}).
```

The last step follows by considering separately $`E\le 4s`$ and $`E>4s`$. Delete all edges on repeated pairs for each of the three choices of two coordinates. The union of the deletions costs $`o(n^\alpha)`$ and leaves a linear hypergraph. A trade would give equal products on distinct sets of the same size, proving the final assertion.

## What remains at order four

In a linear three-partite triple system the only possible trades of size at most four have a simple description. For each coordinate value match its occurrences on one side of the trade to its occurrences on the other. The result is a simple cubic bipartite graph on the two edge collections. Simplicity follows because two distinct triples cannot agree twice. Thus the side size is at least three. At three the graph is $`K_{3,3}`$. At four it is $`K_{4,4}`$ minus a perfect matching, the cube graph. Each coordinate supplies one perfect matching. Conversely, assigning equal coordinate values at the ends of these matched pairs gives a trade whenever the six or eight triples are distinct. Values on different matching edges **may coincide**. Testing only copies with all twelve cube labels distinct can miss a collision.

One sufficient upper bound at $`r=4`$ is therefore $`O(n^{5/8})`$ triples in the region above when the two matching patterns are forbidden, including identifications of values. The argument does not give this bound. Conversely, three-partite linear systems on parts of size $`q`$ avoiding these patterns with $`\gg q^{15/8+\varepsilon}`$ edges for any fixed $`\varepsilon>0`$ along an unbounded sequence would **disprove** the conjecture. Assign different primes to all $`3q`$ vertices, using primes $`O(q\log q)`$, take their edge products and add every unused prime up to $`n`$, the cube of the largest assigned prime. Unique factorization cancels the unused primes in any collision and leaves a trade after common edges are removed. The loss of $`3q`$ primes and the logarithms in $`n`$ are absorbed by the power gain.

The [Gishboliner–Shapira construction](https://www.math.tau.ac.il/~asafico/grid.pdf) excludes the three-by-three grid. The four-edge trade is an additional requirement. This is where the reduction stops.
