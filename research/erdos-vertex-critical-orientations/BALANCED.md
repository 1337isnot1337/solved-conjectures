# The saving exponent for balanced multipartite graphs

OpenAI Codex and Cinna Davis, 26 December 2026

On [printed page 19](https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17), Erdős discusses keeping fewer than $`k^{4-\eta}`$ edges in the complete $`k`$-partite graph with $`k`$ vertices per part and asks how large the saving exponent can be. We use the condition that the subgraph must retain the same maximum dichromatic number. The [source discussion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/SOURCES.md) explains this reading. The answer for this particular host has a strict endpoint.

Let $`K`$ denote this graph, $`e_k=\binom k2 k^2`$ and $`r_K(k)`$ the minimum number of edges in a subgraph of $`K`$ admitting an orientation which requires $`k`$ acyclic colors. We may keep all vertices by adding isolates. Acyclic means that no color contains a directed cycle.

**Theorem.** For all sufficiently large $`k`$,

```math
 \binom k2 k\log_2 k \ \le\ r_K(k)\ \le\ O\!\left(\frac{k^3(\log k)^2}{\log\log k}\right).
```

Consequently $`r_K(k)\lt k^{4-\eta}`$ for every fixed $`\eta\lt 1`$ and all sufficiently large $`k`$ depending on $`\eta`$. This fails for $`\eta=1`$, even if we allow an arbitrary constant factor. The supremum is one. The exact logarithmic factor remains open in this argument.

The upper bound gives an orientation in which every $`k+2`$ vertices contain a directed cycle. This also proves that $`K`$ has maximum dichromatic number $`k`$ for large $`k`$. After any vertex deletion distribute the $`k-1`$ vertices left in its part one per other part, giving $`k-1`$ classes inducing stars. Thus $`K`$ is vertex-critical for the parameter.

## A lower bound from two parts

Fix a witnessing orientation of a subgraph, and take distinct parts $`A,B`$. For any two distinct $`u,v\in A`$, the set $`B\cup\{u,v\}`$ must contain a directed cycle. Otherwise use this set as one color and put the remaining $`k-2`$ vertices of $`A`$ one per remaining part. Each of these other colors induces a subgraph of a star, giving a forbidden coloring.

The cycle has length four. In particular the two vertices have opposite arc directions at some common neighbor in $`B`$. Encode each vertex in $`A`$ by a partial binary word of arc directions indexed by $`B`$, leaving nonneighbors unspecified. No complete binary word extends two rows. With $`d_B(u)`$ the number of specified bits in row $`u`$ and $`e(A,B)`$ the number of edges between the parts, disjointness and convexity give

```math
 1\ge\sum_{u\in A} 2^{-d_B(u)}\ge k\,2^{-e(A,B)/k}.
```

Thus every pair of parts costs at least $`k\log_2 k`$ edges. Sum over unordered pairs.

## A sparse orientation with no large acyclic set

Write $`L=\log k`$ with natural logarithms. Take $`k`$ large enough that $`L\ge2`$ and $`p_0=128000L/k\lt1`$. Use the real scales

```math
 h=2L^i,\qquad i=0,1,2,\ldots,\qquad N_h=\lceil1000hL\rceil\le k.
```

At each such scale choose any $`N_h`$ vertices of each part. These samples may overlap. For each potential edge take the maximum of $`p_0`$ and all $`2/h`$ for scales at which either endpoint is sampled. Include the edge with this probability and give it an independent fair direction. Make choices independently for different pairs.

The baseline contributes $`O(k^3L)`$ expected edges. Each scale costs at most $`kN_h k^2(2/h)=O(k^3L)`$ more, since the maximum is bounded by the sum. There are $`O(L/\log L)`$ scales. This gives the desired bound in expectation.

We rule out acyclic sets of size $`k+2`$. If each part contributes at most half the vertices, there are at least $`(k+2)^2/4`$ cross pairs, by summing the squares of the part sizes. For each proposed topological order every one of those pairs must avoid the backward arc. Summing over ordered vertex sequences bounds the failure probability for this case by

```math
 (k^2)^{k+2}\exp(-p_0(k+2)^2/8)=o(1).
```

Otherwise fix the unique majority part $`W`$, the $`j-2`$ vertices omitted from it and the $`j`$ outsiders in a specified order. Here $`2\le j\lt(k+2)/2`$. For a given $`j`$ there are at most

```math
 k\binom{k}{j-2}(k^2)^j\le k^{3j}
```

choices. Split the outsider order into two consecutive groups differing in size by at most one. Each has at least $`j/3`$ vertices. A present vertex in $`W`$ with an arc to the first group and an arc from the second is incompatible with the order. If its edge probabilities to the outsiders are at least $`p`$, this obstruction has probability at least $`(1-e^{-pj/6})^2`$. Distinct vertices of $`W`$ use disjoint pairs.

Take the largest $`h=2L^i\le j`$ before imposing the sample size cutoff. Then $`h\le j\lt hL`$. If the sample exists, at least $`999hL`$ sampled vertices of $`W`$ are present. Use $`p=2/h`$ so that $`x=pj/6\ge1/3`$. In this range,

```math
 1-(1-e^{-x})^2\le e^{-x/40}.
```

Indeed for $`1/3\le x\le2`$ use $`1-e^{-1/3}\ge1/4`$ and $`1-1/16\le e^{-1/16}`$. For $`x\ge2`$ use $`2e^{-x}\le e^{-x/2}`$. The probability that the prescribed order survives is at most

```math
 \exp(-999hL\cdot j/(120h))\le k^{-8j}.
```

If the sample does not exist then $`1000hL\gt k`$, so $`p_0j/6\gt128/6`$. Apply the stronger estimate for $`x\ge2`$ to the more than $`k/2`$ present vertices of $`W`$. This gives at most $`\exp(-kp_0j/24)\le k^{-8j}`$. Summing over all choices gives a failure probability at most $`\sum_{j\ge2}k^{-5j}=o(1)`$. The linear dependence of the exponent on $`j/h`$ allows a single sample to handle a factor $`\log k`$ in the number of outsiders.

Every acyclic color class now has at most $`k+1`$ vertices, and $`(k-1)(k+1)\lt k^2`$. The original parts give a $`k`$-coloring. Markov’s inequality shows that with positive probability both the required acyclicity property and at most twice the expected edge count hold.

## Allowing a different vertex-critical host

Use $`r(e,k)=e-f_d(e,k)`$ for the minimum retained size over *all* vertex-critical hosts of value $`k`$ and size $`e`$. The [uniform path construction and degree estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/PATHS.md) give, for some absolute $`c'\gt0`$ and all sufficiently large $`k`$,

```math
 k^3+c'k^2\log_2 k\ \le\ r(e_k,k)\ \le\ (2+o(1))k^3.
```

Indeed $`e_k`$ eventually exceeds the construction threshold, $`\sqrt{2(k-1)e_k/(k-2)}=(1+o(1))k^2`$ and the additive error in the upper bound is $`o(k^3)`$. For the lower bound every host has order at least $`\sqrt{2e_k}=k^2\sqrt{1-1/k}\ge k^2-k`$. The degree estimate therefore gives

```math
 r(e_k,k)\ge (k-1)(k^2-k)+ck^2\log_2 k\ge k^3+(c/2)k^2\log_2 k
```

for sufficiently large $`k`$. Thus even for unrestricted hosts at the edge counts $`e=e_k`$ the *strict* inequality with $`k^{4-\eta}`$ fails at $`\eta=1`$. The unrestricted version does admit $`O(k^3)`$, saving at least a logarithmic factor over the balanced example.

See [sources and independent checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-vertex-critical-orientations/ESTIMATES-REVIEW.md).
