# Shared-terminal amplification

**Partial result for [Gallai's path decomposition conjecture](README.md), Erdős #583.** This gives an exact fractional reformulation, not a proof of its inequality.

Let $`H`$ be a connected simple graph, let $`S`$ be a nonempty set of marked vertices, and write $`h=|V(H)|`$ and $`s=|S|`$. Form $`H_r`$ from $`r`$ copies of $`H`$ by identifying all corresponding vertices of $`S`$, retaining only one copy of each edge internal to $`S`$. The result is connected and simple, with $`r(h-s)+s`$ vertices.

## An exterior-endpoint test

Let $`c_H(S)`$ be the minimum, over all path partitions of $`H`$, of the total number of endpoint occurrences outside $`S`$. There is no constraint on the local path count. Then
```math
2p(H_r)\ge r c_H(S).
```
Indeed delete the shared edges, restrict a global partition to the copies, and split at every occurrence of a mark. This preserves all endpoints outside $`S`$: every unmarked vertex belongs to just one copy, with all its incident edges still there. Insert the edges of $`H[S]`$ as singleton paths into each local partition; this adds no exterior endpoints. This proves the bound.

Thus an instance with $`c_H(S)\gt h-s`$ gives a Gallai counterexample on at most $`(s+2)(h-s)+s`$ vertices: take $`r=s+2`$, so the lower bound exceeds the order plus one. Conversely, the universal exterior-endpoint inequality $`c_H(S)\le h-s`$ implies Gallai: add a new leaf $`z`$ to any nonempty connected graph on $`n`$ vertices and use $`S=\{z\}`$. The only endpoint occurrence at $`z`$ brings the total to at most $`n+1`$. Trimming the leaf gives at most $`\lfloor(n+1)/2\rfloor`$ paths in the original graph. These implications concern the exact exterior cost, not the number of endpoints achieved in one chosen minimum-cardinality partition. Fan's [endpoint method](https://www.sciencedirect.com/science/article/pii/S0095895604000875) gives related bounds for special even-degree subgraphs; the [single-root and connector-copy amplifiers](COPY-AMPLIFIERS.md) use different constructions.

## An exact asymptotic rate

A local partition here covers $`H-E(H[S])`$, with no marked vertex internal to any local path. It records only the number of pieces of each type:

- a free path, with neither end in $`S`$;
- a ray at $`u`$, with $`u\in S`$ its sole marked vertex;
- a transit between two distinct marks $`u,v`$, with no other marks.

A pattern is either one free path, or a nonempty sequence of distinct marks. Put one transit on each successive pair of marks, and allow one ray at each end. For a sequence of length one this allows one or two rays at the same mark, but rules out a pattern with no pieces. Let $`b_D`$ be the vector of type counts of a local partition $`D`$, and $`t_P`$ the vector of pattern $`P`$. Define $`\lambda`$ by the finite linear program
```math
\begin{aligned}
\text{minimize}\quad & \sum_P y_P,
\\ \text{subject to}\quad & \sum_D x_D b_D=\sum_P y_P t_P,\qquad
\sum_D x_D=1,\qquad x_D,y_P\ge0.
\end{aligned}
```
It is feasible by taking pieces singly. An optimum exists and can be taken rational: the polytopes have rational data and the objective can be bounded above by the all-singleton solution. Then
```math
p(H_r)=r\lambda+O_{H,S}(1).
```

**Lower bound.** Delete the shared edges from a global partition of $`H_r`$, increasing the number of nonempty paths by at most $`|E(H[S])|`$. Now cut these paths at the marks to obtain the local partitions and the global patterns. A global path never visits a mark twice, so each pattern is allowed by the definition. Divide both counts by $`r`$. Hence $`p(H_r)\ge r\lambda-|E(H[S])|`$.

**Upper bound.** Multiply a rational solution by a denominator $`d`$ to obtain $`d`$ local partitions, with integral pattern counts. Match all slots of each type to distinct occurrences of that type in the partitions. At this stage a pattern may use pieces of the same copy and fail to lift. Make $`L=s+1`$ replicas of this entire template. In replica $`i`$ of a pattern, for slot $`j=0,\ldots,k-1`$ use the assigned piece from replica $`i+j\bmod L`$ of its local copy. Since $`k\le s+1`$, no two slots in the same pattern use the same local copy. They therefore have disjoint interiors outside $`S`$, and the sequence of distinct marks ensures the lifted path is simple. Every piece occurrence is used exactly once: fixing any slot gives a permutation of the replica indices. The resulting $`Ld\lambda`$ paths cover a block of $`Ld`$ copies without shared edges. Repeat the block on disjoint groups of private vertices, using the same marks. Cover the bounded number of remaining copies and the shared edges by single-edge paths. This proves the asserted constant error, with no divisibility assumption on $`r`$.

In particular, a rational dual certificate for $`\lambda\gt(h-s)/2`$ would disprove Gallai. The universal inequality $`\lambda\le(h-s)/2`$ is also sufficient, since each pattern has at most two exterior endpoint occurrences. Indeed the weighted exterior count of every local profile is at least $`c_H(S)`$ (restore the shared edges singly), hence $`2\lambda\ge c_H(S)`$. For $`|S|=2`$ with marks $`u,v`$, an equivalent objective over averaged local profiles is
```math
f+t+\frac{(a-t)_++(b-t)_+}{2},
```
where $`f`$ counts free pieces, $`t`$ transits, and $`a,b`$ rays at $`u,v`$. Each transit needs its own pattern and may absorb up to one ray at each end. Match as many rays to transit ends as possible, then pair leftover rays at their mark, in the fractional counts. This is optimal since each leftover ray-only pattern handles at most two.

The LP can be strictly stronger than the exterior count. For $`H`$ the two-edge path with its two ends marked, the all-transit partition has exterior cost zero. Averaging fraction $`x`$ of the transit profile with fraction $`1-x`$ of the two-ray profile gives objective $`\max(x,1-x)`$, with minimum $`1/2`$. This reaches but does not exceed the conjectured threshold. It illustrates the capacity constraint: each simple path can use the shared pair only once.

No violating profile is proved here. The specific next test is whether the two-mark objective can be bounded at a tight odd-order even/even lock, or certified above its threshold for a local graph.

## Two classes of upper certificates

**Contracting the marks.** Delete the shared edges and identify $`S`$ with a single root $`w`$ to form $`Q`$. Suppose no private vertex has two neighbors in $`S`$, so $`Q`$ is simple. A path partition of $`Q`$ projects back to local pieces by splitting at $`w`$, and has no transits: an original path visits $`w`$ at most once. In the fractional template, pair the rays at each mark, at cost one-half per ray, and use every free piece on its own. This gives $`\lambda\le c_Q(\{w\})/2`$. In particular, any single-root theorem giving $`c_Q(\{w\})\le |V(Q)|-1`$ proves the desired bound for this pair $`H,S`$; the contracted graph has only $`h-s+1`$ vertices. This argument does not identify parallel edges silently.

**Marks form a vertex cover.** Each private vertex $`x`$ is the center of a star with $`d\ge1`$ distinct marked neighbors. Solve the LP independently for the star. For odd $`d`$ choose one ray and pair the other neighbors into transits. For even $`d`$ average a partition with no rays and one with two rays. Average these profiles over all permutations of the neighbors. In both cases the average profile has one ray and $`(d-1)/2`$ transits, each uniformly distributed among marks or unordered mark pairs respectively. Half of a pattern traversing all $`d`$ neighbors in a uniformly random order, with a ray at both ends, has precisely this average profile. For $`d=1`$ this is the two-ray pattern at a single mark. Since the star pieces partition distinct edges, independent choices of their local profiles concatenate into a valid local profile for $`H`$ (pieces may share marked vertices). Add their pattern solutions. This proves $`\lambda\le(h-s)/2`$ whenever $`S`$ is a vertex cover. If every private vertex is adjacent to every mark, equality follows from edge count: a simple path in the graph without shared edges has at most $`2s`$ edges, and every copy contributes $`s(h-s)`$ edges.

**A Fan-type private core.** Suppose the subgraph of $`H`$ induced by the even-degree private vertices has triangle-free blocks of maximum degree at most three. In $`H_r`$, add at most one leaf per shared mark to make every mark odd. The even-degree-induced graph then consists of disjoint copies of that private subgraph; all fresh leaves are odd. [Fan's floor theorem](https://www.sciencedirect.com/science/article/pii/S0095895604000875) bounds the augmented graph by half its order, rounded down. Trimming the leaves cannot increase the path count. Divide by $`r`$ and let $`r`$ grow to obtain $`\lambda\le(h-s)/2`$. Thus the published theorem certifies the full shared-terminal pattern inequality, not just the exterior endpoint bound, on these private cores.

The [denominator-free rounding bound](ROUNDING-SHARED-TERMINALS.md) also constructs a near-optimal partition for an arbitrary copy count, with explicit polynomial additive error.

[Reproducible checks](verify_shared_terminals.py): exact rational primal and dual certificates, explicit path lifts, and independent small exact-cover comparisons. The checker uses SciPy to find candidate LP solutions and verifies them with Python fractions before using them.
