# Shorter proofs for degree-two vertices

The [general degree-two theorem](DEGREE-TWO.md) covers every score. This note gives two shorter arguments that use only the [ordering lemmas and the step onto a geodesic](DEGREE-TWO.md#moving-a-degree-two-vertex-onto-a-geodesic) from that proof. We use the notation and the endpoint results of [Chandran et al., Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4).

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton path and a vertex of degree two. If every clique has order at most $`k`$, then every integer from $`3k+2`$ through $`c(G)`$ is the general position number of an orientation of $`G`$. Here $`c(S)`$ is the largest order of a transitively orientable induced subgraph of $`G[S]`$, and $`c(G)=c(V(G))`$.

**Corollary.** If $`G`$ is triangle-free, the spectrum is exactly $`[2,c(G)]`$. Indeed $`k=2`$ gives every score from eight to the maximum. A [direct argument](#scores-five-through-seven-without-enumeration) completes the interval. The graph may contain five-cycles. The [first example](DEGREE-TWO.md#an-example-outside-the-separating-pair-positions) has unbounded maximum degree and requires an unbounded number of deletions to become bipartite.

## Following a path from one neighbour

Let $`x`$ have neighbours $`p,q`$. Fix a target $`3k+2\le t<c(G)`$. Let $`P`$ be a path starting at $`p`$ which avoids $`x`$ and meets $`q`$ only at its last position, if at all. Suppose the vertices outside $`P`$ and $`x`$ are partitioned into two sets $`C,D`$, each supporting a spanning path. Either may be empty. We claim the score $`t`$ occurs whenever

```math
c(C)+c(D)+2\le t.
```

Remove vertices of $`P`$ successively from the start, stopping before $`q`$ if present. The final residual capacity is at most $`c(C)+c(D)+2`$, allowing for $`x,q`$. Since each step decreases capacity by at most one, some nonempty removed prefix $`A`$ leaves capacity exactly $`t`$.

The remaining vertices other than $`x`$ consist of $`C,D`$ and the unused suffix of $`P`$. If they contained no induced three-vertex path, each of these three sets would be a clique, since a connected noncomplete graph contains such a path. The remaining capacity including $`x`$ would then be at most $`3k+1`$. Hence the [degree-two argument](DEGREE-TWO.md#moving-a-degree-two-vertex-onto-a-geodesic) applies.

## Choosing between a crossing edge and two ends

We may assume $`x`$ is internal to the Hamilton path. If it is an endpoint, read the path from that endpoint. For a path $`x,p,M,q,F`$ use the order $`M`$ reversed, then $`p,x,q,F`$. This works also when $`M`$ is empty.

Write the path as $`L,x,W`$ with $`p`$ last in $`L`$ and $`q`$ first in $`W`$. The maximum score already occurs, so take $`3k+2\le t<c(G)`$. In particular $`t\le c(L)+c(W)`$. If $`W`$ is a clique, use $`L`$ in reverse for $`P`$, with $`C=\varnothing`$ and $`D=W`$. The previous bound holds since $`c(W)\le k`$. The other clique case follows by symmetry.

Read each side from its outer end toward $`x`$. For $`a\in L`$ and $`b\in W`$ let $`C_a,D_b`$ be their respective strict prefixes in these orders. Suppose some edge $`ab`$ satisfies

```math
c(C_a)+c(D_b)+2\le t.
```
Use the path from $`p`$ back to $`a`$, then across to $`b`$ and back to $`q`$ along the other side. The two sets left over apart from $`x`$ are exactly $`C_a,D_b`$. The previous construction gives $`t`$.

Otherwise let $`a_0,b_0`$ be the orders of the shortest noncomplete prefixes on the two sides. Each is a clique plus one vertex and has order at most $`k+1`$. Each admits a transitive orientation by making the extra vertex a source and ordering the clique with its non-neighbours first. Thus

```math
a_0+b_0\le 2k+2\le t\le c(L)+c(W).
```
Write $`t=i+j`$ with $`a_0\le i\le c(L)`$ and $`b_0\le j\le c(W)`$. Take the shortest prefixes reaching these respective capacities. They have capacities exactly $`i,j`$, and each contains an induced three-vertex path. Any edge $`ab`$ between them would have $`c(C_a)\le i-1`$ and $`c(D_b)\le j-1`$, contrary to the absence of the crossing edge above. The [anticomplete ends argument](ANTICOMPLETE.md#splitting-the-target-between-the-ends) now gives $`t`$.

## Scores five through seven without enumeration

Assume now that $`G`$ is triangle-free. The bound $`k=2`$ handles scores from eight upward. The [comparability argument](COMPARABILITY.md) handles scores up to four, so take $`5\le t\le 7`$ with $`t<c(G)`$. Continue to write the path as $`L,x,W`$ with $`|L|=i`$ and $`|W|=j`$. Write $`n=i+j+1`$. Both sides are numbered from zero, starting at their outer ends.

**Short detour.** Suppose an edge joins rank $`a`$ on the left to rank $`b`$ on the right and $`a+b\le t-4`$. Take the path $`P`$ from $`p`$ to $`q`$ via that edge as above. It leaves end segments of sizes $`a,b`$. Removing a prefix of $`P`$ up to but excluding $`q`$ leaves at most $`a+b+2\le t`$ vertices. Stop when the remaining capacity first reaches $`t`$. If the vertices remaining apart from $`x`$ contain no induced three-vertex path, the unused suffix of $`P`$ is a clique of size at most two. Even including $`x`$, at most $`a+b+3<t`$ vertices remain, a contradiction. Thus the [degree-two argument](DEGREE-TWO.md#moving-a-degree-two-vertex-onto-a-geodesic) gives $`t`$.

**Six and seven.** Reverse the path if needed so $`i\ge t-3`$, possible since $`i+j=n-1\ge t`$. If $`j\le2`$, follow $`L`$ in reverse from $`p`$, leaving only $`W`$ and $`x`$ when finished. At the step of capacity $`t`$ the absence of an induced three-vertex path off $`x`$ would give at most two vertices in each of $`W`$ and the unused path suffix. This leaves at most five vertices including $`x`$, which again suffices for a contradiction.

Now take the first $`m=t-3`$ vertices of $`L`$ and the first three of $`W`$ in the two outer orders. Let $`H`$ be their union. Each segment is bipartite by position parity, since it has at most four vertices and a chord spanning two steps would give a triangle. Unless a short detour applies, the edges between the segments have rank sums at least $`m`$ and at most $`m+1`$. Sum $`m+1`$ occurs only at $`(m-1,2)`$. Either edge of sum $`m`$ would form a triangle with that edge and one path step. Consequently all edges between the segments have the same rank sum. Interchanging the colours on one side if necessary makes $`H`$ bipartite.

This suffices more generally whenever two disjoint end segments of size at least three each have bipartite union $`H`$ of size $`t`$. Orient the intervening path as a geodesic, direct boundary edges into $`H`$, and orient $`H`$ transitively using its bipartition. This gives score at least $`t`$. If $`t`$ were missing, force the Hamilton order on $`H`$ by the [missing-score argument](BRIDGE.md#using-a-missing-score). A maximum set would have at least $`t-1`$ vertices of $`H`$, since at most two lie on the intervening path. But each of the first and last triples of the Hamilton order requires an omission. Selecting all three vertices of either triple would force a directed two-edge path with no shortcut.

**Five.** For $`c(G)=6`$ use the [score below the maximum](BRIDGE.md#one-below-the-maximum) since $`p,x,q`$ form an induced path. If $`c(G)\ge7`$ and $`n\le7`$, the entire graph is a comparability graph. We can therefore assume $`n\ge8`$ and reverse if needed to have $`i\ge4`$. Write the path as $`v_0,\ldots,v_{n-1}`$. If $`v_0v_4`$ is absent then the first five vertices are bipartite by rank parity, so apply the [comparability suffix theorem](COMPARABILITY.md) to the reversed path. Hence assume that edge exists. This gives $`i\ge5`$ since $`i=4`$ would make $`v_0`$ a third neighbour of $`x`$.

If $`v_{n-1}`$ misses $`v_0,v_1,v_2`$, let $`H`$ consist of those four vertices. It induces a three-vertex path and an isolated vertex. Orient the intervening path as a geodesic and the boundary into $`H`$. If $`v_1`$ has a neighbour $`z`$ on the intervening path, make $`v_1`$ a sink within $`H`$. Otherwise take any such path vertex $`z`$ and make $`v_1`$ a source within $`H`$. In both cases $`H\cup\{z\}`$ is in general position. In the first case a path from $`z`$ through another selected vertex to $`v_1`$ has a direct shortcut. In the second case $`v_1`$ is unreachable from $`z`$. If five were missing, forcing Hamilton order on $`H`$ would require all four vertices to be selected, impossible for the first triple.

An edge from $`v_{n-1}`$ to $`v_0`$ or $`v_1`$ gives a short detour. The remaining possibility is an edge to $`v_2`$. Replace the first four vertices by $`v_3,v_2,v_1,v_0`$, using the edge $`v_0v_4`$ to continue. Since $`i\ge5`$, this preserves $`p,x,q`$. Now $`v_2`$ has rank one and gives a short detour as well.

## Lean verification

Clear1nsight used OpenAI Codex for the proofs and formalization. [GPDegreePath.lean](GPDegreePath.lean) combines the [rotation](GPDegreeRotation.lean), [detour](GPDegreeDetour.lean) and [split](GPDegreeSplit.lean). The [Lean replay](INTERVAL.md#lean-verification) checks `traceable_degree_two_band` and `triangle_degree_two_band`.

For the triangle-free corollary, [GPEndParity.lean](GPEndParity.lean) aligns the two colourings and [GPEndLoss.lean](GPEndLoss.lean) forces the two omissions. [GPFirstFive.lean](GPFirstFive.lean) gives the edges forced by a missing five, and [GPDegreeFive.lean](GPDegreeFive.lean) uses them to attain that score. [GPTriangleDegree.lean](GPTriangleDegree.lean) handles six and seven and combines the ranges in `traceable_triangle_degree_two_spectrum` and `traceable_triangle_degree_two_interval`. The entire interval has a Lean proof independent of the [finite small-score test](TRIANGLE-FREE.md#reproduction).
