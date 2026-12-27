# Small scores and nearly bipartite graphs

For a finite simple graph $`G`$, let $`c(G)`$ be the largest order of a transitively orientable induced subgraph, which equals the maximum general position number over orientations. For a triangle-free graph this is the largest order of an induced bipartite subgraph. Write $`k=|V(G)|-c(G)`$, the fewest vertices whose deletion makes $`G`$ bipartite.

**Theorem.** Let $`G`$ be triangle-free with a Hamilton path and at least two vertices. Its spectrum of general position numbers over orientations contains every integer in $`[2,\min(8,c(G))]`$ and every integer in $`[2k+6,c(G)]`$. The spectrum is exactly $`[2,c(G)]`$ if **any** of the following holds.

* Deleting at most two vertices makes $`G`$ bipartite.
* $`G`$ has at most fourteen vertices.
* $`c(G)\le 10`$.

The proof here uses the finite computation in [check_triangle_free.cpp](check_triangle_free.cpp). It allows five-cycles. This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878).

If the graph has a vertex of degree two, a [shorter Lean proof](DEGREE-TWO-SHORT.md) gives the full interval without the finite computation. The [general degree-two theorem](DEGREE-TWO.md) also allows triangles.

## Reduction to the terminal vertices

We use the endpoint results of [Chandran et al., Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4), the [scores through five](FIVE-CYCLE.md) and the [missing-score argument](BRIDGE.md#using-a-missing-score). In a triangle-free graph a transitive orientation has no directed two-edge path, so every nonisolated vertex is a source or a sink. Conversely orienting all edges across a bipartition in the same direction gives a transitive orientation. A general position set must induce a transitive orientation, since every directed two-edge path without a forward shortcut is geodesic. Also every pair of vertices is in general position.

Suppose $`6\le t\le c(G)`$ is missing. Write the given Hamilton path as a preceding part $`A`$ followed by the shortest suffix inducing a graph $`H`$ with $`c(H)=t`$. Write $`h=|V(H)|`$ and let $`x`$ be its first vertex. Adding one vertex changes $`c`$ by zero or one, so the suffix exists and $`c(H-x)=t-1`$.

Orient the path on $`A`$ forward and all its chords backward. Direct all edges across the cut into $`H`$. The path on $`A`$ remains geodesic since no arc advances more than one place and no path leaves $`A`$ and returns. At most two selected vertices can therefore lie in $`A`$. An orientation of $`H`$ attaining score $`t`$ gives a score of at least $`t`$ in the full orientation, as no path starting in $`H`$ leaves it. Since $`t`$ is missing this score is at least $`t+1`$.

For **any** linear order of $`H`$, the missing-score argument gives an orientation of this cut scoring at least $`t+1`$ with a maximum set whose selected edges within $`H`$ all point forward in that order. This requires a subset of $`t-1`$ vertices admitting no directed two-edge path when all edges point forward. In Hamilton order such a subset avoids three consecutive positions. Hence

```math
t-1\le \lceil 2h/3\rceil, \qquad h\le t+k,
```

where the second bound follows by restricting a set of $`k`$ deleted vertices to $`H`$. These inequalities exclude every $`t\ge2k+6`$.

[Lean](GPTriangleBand.lean) proves the two inequalities and the upper interval in terms of the transitive capacity. Its [replay](INTERVAL.md#lean-verification) uses the missing-score argument and the path-order bound. The finite exclusions below use C++.

## A finite test using sink moves

For a fixed orientation $`D`$ of $`H`$, call it excluded if no full orientation of the above cut extending $`D`$ can score at least $`t+1`$ under the missing-score assumption. The following is a sufficient test for exclusion.

* At depth zero, exclude $`D`$ if there is no general position subset of $`H`$ of size $`t-1`$ in $`D`$.
* At positive depth, exclude $`D`$ if **for each** such subset $`S`$ there exists $`v\in S`$ whose change to a sink leads to an orientation excluded at the preceding depth.

To justify the test, a full maximum set of size at least $`t+1`$ has at least $`t-1`$ vertices in $`H`$, and these are in general position in $`D`$. Take any $`t-1`$ of them. Making a vertex among these a sink preserves the cut and decreases the score by at most one. Indeed no shortest path between other selected vertices used that vertex, and every path between them after the change already existed. Since $`t`$ is missing the score stays at least $`t+1`$. Induction on the depth proves the test.

It suffices to exclude **one** orientation of $`H`$ attaining $`t`$. For a bipartite set $`M`$ of size $`t`$, orient all its edges from one colour class to the other. Orient all edges crossing its boundary uniformly inward or uniformly outward. Then no path leaves $`M`$ and returns, so $`M`$ is in general position. The checker tries both colour directions, both boundary directions and increasing label order on the remaining vertices. A single bipartition per $`M`$ suffices for this search since success for any of the constructed orientations proves exclusion. Directed distances and the sets of internal vertices on shortest paths are computed by breadth-first search.

## Enumeration

Label the suffix vertices from the end of the Hamilton path backwards, starting at zero, and add them successively. At each step the next vertex has the immediately preceding label as a neighbour. Choose all additional neighbours so that the neighbourhood is independent. This is precisely the condition for retaining triangle-freeness. Thus every possible ordered suffix is covered.

Keep $`c`$ for the current graph. An increase occurs exactly when some subset of the old vertices of size $`c`$ induces a bipartite graph together with the new vertex. Stop a branch once $`c=9`$ or the order is eleven. For every increase to $`t\ge6`$ that still allows $`t-1\le\lceil 2h/3\rceil`$, check for a subset of size $`t-1`$ transitive in Hamilton order. Reversing this order does not affect transitivity. If such a subset exists, try the sink test at depth three. All these cases are excluded. The checker also verifies that every branch reaching order eleven has $`c\ge8`$. Earlier stops at $`c=9`$ already imply this bound for all extensions.

Consequently every missing score requires $`h\ge12`$. Indeed $`t\ge10`$ and $`h\le11`$ already contradict the Hamilton-order bound, while all smaller targets were covered. Since $`H-x`$ now contains the final eleven vertices, $`t-1=c(H-x)\ge8`$, proving the assertion through eight. When $`k\le2`$, the only remaining possibility below $`2k+6`$ is $`t=9`$, which would imply $`h\le t+k\le11`$. Thus the interval is full in this case. Also for $`c(G)\le10`$ the only possible gap above eight is the score just below the maximum. It occurs by the [one-path ordering lemma](BRIDGE.md), since every triangle-free graph with a Hamilton path on at least three vertices has an induced three-vertex path.

## The order bound

Finally, if $`A`$ has at most two vertices, then $`x`$ has no neighbour in $`A`$ except possibly the immediately preceding vertex. This follows from triangle-freeness. Extend the geodesic by $`x`$ and direct all boundary edges into $`H-x`$. Choose a maximum bipartite set $`M`$ of $`H`$. It contains $`x`$ since $`c(H-x)=t-1`$. Orient $`M`$ by its bipartition making $`x`$ a source within $`M`$, and orient all edges from $`M`$ to the remaining vertices of $`H`$ outward. These prescriptions agree with the extended cut. No path starting in $`H`$ can now enter $`A`$, so $`M`$ is still in general position.

This gives score at least $`t`$ and hence at least $`t+1`$. Applying the same missing-score argument to the extended geodesic requires $`t-1`$ transitive vertices in every order on $`H-x`$. But $`c(H-x)=t-1`$ and $`H-x`$ contains an induced three-vertex path. The [ordering lemma](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) rules this out. Therefore a missing score requires at least three vertices before the suffix of order at least twelve, proving the claim through order fourteen.

## Examples

For $`m\ge3`$ replace the vertices of a five-cycle by independent sets of sizes $`(2,m,m,m,m)`$ in cyclic order, joining consecutive sets completely. Deleting the first set makes the graph bipartite. Leaving every part nonempty retains a five-cycle. A Hamilton path visits the parts in order $`(2,3,4,5,1)`$ twice, then $`(2,3)`$ repeated $`m-2`$ times and $`(4,5)`$ repeated $`m-2`$ times. Thus the two-deletion clause allows arbitrarily large graphs containing five-cycles.

The order-fourteen clause can also apply when $`k=3`$ and $`c(G)=11`$. Take the Petersen graph with outer cycle $`0,1,2,3,4`$, inner cycle $`5,7,9,6,8`$ and spokes $`i,i+5`$. Replace edge $`01`$ by the path $`0,10,11,12,13,1`$. Continue this path by $`2,3,4,9,6,8,5,7`$ for a Hamilton path. Deleting $`0,2,6`$ leaves a six-cycle and a path on five vertices.

To see why two deletions do not suffice, consider twelve five-cycles of the original graph. Take the two displayed cycles and, for each pair of spokes, the cycle using them and the shorter connecting arcs of the two displayed cycles. Each vertex lies on six by cyclic symmetry and counting the arcs of lengths one and two. Any two vertices lie on a common one, using the displayed cycles for vertices on the same side and their spokes otherwise. Thus two vertices meet at most eleven of the twelve cycles. Subdivision adds four to the length of each affected cycle. Any deletion of a new vertex can be replaced by deleting endpoint 0 for the purpose of meeting these odd cycles.

## Reproduction

From this directory run

```sh
work=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -pedantic check_triangle_free.cpp -o "$work/check_triangle_free"
"$work/check_triangle_free"
```

The output counts ordered graphs visited after the initial singleton, cases requiring the Hamilton-order test, cases then requiring the sink test, and recursive sink-test calls.

```text
Graphs 1089928, order tests 892776, sink games 13817, game nodes 474498
```

A separate enumeration continued all branches through eleven vertices, including those above the capacity cutoff. Among 5,853,133 ordered graphs it identified the same 13,817 cases requiring sink moves. A second check using Floyd–Warshall distances verified exclusion for each of them.

This is a computer-assisted proof for the specified classes. The unrestricted spectrum conjecture remains open here.
