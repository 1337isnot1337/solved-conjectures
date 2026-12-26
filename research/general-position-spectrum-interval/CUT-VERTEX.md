# Full orientation spectra of traceable graphs with a cut vertex

**Theorem.** Every finite simple graph $`G`$ with a Hamilton path and a cut vertex has general position spectrum $`[2,c(G)]`$ over its orientations. Here $`c(G)`$ is the largest order of an induced subgraph admitting a transitive orientation. Triangles are allowed.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). We use the endpoint characterizations of [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite](https://arxiv.org/html/2604.15909v1#S4) and extend the [bridge theorem](BRIDGE.md) to a cut vertex whose incident edges may all be on cycles. For a vertex set $`W`$ write $`c(W)=c(G[W])`$. A set in general position meets every directed geodesic in at most two vertices. The score of an orientation is the maximum size of such a set.

Every pair is in general position. A general position set induces a transitive orientation, since two consecutive arcs without a forward shortcut form a directed geodesic. Conversely orient a largest induced comparability subgraph transitively and direct its boundary outward. No path leaves it and returns, so its vertices are in general position. Thus the maximum score is $`c(G)`$. The parameter $`c`$ adds over components and changes by zero or one upon adding a vertex.

Let $`z`$ be a cut vertex. It is internal to the Hamilton path, since deleting an endpoint would leave a spanning path. Deleting $`z`$ leaves precisely two components $`U,V`$, the two nonempty path segments. Each is connected and any edge between them would reconnect the graph. In particular

```math
c(U)+c(V)\le c(G)\le c(U)+c(V)+1.
```

## Two tools

The [comparability suffix theorem](COMPARABILITY.md) gives all scores from two through the order of any transitively orientable terminal segment of a Hamilton path. We may reverse the path. In particular, scores two through $`\min(4,|V(G)|)`$ occur. Also, a clique together with one more vertex is a comparability graph. Make the extra vertex a source and order the clique with its non-neighbours before its neighbours.

We will use the [ordering argument for a missing score](BRIDGE.md#using-a-missing-score) in the following form. Fix the orientation outside $`B`$ and direct every edge across its boundary into $`B`$. Suppose all general position sets use at most $`q`$ vertices outside $`B`$, and $`r`$ components of $`G[B]`$ contain an induced three-vertex path. If some orientation inside $`B`$ gives a full score at least $`t`$ and $`t`$ is missing, then

```math
t+1\le q+c(B)-r.
```

Indeed the argument changes only arcs within $`B`$. For each of the $`r`$ components choose an order excluding every maximum transitive set by the [ordering lemma](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets). Concatenate the component orders. Among orientations scoring above $`t`$, maximize the total weight of forward edges in $`B`$, giving an edge of earlier rank $`i`$ weight $`(|B|+1)^{|B|-i}`$. Take a maximum set in the full graph. Making one of its vertices in $`B`$ a sink drops the score by at most one and preserves the cut. No shortest path between other selected vertices used it, and every path between them after the move already existed. This move keeps the score above $`t`$ since $`t`$ is missing. A selected vertex sending an arc to an earlier vertex would therefore yield a strict weight increase. All edges between selected vertices of $`B`$ point forward, costing at least one vertex in each of the $`r`$ components as claimed.

## Neither component is complete

Read each component along its path from the outer end toward $`z`$. Let $`a,b`$ be the respective orders of the shortest initial segments that are not cliques. Both are at least three. Each such segment consists of a clique and one further vertex, so it admits a transitive orientation and has capacity equal to its order. It also contains an induced three-vertex path, since it is connected and noncomplete. The comparability suffix theorem applied separately to the two components gives the scores $`2,\ldots,a`$ in $`U`$ and $`2,\ldots,b`$ in $`V`$.

**Lower scores by making the cut vertex a sink.** For any fixed orientations on $`U,V`$ with scores $`s,r`$, make $`z`$ a sink. Write $`e_U=1`$ if some maximum set in $`U`$ remains in general position with $`z`$ adjoined, and $`e_U=0`$ otherwise. Define $`e_V`$ similarly. These indicators depend only on the respective component orientations. No directed path passes between the components, and paths within either component cannot use $`z`$. Consequently the full score is exactly

```math
s+r+e_U e_V.
```

Indeed the two maximum sets alone always attain $`s+r`$. Gaining one more requires selecting $`z`$ and a maximum set on each side, which is possible exactly when both indicators are one.

For $`5\le t\le a+b-1`$, choose $`2\le s\le a-1`$ and $`3\le r\le b`$ with $`s+r=t`$. Such choices cover the whole range since sums of integer intervals form an interval. Fix orientations of scores $`s,s+1`$ on $`U`$ and $`r,r-1`$ on $`V`$. If $`t`$ is missing, the combinations $`(s,r)`$ and $`(s+1,r-1)`$ force all four indicators to be one. But now the combination $`(s,r-1)`$ gives $`t`$.

**Upper scores by splitting the target.** Let $`a+b\le t\le c(U)+c(V)`$. Write $`t=i+j`$ with $`a\le i\le c(U)`$ and $`b\le j\le c(V)`$. Starting with the two initial segments above, grow them toward $`z`$ to capacities $`i,j`$. Put their union in $`B`$. The remaining middle path is oriented forward with its chords backward, and all boundary edges point into $`B`$. This path is geodesic, since no arc advances more than one place and no path leaves it and returns. Thus $`q=2`$ suffices. We have $`c(B)=t`$ and both components contain induced three-vertex paths. Attaining $`t`$ in $`B`$ gives a full score at least $`t`$, so a missing $`t`$ would give $`t+1\le2+t-2=t`$. The maximum score covers the only possible value above this range.

## One component is a clique

Suppose $`U`$ is a clique of order $`k\ge1`$. Read the Hamilton path in the order $`V,z,U`$. Since $`U\cup\{z\}`$ is a clique with one extra vertex, scores through $`k+1`$ occur. It remains to attain

```math
k+2\le t\le k+c(V).
```

Take a prefix $`B`$ of the path in $`V`$ with $`c(B)=t-k`$, possible by unit increments. The remaining path in $`V`$ followed by $`z`$ forms a path $`A`$, possibly just $`z`$. Orient $`A`$ forward and its chords backward, and every edge between $`A`$ and $`B`$ into $`B`$.

Write $`N`$ for the nonempty set of neighbours of $`z`$ in $`U`$. Direct all edges from $`z`$ to $`N`$ and order $`U`$ transitively with $`U\setminus N`$ first. For every $`u\in N`$, the path $`A`$ followed by $`u`$ is geodesic. Indeed $`A`$ is geodesic by the same forward-path argument, and the only way to enter $`U`$ is through $`z`$, which points directly to $`u`$.

It follows that a general position set contains at most $`k+1`$ vertices of $`A\cup U`$. If it meets $`N`$, the extended geodesic allows at most one vertex in $`A`$. Otherwise it uses at most two vertices in $`A`$ and at most $`k-1`$ in $`U`$.

Attain $`c(B)`$ in $`B`$. These selected vertices together with all of $`U`$ give $`t`$ vertices in general position, since neither part can reach the other. If $`B`$ is noncomplete, it is connected and contains an induced three-vertex path. A missing $`t`$ would then give

```math
t+1\le(k+1)+(t-k)-1=t.
```

If $`B`$ is complete, move its last vertex $`p`$ to the front of $`A`$ and repeat the orientation with the smaller clique $`B'=B\setminus\{p\}`$ oriented transitively. The same bound on the enlarged path together with $`U`$ gives an upper bound of $`k+1+|B'|=t`$.

For equality select $`p`$, all of $`B'`$ and all of $`U`$. The vertex $`p`$ points directly to every vertex of $`B'`$. From $`p`$ the only reachable vertices of $`U`$ lie in $`N`$, and every geodesic to one of them enters $`U`$ directly at its destination via $`z`$. Neither $`B'`$ nor $`U`$ can leave its own part. Thus the selection is in general position. This concludes the proof, including the case of two complete components.

## Lean proof

[`cut_vertex_spectrum`](GPCutVertex.lean) proves the full assertion, including the endpoint inequalities. It uses the [induced scores](GPInducedSide.lean), [sink identity](GPSinkGlue.lean) and [anticomplete ends](ANTICOMPLETE.md) for two noncomplete components.

The [clique case](GPCliqueCut.lean) places the cut slightly differently. For noncomplete $`B`$ append the first vertex of $`U`$ to the middle geodesic. This vertex can reach selected vertices only in $`U`$ and has a direct arc to each of them. For complete $`B`$ the [first-entry ordering](GPExtraCliqueCut.lean) orders the two residual cliques by decreasing distance from $`p`$. The [replay script](verify_interval.sh) checks the exact theorem and the interval corollary.

## Finite checks

From this directory run [the checker](check_cut_vertex.py) with Python 3.10 or later.

```sh
python3 -I -B check_cut_vertex.py
```

For two noncomplete components it checks the sink identity on all 19,712 orientations with fixed Hamilton order on seven or eight vertices and the smaller side first. It varies the internal edges, their directions and the contacts to the sink. For a clique component of size one through four, the other side of size two through five and total order at most eight, it checks 13,902 graph and prefix choices. These include 5,978 transfers of a clique vertex and 5,418 sink moves. The proof does not depend on this regression.
