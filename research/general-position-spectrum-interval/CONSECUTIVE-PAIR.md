# Consecutive separating vertices on a Hamilton path

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton path. If deleting two consecutive vertices of that path disconnects $`G`$, the general position spectrum over orientations is the integer interval $`[2,c(G)]`$. Here $`c(W)`$ is the largest order of an induced subgraph of $`G[W]`$ admitting a transitive orientation, and $`c(G)=c(V(G))`$.

This partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878) removes the triangle-free hypothesis from the [earlier consecutive-pair result](ANTICOMPLETE.md#a-consecutive-separating-pair). We use [Chandran et al., Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4) for the endpoints. A set is in general position if every directed geodesic meets it in at most two vertices. The **score** of an orientation is the maximum size of such a set.

Write the path as $`L,p,q,W`$, deleting $`p,q`$. The two remaining segments are nonempty and anticomplete, since any edge between them would reconnect the graph. The [anticomplete ends argument](ANTICOMPLETE.md#splitting-the-target-between-the-ends) supplies high scores once both ends contain induced three-vertex paths. Long cliques at the ends can leave a gap below that range. We fill it by fixing an orientation on $`W`$ and varying the length of an initial segment of $`L`$.

## Two ordering arguments

On the vertices of a path, direct the path forward and all its chords backward. The path is geodesic in this induced orientation because no arc advances more than one position. A general position set induces a transitive orientation, since a directed two-edge path lacking a forward shortcut is geodesic. Conversely, a set inducing a transitive orientation with its boundary directed outward is in general position. Thus the maximum score is $`c(G)`$. The function $`c`$ adds over anticomplete sets and increases by at most one when a vertex is added.

We use the [missing-score argument](BRIDGE.md#using-a-missing-score) with an arbitrary fixed orientation outside a set $`R`$ and all boundary edges directed into $`R`$. Suppose a score $`t`$ is missing but some orientation of this form scores at least $`t`$. For any prescribed order of $`R`$, we can obtain a score above $`t`$ with all edges between selected vertices in $`R`$ pointing forward in a maximum set.

Indeed, among orientations with this fixed exterior and score above $`t`$, maximize the weight of forward arcs inside $`R`$, giving each edge of earlier rank $`i`$ weight $`(|R|+1)^{|R|-i}`$. Making a [selected vertex](README.md#remaining-obstacle) of $`R`$ a sink preserves the cut and drops the score by at most one. No old shortest path between other selected vertices used it, and every path between them after the move already existed. The score therefore stays above $`t`$. If this vertex sent an arc to an earlier neighbour, the weight gain would outweigh all losses to later neighbours. This proves the assertion.

The [ordinary ordering lemma](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) gives an order of any graph $`B`$ containing an induced three-vertex path in which every forward transitive subset has size at most $`c(B)-1`$. Here a subset is forward transitive if directing its edges forward in the order gives a transitive orientation. We need a version with a specified vertex first.

## An ordering lemma with a prescribed first vertex

Write $`d(R,q)`$ for the largest size of a subset of $`R`$ admitting a transitive orientation with $`q`$ a sink if present. Reversing the arcs gives the same maximum with $`q`$ a source. For $`q\in R`$ and $`B=R\setminus\{q\}`$ we have

```math
c(B)\le d(R,q)\le c(B)+1.
```

Like $`c`$, this parameter increases by zero or one upon adding a vertex.

**Lemma.** If $`B`$ is connected and $`R`$ contains an induced three-vertex path, there is an order of $`R`$ beginning with $`q`$ in which every forward transitive subset has size at most $`d(R,q)-1`$.

Put $`X=N(q)\cap B`$ and $`Y=B\setminus X`$. We show that each forward transitive subset can be enlarged by one vertex, allowing reorientation and keeping $`q`$ a source or a sink if present.

**An induced three-vertex path in $`X`$, or $`X`$ empty.** In the first case choose an induced three-vertex path in $`X`$. In the second, $`q`$ is isolated in $`R`$, so choose such a path in $`B`$. Put $`q`$ first and use the ordinary ordering lemma on $`B`$ with this path. Its proof enlarges any forward transitive subset of $`B`$ by one vertex, with every new or reversed arc pointing into the chosen path. Indeed it adds a missing vertex of the path as a sink, possibly first making an endpoint a sink in its selected component.

Apply this to the selected vertices other than $`q`$. If $`q`$ was selected, no selected arc went from $`X`$ to $`Y`$ by transitivity. The enlargement creates no such arc, so reinstating $`q`$ as a source preserves transitivity.

**The remaining case.** The components of $`X`$ are cliques. Also $`X\ne B`$, since otherwise connectedness would make $`B`$ and then $`R`$ complete. Take $`w\in Y`$ with a neighbour in $`X`$. Order $`q`$ first, then $`X`$, then $`Y`$. Within $`X`$ put neighbours of $`w`$ last. Order vertices of $`Y`$ by their first neighbour in the chosen order of $`X`$. Those without such a neighbour come last, with neighbours of $`w`$ last among them.

If a forward transitive set omits $`q`$, add it as a sink. No arc goes from $`Y`$ to $`X`$. Otherwise $`q`$ is a source and the selected parts of $`X,Y`$ are anticomplete, since a selected edge between them would give a two-edge path from $`q`$ without a shortcut.

If $`a`$ is the first omitted vertex of $`X`$, every selected vertex of $`Y`$ misses all earlier vertices of $`X`$. Thus the selected neighbours of $`a`$ in $`Y`$ precede its selected non-neighbours there. In $`X`$ the neighbours of $`a`$ lie in its own clique. We can therefore add $`a`$ as a sink while keeping $`q`$ a source. Indeed no selected arc runs from a non-neighbour of $`a`$ to a neighbour of $`a`$.

If all of $`X`$ is selected, then $`w`$ is absent and every selected vertex of $`Y`$ misses all of $`X`$. In both selected parts the neighbours of $`w`$ come last. Thus we may add $`w`$ as a source, preserving the source $`q`$ since $`qw`$ is absent. This proves the lemma.

## A transfer from one side

For this step the vertices are partitioned into $`L,\{p\},\{q\},W`$. Assume $`L,p`$ is a path, $`L,W`$ are anticomplete and $`q`$ has a neighbour somewhere on $`L,p`$. That neighbour can be $`p`$. Allowing a neighbour in $`L`$ instead will also give the [endpoint case](ENDPOINT-CUT.md).

Fix an orientation $`F`$ of $`W`$ of score $`s`$. For a general position set in $`F`$, consider two extensions **separately**. In one we adjoin $`p`$ as a source and include it in the set. In the other we adjoin $`q`$ as a sink and include it in the set. An extension succeeds if the enlarged set is in general position in the corresponding enlarged orientation. Let $`e=1`$ if some maximum set in $`F`$ extends by $`q`$, and $`e=0`$ otherwise.

Call a vertex of $`W`$ reachable if the adjoined source $`p`$ can reach it. Suppose every general position set $`T`$ in $`F`$ avoiding all reachable vertices satisfies

```math
|T|+2\le s+e.
```

In case of equality require that **some** general position set of size $`s+e-1`$ in $`F`$ extends separately by $`p`$ and by $`q`$. The replacement set need not contain $`T`$.

**Transfer lemma.** Under these assumptions every score from $`s+2`$ through $`s+c(L)`$ occurs.

We will use two special cases.

* If every such $`T`$ has size at most $`s-3`$, the inequality is strict.
* If $`W`$ is a clique meeting $`N(p)`$, order it transitively with the neighbours of $`q`$ first. Only neighbours of $`q`$ can reach the adjoined sink, all by direct arcs. Thus $`s=|W|`$ and $`e=1`$. At least one vertex is reachable from $`p`$. Equality requires $`s-1`$ unreachable vertices, so $`p`$ reaches just one vertex, directly. Then $`W`$ itself extends separately by $`p`$ and by $`q`$.

### Choosing the cut

For a target $`s+2\le t\le s+c(L)`$ put $`\ell=t-s`$. Take a prefix $`B`$ of $`L`$ and write $`R=B\cup\{q\}`$. Choose the prefix so that

```math
c(B)=\ell\quad\text{if }e=0,\qquad
d(R,q)=\ell\quad\text{if }e=1.
```

These quantities start at zero and one respectively and end at least $`c(L)`$. Their unit increments give the desired prefix, which is nonempty because $`\ell\ge2`$.

Let $`A`$ be the rest of $`L`$ followed by $`p`$, possibly just $`p`$. Orient $`A`$ forward and its chords backward, direct all edges from $`p`$ to $`W`$ outward, and direct the boundary of $`R`$ into $`R`$. Keep $`F`$ on $`W`$.

We first attain at least $`t`$. For $`e=0`$ take a transitive set $`M`$ of size $`\ell`$ in $`B`$. For $`e=1`$ take a set $`M`$ attaining $`d(R,q)`$ with $`q`$ a sink if present. Orient $`M`$ transitively as prescribed. Within $`R`$ direct edges from $`B\setminus M`$ into $`M`$ and finish with $`q`$ a sink. No path leaves $`M`$ and returns. Select $`M`$ and a maximum set in $`F`$, chosen to extend by $`q`$ if $`q\in M`$. There is no directed path between $`B`$ and $`W`$ in this orientation. The extension handles all geodesics from $`W`$ to a selected $`q`$, so the union is in general position.

### Counting selected vertices

For **any** orientation inside $`R`$, take a general position set and let $`a`$ and $`w`$ count its vertices in $`A`$ and $`W`$ respectively. The following bounds and extension properties hold.

* The path on $`A`$ is geodesic, so $`a\le2`$. Paths between vertices of $`W`$ stay in $`W`$, so $`w\le s`$.
* If $`q`$ is selected, the selection in $`W`$ extends by $`q`$, hence $`w+1\le s+e`$. Every path from $`W`$ to $`q`$ stays in $`W`$ until its last step.
* If $`a\ge1`$, the selection in $`W`$ extends by $`p`$. Any path from $`A`$ into $`W`$ must pass through $`p`$. Prefixing a shortest route from $`p`$ into $`W`$ by the forward path from a selected vertex of $`A`$ to $`p`$ gives a geodesic.
* If $`a=2`$, the selection in $`W`$ avoids all reachable vertices. Otherwise the same geodesic from the earlier selected vertex contains both selected vertices of $`A`$ and a third in $`W`$. Thus $`w+2\le s+e`$.

It follows that $`a+w\le s+1`$ and that at most $`s+e+1`$ vertices are selected outside $`B`$, including $`q`$ if selected. In particular at most $`s+1`$ are selected outside $`B`$ when $`e=0`$, or outside $`R`$ when $`e=1`$.

Suppose $`t`$ were missing. If $`e=0`$ and $`B`$ contains an induced three-vertex path, force the ordinary order on $`B`$, extending it to $`R`$. If $`e=1`$ and $`R`$ contains such a path, force the prescribed-first order on $`R`$. Either gives a maximum set of size above $`t`$ but at most $`(s+1)+(\ell-1)=t`$.

Consequently $`B`$ is a clique, as it is connected. When $`e=1`$, the vertex $`q`$ sees all or none of $`B`$, since mixed adjacency gives an induced three-vertex path. In particular $`|B|=\ell-e`$ in both cases.

### Moving the cut by one vertex

Move the last vertex $`y`$ of $`B`$ to the front of $`A`$. Repeat the construction with $`A'=y,A`$ and $`B'=B\setminus\{y\}`$, ordering $`B'`$ transitively and keeping $`q`$ a sink. The count outside $`B'`$ gives the upper bound

```math
|B'|+s+e+1=|B|+s+e=t.
```

We prove equality in this new orientation.

**A maximum set extends by $`p`$ and $`e=0`$.** Select that set, $`y`$ and all of $`B'`$. The vertex $`y`$ reaches $`B'`$ directly. Every path from $`y`$ into $`W`$ goes through $`p`$, so the extension by $`p`$ ensures that no geodesic from $`y`$ to a selected vertex of $`W`$ uses another such vertex. Since $`B'`$ and $`W`$ cannot reach one another, the selection gives $`t`$.

**All other cases.** We first return to the old cut. For every orientation inside $`R`$ we now have $`a+w\le s+e`$. The only possible violation would have $`e=0`$, $`a=1`$ and $`w=s`$, giving precisely the extension just treated. If $`q`$ has mixed adjacency to $`B`$, we must have $`e=0`$. The prescribed-first order on $`R`$ would then give at most $`d(R,q)-1\le |B|`$ selected there, contradicting a score above $`t`$. Hence $`q`$ sees all or none of $`B`$.

Take a maximum set in the original orientation with $`q`$ a sink and score above $`t`$. More than $`s+e`$ selected vertices lie outside $`B`$, so $`q`$ is selected and $`a+w=s+e`$. Since $`w+1\le s+e`$, at least one vertex of $`A`$ is selected. If $`a=1`$, the $`s+e-1`$ selected vertices of $`W`$ extend separately by $`p`$ and by $`q`$. If $`a=2`$, equality holds in the transfer hypothesis for the $`w`$ selected vertices of $`W`$. The replacement set in that hypothesis gives the same conclusion. Denote the resulting set of size $`s+e-1`$ by $`S`$.

In the new orientation select $`S`$, $`q`$, $`y`$ and all of $`B'`$. As before, the extension by $`p`$ handles geodesics from $`y`$ into $`W`$. The extension by $`q`$ handles those from $`W`$ to $`q`$. If $`q`$ sees $`B`$, then $`y`$ and all of $`B'`$ point directly to $`q`$. Otherwise no vertex of $`B'`$ can reach $`q`$, and $`q`$ has a neighbour in $`A`$, possibly $`p`$. The forward route from $`y`$ to this neighbour followed by the arc to $`q`$ is shorter than any route entering $`W`$ through $`p`$. Thus no geodesic from $`y`$ to $`q`$ passes through another selected vertex.

This proves general position, including when $`B'`$ is empty. The size is $`(s+e-1)+2+|B'|=t`$, proving the transfer lemma.

## The low scores

A clique $`K`$ plus two arbitrary further vertices $`y,z`$ admits a transitive orientation. Partition $`K`$ into $`D,C,A,B`$, according as the neighbours among $`y,z`$ are both, just $`z`$, neither, or just $`y`$. Direct every edge forward in the order

```math
D,\ y,\ C,\ z,\ A,\ B.
```

The clique has a transitive order. Arcs into $`y`$ come from $`D`$, and arcs out of $`y`$ go to $`B`$ or to $`z`$. The vertex $`z`$ is a sink with clique neighbours $`D,C`$. These facts give the forward shortcut for each two-edge path involving $`y`$ or $`z`$, whether or not $`yz`$ is an edge. By the [comparability suffix theorem](COMPARABILITY.md), a terminal clique of order $`k`$ supplies all scores through $`k+2`$ when the path has at least $`k+2`$ vertices.

## Orienting one side

Suppose the path on $`W`$ ends in a clique $`K`$ of order $`k`$ with $`3\le k<|W|`$, and $`p`$ has a neighbour in $`W`$. We construct an orientation of $`W`$ with score $`s\in\{k,k+1\}`$ in which every general position set avoiding the vertices reachable from $`p`$ has size at most $`s-3`$.

Write $`W=M,K`$ in path order, with $`z`$ first in $`K`$. We can permute the rest of $`K`$ freely. Call the second vertex $`v`$, put $`P=M,z,v`$ and let $`C=K\setminus\{z,v\}`$. Orient $`P`$ as a geodesic in either direction, all edges between the parts from $`P`$ to $`C`$, and $`C`$ transitively in path order. This has score $`k`$. At most two vertices of $`P`$ may be selected, and all of $`K`$ are in general position. Indeed the edges of $`K`$ have a transitive order. A path running against that order between two clique vertices is possible only between $`z`$ and $`v`$ and cannot use $`C`$.

If $`p`$ meets $`K\setminus\{z\}`$, put one such neighbour last. Start with the forward construction and reverse every arc of $`W`$. This preserves the score and lets $`p`$ reach all of $`W`$ along the reversed path.

Henceforth all neighbours of $`p`$ in $`W`$ belong to $`M\cup\{z\}`$. Choose $`v`$ with the earliest neighbour in $`M`$ among all vertices of $`K\setminus\{z\}`$, choosing arbitrarily if there is no such edge. In the forward construction the reachable vertices of $`P`$ form a final segment containing $`z,v`$, so every vertex of $`C`$ is reachable too. If the missed prefix has length $`a`$, a general position set avoiding all reachable vertices has size at most $`\min(a,2)`$. This suffices if $`k\ge5`$ or $`a+3\le k`$.

Otherwise $`k=3`$ or $`k=4`$, and $`a\ge1`$ with $`a\ge2`$ for $`k=4`$. Reverse the geodesic on $`P`$. The reachable part of $`P`$ is now an initial segment. If it contains $`z`$, retain the reverse geodesic on just that reachable segment and direct all boundary edges toward the remaining clique, ordered transitively. Paths witnessing reachability inside the segment stay there. The segment ends at $`z`$ or $`v`$, so the rest is now reachable as well. The score lies between $`k`$ and $`k+1`$ by the same clique lower bound and the geodesic upper bound.

**Two bridges.** It remains to treat a reverse reachable segment ending before $`z`$. The forward and reverse reachable segments of $`P`$ overlap, since both contain all neighbours of $`p`$ in $`W`$. Write $`P=X,Z,Y`$, with $`X`$ the prefix missed going forward, $`Y`$ the suffix missed going backward and $`Z`$ the nonempty overlap. Thus $`|X|=a`$ and $`z,v\in Y`$.

Each of the two cuts between consecutive parts of $`P`$ is crossed only by its path edge. Any chord across the first cut would reach $`X`$ in the forward construction, and one across the second would reach $`Y`$ in the reverse construction. Neither cut gains a crossing edge on appending $`C`$. Indeed an edge from $`X\cup Z`$ to $`C`$ would give $`v`$ a neighbour at least as early in $`M`$ by its choice, a chord across the second cut.

Orient $`X`$ as a reverse geodesic and $`Z,Y,C`$ as a single forward geodesic, directing the first bridge from $`Z`$ to $`X`$. The forward routes witnessing reachability of $`Z`$ from $`p`$ stay in $`Z`$ after leaving $`p`$, since they cannot come back across the second bridge. Thus $`p`$ reaches both geodesics in full. No directed path goes between $`X`$ and $`Y\cup C`$ in either direction, because both bridges point away from $`Z`$. We can select two vertices of $`Y\cup C`$ and up to two of $`X`$. The geodesics give the matching upper bound, so the score is $`2+\min(a,2)`$. This is four when $`k=4`$ and either three or four when $`k=3`$, as required.

## Completing the interval

Return to the Hamilton path $`L,p,q,W`$. We have $`c(G)\le c(L)+c(W)+2`$. Since the graph is connected and noncomplete, the [two highest scores](BRIDGE.md#one-below-the-maximum) occur. It suffices to attain scores through $`c(L)+c(W)`$.

If either side is a clique, reverse the path if necessary so $`W`$ is that clique, of order $`k`$. If $`p`$ has no neighbour in $`W`$, apply the [cut-vertex theorem](CUT-VERTEX.md) at $`q`$. Otherwise the low scores and the transfer with $`s=k`$ cover the desired range.

Suppose neither side is complete. Reverse the path if necessary so that the longest terminal clique of $`W`$ has order $`k`$ at least the order of the longest initial clique of $`L`$. As before we may assume $`p`$ has a neighbour in $`W`$. Write $`b`$ for the order of the shortest noncomplete initial segment of $`L`$. This segment and the shortest noncomplete terminal segment of $`W`$ are each a clique plus one vertex. They contain induced three-vertex paths and have capacities $`b`$ and $`k+1`$, respectively.

When $`k=2`$, the first and last triples are both induced three-vertex paths. The [anticomplete ends theorem](ANTICOMPLETE.md) already gives the whole interval. Otherwise the [general splitting argument](ANTICOMPLETE.md#splitting-the-target-between-the-ends) supplies all scores from $`k+1+b`$ through $`c(L)+c(W)`$. The low scores run through $`k+2`$, and the orientation just constructed supplies the transfer range from $`s+2`$ through $`s+c(L)`$. Since $`s+2\le k+3`$ and $`s+c(L)\ge k+b`$, no integer is left out.

## Lean proof

[`consecutive_pair_spectrum` and `consecutive_pair_interval`](GPConsecutivePair.lean) give the exact spectrum and the interval corollary. The [prescribed order](GPPairOrder.lean) and [order forcing](GPPairForce.lean) enter [`transfer`](GPPairTransfer.lean). The [counting lemma](GPPairCount.lean) records the two separate extensions used when moving the cut. [`side_orientation`](GPPairSide.lean) includes the [two-bridge construction](GPPairSideBridge.lean). The [replay script](verify_interval.sh) checks the formal results.
