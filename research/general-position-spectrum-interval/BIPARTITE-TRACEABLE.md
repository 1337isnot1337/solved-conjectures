# Full spectra for traceable bipartite graphs

**Theorem.** Every finite simple bipartite graph with a Hamilton path and order $`n\ge 2`$ has general position spectrum $`[2,n]`$ over its orientations. This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878) and [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/html/2604.15909v1#S4).

The score of an orientation is the largest size of a set in general position, meaning that each directed shortest path contains at most two of its vertices. Any two vertices are in general position. Orient the Hamilton path forward and every chord backward. No arc advances more than one position, so the whole path is a geodesic and the score is two, as in Lemma 4.9 of the paper.

The paper’s [Theorem 4.22](https://arxiv.org/html/2604.15909v1#S4) constructs a graph with a full spectrum for each feasible order and size. Here the input can be any prescribed traceable bipartite graph. It need not be complete bipartite. See also the [earlier bipartite work](BIPARTITE.md) and [the multipartite theorem](INTERVAL.md).

## A path and a sink move

Take any vertex set $`H`$ such that the remaining vertices $`A`$ admit a spanning path or are empty. Orient that path as a geodesic by the rule above, direct all edges across the cut from $`A`$ into $`H`$, and allow any orientation within $`H`$. The initial path stays geodesic, since a directed path cannot leave it and return. A general position set therefore meets $`A`$ in at most two vertices. Its intersection with $`H`$ is in general position within $`H`$, since directed paths from $`H`$ cannot leave it. Conversely any set in general position in $`H`$ stays so in the full orientation.

We use the [selected-vertex observation](README.md#remaining-obstacle). If $`v`$ is in a maximum general position set $`S`$, make $`v`$ a sink by orienting all its incident edges into it. The score decreases by at most one. Indeed, no shortest path between other vertices of $`S`$ could have used $`v`$. Their old shortest paths persist, and any new path between them avoids $`v`$ and already existed. Thus $`S\setminus\{v\}`$ stays in general position.

Suppose a target score $`t`$ is missing. Whenever a current orientation has score at least $`t+1`$, the same is true after making a selected vertex a sink. At each step choose a fresh maximum set. If the moved vertex is in $`H`$, the initial path and the cut are unaffected. When $`|H|=t`$, every such maximum set contains at least $`t-1`$ vertices of $`H`$.

## Scores at least six

Here is a sufficient condition valid for arbitrary graphs. Suppose $`H`$ as above has $`t`$ vertices, admits a transitive orientation and contains two vertex-disjoint induced three-vertex paths. Start with a transitive orientation of $`H`$, so all of $`H`$ is in general position. Reverse this orientation if necessary so the middle vertex of the first triple receives both path edges. Such a choice is possible since the two endpoints are nonadjacent.

If $`t`$ were missing, at least one endpoint of that triple would be selected. Make it a sink. The triple now forms a directed two-edge path with nonadjacent endpoints and hence requires an omission. Every maximum set therefore contains the entire second triple. Make its middle vertex a sink and then make one endpoint a sink, taking a fresh maximum set in between. These changes leave the first triple unchanged. Both triples now require omissions, contradicting the bound of one omitted vertex in $`H`$.

In a traceable bipartite graph use the final $`t`$ Hamilton vertices for $`H`$. An orientation from one bipartition class to the other is transitive. For $`6\le t\le n`$, the first six vertices of $`H`$ give the required two disjoint triples.

## Score five

Assume $`n\ge5`$, take the last five vertices for $`H`$ and label them $`1,2,3,4,5`$ in path order. The only possible additional edges of $`H`$ are $`14`$ and $`25`$. Suppose five is missing. In each case we start by directing all edges of $`H`$ from one bipartition class to the other, so at least four vertices of $`H`$ are selected at every step. The following calculations use only the arcs in $`H`$. They are valid with arbitrary edges from the initial path into $`H`$.

**No additional edge.** Start with $`2,4`$ as sources within $`H`$. Make a selected one of these a sink, say $`2`$ by symmetry. The path $`4\to3\to2`$ forces an omission, so $`1`$ is selected. Make $`1`$ a sink. Now $`4\to3\to2\to1`$ is a geodesic, requiring two omissions.

**One additional edge.** Reverse the labels if necessary so this edge is $`14`$. Start with $`1,3,5`$ as sources within $`H`$. At least one of $`1,3`$ is selected. They are interchangeable within $`H`$, so call it $`1`$ and make it a sink. The path $`5\to4\to1`$ forces an omission, so $`2`$ is selected. Make it a sink. The path $`5\to4\to1\to2`$ is a geodesic, since $`5`$ has only neighbour $`4`$ in $`H`$ and $`4`$ is not adjacent to $`2`$. It requires two omissions.

**Both additional edges.** Then $`H`$ is complete bipartite with sides of sizes three and two. Start with the three-vertex side as sources within $`H`$. Make a selected vertex $`x`$ on this side a sink and denote the others by $`z,w`$. Each of $`z,w`$ has a two-edge geodesic to $`x`$ via either vertex of the opposite side. Thus a set of four in general position must omit $`x`$. Make one of the two selected opposite vertices $`y`$ a sink and denote the other by $`y'`$. Now $`y'\to x\to y`$ forces an omission, so $`z,w`$ are selected. Make $`z`$ a sink. The three geodesics

```math
y'\to x\to y,\qquad x\to y\to z,\qquad w\to y'\to z
```

have no common vertex. A single omission cannot meet them all.

## Scores three and four

For three, if either Hamilton endpoint $`x`$ has at least two neighbours, orient the remaining path as a geodesic and make $`x`$ a sink. Two of its neighbours together with $`x`$ are in general position, and the path gives the matching upper bound. If both endpoints are leaves, let $`p`$ be the sole neighbour of $`x`$ and $`q`$ the other endpoint. Orient the remaining path as a geodesic from $`p`$ to $`q`$, again making $`x`$ a sink. Both $`x`$ and $`q`$ are sinks, so $`p,q,x`$ are in general position. This works for every traceable graph of order at least three.

For four, assume $`n\ge4`$. The terminal three vertices $`x,y,z`$ induce a path. Use these as $`H`$. If $`y`$ has a neighbour $`a`$ in $`A`$, direct $`x\to y`$ and $`z\to y`$. Then $`a,x,y,z`$ are in general position, since the only possible destination of a path through another selected vertex is $`y`$ and $`a`$ has an arc directly to $`y`$. If $`y`$ has no neighbour in $`A`$, take any $`a`$ in $`A`$ and direct $`y\to x`$ and $`y\to z`$. Now $`y`$ is unreachable from $`A`$, so the same four vertices are in general position.

The score is at most five. If four were missing, all three vertices of $`H`$ would be selected in every maximum set throughout the sink moves. Make $`y`$ a sink and then $`x`$ a sink. The directed path $`z\to y\to x`$ prevents selecting the whole triple. This proves the theorem.

## Lean proof

[GPBipartite.lean](GPBipartite.lean) proves `Bip.traceable_bipartite_spectrum` for a symmetric adjacency relation with a two-colouring and a spanning path on at least two vertices. The [replay](INTERVAL.md#lean-verification) checks this statement, the interval including trivial orders and the score-three theorem for arbitrary traceable graphs.

At six or more, the formal proof first makes a selected middle vertex a sink. One of the two middle vertices is selected since there is room for only one omission. At five, if either chord is present, assume $`14`$ is present. Start with $`1,3,5`$ as sources. Make a selected $`x`$ among $`1,3`$ a sink, and let $`z`$ be the other. The geodesic $`5\to4\to x`$ forces $`2`$ to be selected. Make $`2`$ a sink. Then $`4\to x\to2`$ forces $`z`$ to be selected. Make $`z`$ a sink. Now $`4\to x\to2`$, $`x\to2\to z`$ and $`5\to4\to z`$ have no common vertex. This works with or without $`25`$.

## Finite checks

Run [the construction checker](check_traceable_bipartite.py) with Python 3.10 or later.

```sh
python3 -I -B research/general-position-spectrum-interval/check_traceable_bipartite.py
```

The checker fixes a Hamilton order and independently includes or excludes each optional edge between odd and even positions. This gives 4,696 ordered graphs of orders two through nine. For each target it constructs the orientations above and uses breadth-first distances and vertex subsets to choose maximum sets. It attained all 36,841 targets, checking 6,723 sink moves. A separate check enumerates the 18 five-vertex move sequences, testing all possible general position selections of size at least four along the way. These finite checks are supplementary to the proof.
