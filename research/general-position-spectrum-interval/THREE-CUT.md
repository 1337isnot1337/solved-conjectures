# Three separating vertices between two noncomplete ends

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton path in the order

```math
 I,\ p,\ M,\ q,\ N,\ r,\ J.
```

Suppose $`I,J`$ are noncomplete and lie in different components of $`G-S`$, where $`S=\{p,q,r\}`$. Then the scores of the orientations of $`G`$ are exactly the integers from $`2`$ through $`c(G)`$. The middle stretches may be empty. No condition is imposed on edges between the three separators.

The **score** of an orientation is the greatest size of a set in general position, meaning that it meets each shortest directed path in at most two vertices. Write $`c(H)`$ for the largest size of a transitively orientable induced subgraph of the vertex set $`H`$. A transitive orientation has a forward shortcut for every two consecutive arcs. Every set in general position induces a transitive orientation, since a directed two-edge path without a shortcut is shortest.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). Their Theorem 4.4 and Lemma 4.9 give the two endpoints. We use the [separating-pair theorem](TWO-CUT.md) and [the lower interval for anticomplete ends](LONG-ENDS.md) from [#3085](https://github.com/1337isnot1337/solved-conjectures/pull/3085). The result here leaves open the general case of three separating vertices.

Partition $`G-S`$ into anticomplete sides $`A,B`$ with $`I\subseteq A`$ and $`J\subseteq B`$. This is possible by grouping components. Each nonempty stretch lies on one side because it is connected. Call an induced three-vertex path a **triple**. Every vertex of a connected noncomplete graph lies in a triple. A nonuniversal vertex starts a shortest path to a non-neighbour, and a universal vertex is the centre of a triple.

## Two ways to force an order

Call a set $`H`$ terminal if its complement is empty or has a spanning path. An order loses two on $`H`$ if every subset of $`H`$ inducing a transitive orientation when its edges point forward in that order has size at most $`c(H)-2`$. A loss of two on a terminal set gives score $`c(H)`$ by the [terminal forcing argument](BRIDGE.md#using-a-missing-score). We will use two sufficient conditions.

* Two triples at distance at least three in $`G[H]`$ suffice, by the [separated-path theorem](SEPARATED.md).
* Two triples on opposite sides after deleting a single vertex of $`H`$ suffice, by the [two-side ordering lemma](DUAL.md).

Suppose a score $`t`$ strictly between the endpoints is missing. We will also force an order on $`H`$ while controlling selected edges in its complement $`P`$. Among all orientations of score above $`t`$, first maximize a weighted sum counting only arcs internal to $`P`$. Then maximize the [forward-edge weight](BRIDGE.md#using-a-missing-score) for a prescribed order on $`H`$. Fix a maximum general position set and call its vertices selected.

Making a selected vertex a source or a sink preserves score above $`t`$. The remaining selected vertices stay in general position, so at most one is lost, and $`t`$ is missing. Thus neither move can improve the first weight. At a vertex of $`H`$ the move leaves that weight unchanged, so the second maximization forces all edges between selected vertices of $`H`$ to point forward. In particular, if the order loses two and $`c(H)\lt t`$, then at least $`t+1-(c(H)-2)\ge4`$ vertices of $`P`$ are selected.

## Short paths between separators

All scores through $`c(I)+c(J)=c(I\cup J)`$ occur by the [lower interval](LONG-ENDS.md). Take a triple in each of $`I,J`$. A common neighbour of the triples means a vertex adjacent to at least one vertex of each triple. All such neighbours lie in $`S`$. If there is at most one, leave that vertex, or any one separator if there is none, for last. Grow $`I\cup J`$ from the two ends of the intervening path up to that last vertex. Before adding it, the triples have distance at least three within each terminal set. Its capacity occurs and grows by at most one per step. This reaches at least $`c(G)-1`$, contrary to a missing score. Thus every pair of outer triples has at least two common neighbours.

Put $`F=I\cup J\cup M`$. We may reverse the Hamilton path to exchange the roles of the two middle stretches.

**Connector lemma.** Let $`P`$ be a simple path between two distinct separators, with internal vertex set $`Z`$ disjoint from $`S`$. Assume $`F-Z`$ contains a triple on each side and the vertices of $`N-Z`$ can be appended to one end of $`P`$ to form a path. This last condition is automatic when $`Z\subseteq F`$, since one end of $`P`$ is $`q`$ or $`r`$. Then all scores through $`h=c(G-V(P))`$ occur and there is an order losing two on $`G-V(P)`$.

Indeed, starting at $`I\cup J`$ add $`p`$ and then $`M`$ in path order. These terminal sets have loss two by deleting $`p`$, so the attainable interval reaches $`c(F+p)`$. Let $`w`$ be the unused separator. Start anew at $`(F-Z)+w`$, of capacity at most $`c(F)+1\le c(F+p)+1`$. The extended path spans the complement. Add $`N-Z`$ starting at the far end of the extension. The complement retains a spanning path, and the two retained triples remain on opposite sides after deleting $`w`$. Hence every new capacity occurs through $`h`$, with loss two at the final step.

A connector satisfying the lemma cannot have at most three edges. Otherwise $`t>h`$ forces at least four selected vertices on $`P`$. If $`P`$ has four vertices and induces a noncomplete graph, take the first weight to count the two forward arcs of a triple on $`P`$. If all four vertices were selected, making the first vertex of the triple a source and, separately, its last vertex a sink shows both arcs must point forward. This contradicts general position. If the four vertices induce a clique, shorten the connector to the edge between the separators. This resets $`Z`$ to the empty set, so the extension condition holds automatically.

Consequently $`S`$ is independent and both middle stretches are noncomplete. An empty middle stretch would give an edge between separators. A nonempty clique stretch gives a connector via its first and last vertices, using just one vertex for a singleton and retaining both outer triples.

## Two forced shortcuts

Suppose $`P=x,a,b,c,y`$ is an induced connector satisfying the lemma. Give the four forward arcs weights $`1,2,2,1`$ in that order and all other arcs weight zero. Use this as the first maximization, then force a losing order on the complement. Selection of $`x,a,c,y`$ individually forces, respectively,

```math
 x\to a,\quad a\to b,\quad b\to c,\quad c\to y.
```

For the first two vertices use the source move and for the last two use the sink move. At $`a`$ or $`c`$ a gain of two outweighs a possible loss of one. Since at least four vertices are selected, selection of $`b`$ would make one of $`x,a,b`$ and $`b,c,y`$ wholly selected and directed, which is impossible. Thus precisely $`x,a,c,y`$ are selected on the path and it points forward.

Both length-three subpaths have three selected vertices. Each must admit a shorter directed route between its endpoints. By inducedness these give two shortcuts

```math
 x\to u\to c,\qquad a\to v\to y
```

with intermediate vertices outside $`P`$.

## Contacts of the first stretch

Reverse the Hamilton path and exchange $`A,B`$ if necessary so $`A`$ contains $`I`$ and at least one middle stretch $`K`$. For the connector lemma take $`F=I\cup J\cup K`$, reversing just for that lemma when $`K=N`$. No vertex of $`I`$ sees two separators and no two adjacent vertices of $`I`$ see different separators. Either situation gives a short connector retaining triples in $`K`$ and $`J`$.

By the common-neighbour argument each triple $`a,b,c`$ of $`I`$ meets the neighbourhoods of at least two separators. The preceding restrictions force exactly two contacts, one at $`a`$ with $`x`$, one at $`c`$ with $`y`$, where $`x\ne y`$. These names do not specify an order among the separators. The path $`x,a,b,c,y`$ is an induced connector, again retaining $`K`$ and $`J`$. Its two forced shortcuts have intermediate vertices $`u,v`$ in $`A`$, since $`S`$ is independent and these vertices see $`c,a`$ respectively. Neither belongs to $`I`$, since that would give adjacent vertices with different contacts there.

### One middle stretch on each side

Suppose $`A=I\cup K`$. Then $`u,v`$ lie in $`K`$. No vertex of $`K`$ sees two separators and no adjacent vertices of $`K`$ see different separators, by retaining $`I,J`$ in the short connector argument. In particular $`u,v`$ are distinct and nonadjacent.

Every triple of $`K`$ contains $`u`$. Otherwise the short connector $`x,u,c,y`$ retains that triple and $`J`$. Likewise $`x,a,v,y`$ shows every triple of $`K`$ contains $`v`$. Therefore each triple of $`K`$ has endpoints $`u,v`$ and no separator contacts except $`x,y`$ at those endpoints. Every vertex lies in a triple, so the only separators meeting $`K`$ are $`x,y`$.

Apply the shortcut argument to every triple of $`I`$. Its two separator contacts both meet $`K`$, so they must be $`x,y`$. Again every vertex lies in a triple. Now $`A`$ has no neighbours outside $`A`$ except $`x,y`$, and their deletion disconnects $`G`$. The [separating-pair theorem](TWO-CUT.md) rules out a missing score.

### Both middle stretches on one side

Suppose $`A=I\cup M\cup N`$. The last vertex $`a`$ of $`I`$ sees $`p`$. It cannot be universal in $`G[I]`$, since every centre of a triple in $`I`$ has no separator contact. Take the last non-neighbour $`c`$ of $`a`$ distinct from $`a`$. Its successor $`b`$ is adjacent to $`a`$ since $`c`$ cannot immediately precede $`a`$. Thus $`a,b,c`$ is a triple. Its centre $`b`$ is universal in $`G[I]`$, since any nonuniversal vertex starts a triple and therefore has a separator contact.

Reverse the initial segment through $`c`$, rejoining at $`b`$ by universality. Now $`I`$ starts at $`c`$ and ends at $`a`$. The triple gives contacts $`p,y`$, where $`y=q`$ or $`r`$. Its first forced shortcut supplies $`u\in M\cup N`$ adjacent to $`p,c`$. Use the edge $`cy`$ to reverse the prefix before $`y`$. The new orders in the two cases are

```math
 M^{\rm rev},p,I^{\rm rev},q,N,r,J
 \qquad\text{or}\qquad
 N^{\rm rev},q,M^{\rm rev},p,I^{\rm rev},r,J,
```

where $`I`$ denotes the reordered stretch. Both orders still have noncomplete outer stretches on opposite sides. In the first case reverse the whole order as well when applying the connector lemma. In either case $`F=M\cup N\cup J`$ and the omitted middle stretch is $`I`$.

Use the connector $`p,u,c,y`$. Removing $`u`$ from $`F`$ leaves one whole middle stretch of the original order in $`A`$ and all of $`J`$ in $`B`$, hence a triple on each side. The unused vertices of $`I`$ can be appended at $`p`$, starting at $`a`$ and reading the reordered $`I`$ backwards until just before $`c`$. This is a connector of three edges, the final contradiction.

## A three-connected family

Let $`m\ge5`$ be odd. Take two chordless cycles $`a_1,\ldots,a_m`$ and $`b_1,\ldots,b_m`$. For each $`s\in S=\{p,q,r\}`$ add an edge $`A_s^0 A_s^1`$ and an edge $`B_s^0 B_s^1`$. Join each endpoint of the first edge to $`s`$ and to every vertex of the first cycle, and each endpoint of the second edge to $`s`$ and to every vertex of the second cycle. There are no other edges.

Deleting $`S`$ separates the two sides. After any two deletions each side remains connected, since at least one cycle vertex and at least one added edge endpoint on each side survive. Every surviving separator meets a side, and at least one separator still meets both sides, since destroying each such connection requires a separate deletion. Thus the graph is three-connected. The distance between any two separators is four, since their neighbourhoods are disjoint and anticomplete and a cycle vertex connects those neighbourhoods in two steps.

A Hamilton order is

```math
\begin{aligned}
&A_r^0,A_r^1,a_1,A_p^0,\ p,\ A_p^1,a_2,\ldots,a_m,A_q^0,A_q^1,\ q,
\\ &B_q^0,B_q^1,b_2,\ldots,b_m,B_r^0,\ r,\ B_r^1,b_1,B_p^0,B_p^1 .
\end{aligned}
```

Both outer stretches are noncomplete. Each chordless odd cycle forces an omission in any transitively orientable set, since its vertices would have to alternate sources and sinks. Conversely delete one vertex from each cycle, orient each remaining path with alternating sources and sinks, and point every added edge endpoint towards its separator and its surviving cycle neighbours. Either direction within each added edge then gives a transitive orientation. The theorem therefore gives the full interval from $`2`$ to $`2m+13`$.

## Lean verification

[GPThreeCut.lean](GPThreeCut.lean) proves `three_cut_spectrum` and `three_cut_interval`. The hypotheses use a partition after removing $`S`$ and require a nonedge in each outer stretch. The [common-neighbour argument](GPThreeCommon.lean), [growth lemma](GPThreeGrow.lean) and [path extensions](GPThreePaths.lean) support the [connector argument](GPThreeConnector.lean). The weighted [shortcut lemma](GPThreeForce.lean) gives the [separator contacts](GPThreeContacts.lean), which lead to the [split case](GPThreeSplit.lean) and the [rotation](GPThreeReroute.lean) used in the [other case](GPThreeJoint.lean).

Clear1nsight used OpenAI Codex for the proof and formalization. The [verification script](verify_interval.sh) checks the two conclusions and the four-edge shortcut lemma, audits the public theorems and replays the modules with `leanchecker`. The example is a written application.
