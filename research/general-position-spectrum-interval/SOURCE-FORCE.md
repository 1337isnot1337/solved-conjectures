# Prescribing a source and a sink at a missing score

Let $`G`$ be a finite simple graph. A set is in general position in an orientation $`D`$ if it meets every shortest directed path in at most two vertices. Equivalently, no shortest path between two of its vertices contains a third, since every subpath of a shortest path is shortest. Write $`g(D)`$ for the largest size of such a set, called the **score**. A score is missing if no orientation of $`G`$ has that score.

Identify a vertex set $`H`$ with its induced subgraph. Write $`c(H)`$ for the largest size of a subset admitting a transitive orientation. In such an orientation every directed two-edge path has a forward shortcut. Write $`d(H,e)`$ for the same maximum with $`e`$ required to be a sink **if present**. Call $`H`$ terminal if $`P=V(G)\setminus H`$ is empty or has a spanning path.

**Source theorem.** Suppose $`t`$ is missing and $`D`$ is an orientation with $`g(D)\ge t`$. Assume all edges between $`P`$ and $`H`$ point into $`H`$ and the orientation induced on $`P`$ has score at most two. For each $`e\in H`$ there is an orientation $`E`$ with $`g(E)\ge t`$ that agrees with $`D`$ on every edge touching $`P`$ and makes $`e`$ a source in $`H`$.

**Sink theorem.** Let $`H`$ be terminal. If $`c(H)`$ is missing, then for each $`e\in H`$ some $`M\subseteq H`$ of size $`c(H)`$ **contains** $`e`$ and admits a transitive orientation with $`e`$ a sink. In particular $`d(H,e)=c(H)`$. The set $`M`$ may depend on $`e`$. Neither $`H`$ nor $`H-e`$ needs to be connected.

The [Hamilton path proof](HAMILTON.md) uses the source theorem to preserve a fixed exterior orientation. The sink theorem gives a criterion for attaining the capacity of a terminal set. We apply it below to a family of arbitrarily high vertex connectivity.

These are partial results for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). The [terminal cut argument](TERMINAL-CUT.md) in [#3146](https://github.com/1337isnot1337/solved-conjectures/pull/3146) supplies the shortest-path optimization and the neighbour priorities used here. The source theorem also uses the [selected-vertex argument](BRIDGE.md#using-a-missing-score). Its path version uses the [bound on the exterior](GPScatteredJoin.lean) from the [separating-pair proof in #3085](https://github.com/1337isnot1337/solved-conjectures/pull/3085).

## Moving a selected vertex

Fix a missing score $`t`$. Call an orientation high if its score is at least $`t`$. In any high orientation choose a maximum general position set $`S`$. Its vertices are called selected and $`|S|\ge t+1`$. The orientation on $`S`$ is transitive, since a directed two-edge path without a forward shortcut is shortest.

Making a selected vertex $`w`$ a sink preserves high score. Indeed, shortest paths between the other selected vertices avoid $`w`$, so they survive. After the move, a path between such vertices cannot use the sink internally, so it was already present. Thus $`S-w`$ stays in general position. Whenever the cut points into $`H`$, this move at $`w\in H`$ preserves all edges touching $`P`$.

## Proof of the source theorem

Fix $`e\in H`$. Among high orientations agreeing with $`D`$ on every edge touching $`P`$, maximize the number of arcs from $`e`$ into $`H`$. Subject to this, minimize the number of vertices of $`G`$ that can reach $`e`$, counting $`e`$ itself. If the chosen orientation has no incoming arc at $`e`$ from $`H`$ we are done. Otherwise choose such an arc $`v\to e`$ and keep the family of orientations attaining both optima and containing that arc.

For each orientation $`F`$ in this family form $`F'`$ by reversing only $`v\to e`$. We make the last choice among these hypothetical reversals, before knowing whether any of them is high.

### A shortest-path potential

In $`F'`$ let $`B_k`$ consist of the vertices reachable from $`e`$ in at most $`k`$ steps. Minimize the sizes of the sets

```math
Q_k=\{(a,b)\mid a\in B_k,\ (b\in B_k\ \text{or}\ a\to b)\}.
```

Give larger radii priority. The sets stabilize by radius $`|V(G)|`$, so this is a finite lexicographic choice.

Suppose $`w`$ is internal to a shortest path from $`e`$, at distance $`m`$, and $`b`$ is its successor on that path. Making $`w`$ a sink cannot enlarge $`B_k`$ for $`k\ge m`$. Only $`w`$ could become newly reachable within the radius, and it was already in the ball. Each new arc has head $`w`$, so it cannot add a pair to $`Q_k`$ either. At $`k=m`$ the pair $`(w,b)`$ disappears since $`b`$ is at distance $`m+1`$ and $`w`$ loses its outgoing arcs. Thus this move cannot stay within the family of hypothetical reversals.

### What the two earlier choices imply

Take the corresponding $`F`$ and a maximum general position set $`S`$ in $`F`$. The vertex $`v`$ is absent from $`S`$, since making it a sink would increase the first count.

For $`w\in(S\cap H)-e`$, making $`w`$ a sink in $`F`$ keeps the first count maximal. The move cannot remove any outgoing arc of $`e`$. It also cannot give any new vertex access to $`e`$, as a path ending at $`e`$ cannot use the new sink. By minimality, the set of vertices that can reach $`e`$ is unchanged. In particular $`w`$ could not reach $`e`$ before the move, since it cannot do so afterwards. Nor could it reach $`v`$, which had the arc $`v\to e`$.

This sink move preserves $`v\to e`$ and commutes with reversing that arc. The potential therefore excludes every such $`w`$ from the interior of every shortest path starting at $`e`$ in $`F'`$.

### Why the reversal keeps the score high

If $`e\in S`$, retain $`S-e`$. Old shortest paths between retained vertices avoid $`e`$ and survive. If a shortest path in $`F'`$ between retained vertices contains another retained vertex, it must use $`e\to v`$. Its prefix up to $`e`$ was shortest in $`F`$. Indeed, a shorter old route avoiding $`v\to e`$ would still exist. A shorter old route using that arc would reach $`v`$ before the new geodesic, again giving a shortcut. So no retained vertex lies internally on this prefix, by general position in $`F`$. The suffix from $`e`$ stays in $`H`$ and has no selected internal vertex by the potential. This proves the claim in this case.

If $`e\notin S`$, put $`T=S\cap H`$. At most two vertices of $`S`$ lie in $`P`$, since a directed path cannot leave $`P`$ and return. Thus $`|T|\ge t-1`$. Every walk starting in $`T`$ is unchanged by the reversal in either direction. A first changed step would require reaching $`e`$ or $`v`$ along unchanged arcs. Consequently $`T`$ stays in general position and no member can reach $`e`$. The potential rules out any member of $`T`$ internal to a shortest path from $`e`$, so $`T\cup\{e\}`$ is in general position in $`F'`$.

In both cases $`g(F')\ge t`$. The reversal fixes all edges touching $`P`$ and increases the number of arcs from $`e`$ into $`H`$, a contradiction.

## Proof of the sink theorem

Now take $`t=c(H)`$ and suppose it is missing. For any chosen order of $`H`$ we can find a subset $`S\subseteq H`$ with $`|S|+1\ge c(H)`$ whose edges, directed forward in this order, form a transitive orientation.

Indeed, orient a spanning path of $`P`$ forwards and its chords backwards, allowing $`P`$ to be empty. Send all cut edges into $`H`$. In $`H`$ give a subset of size $`c(H)`$ a transitive orientation and direct its boundary edges in $`H`$ outwards. This gives score at least $`c(H)`$ because paths between vertices of the subset cannot leave and return. Among high orientations with the fixed exterior and cut, maximize the numbers of forward arcs within $`H`$ lexicographically by the position of their tails, earliest first. A selected vertex of $`H`$ must receive all its edges from earlier vertices. Otherwise making it a sink gains a forward arc at an earlier tail and loses none before that tail. At most two selected vertices are on the exterior geodesic, giving the required $`S`$ inside $`H`$.

Fix $`e\in H`$ and partition $`H-e`$ into the neighbours $`N`$ of $`e`$ and the remaining vertices $`R`$. We use the following elementary rule. A new vertex can be adjoined as a sink to a transitive orientation if every arc whose head sees the new vertex also has its tail adjacent to that vertex. This gives exactly the shortcuts needed for the new two-edge paths.

If there is no edge between $`N`$ and $`R`$, take any maximum transitive set, remove $`e`$ if present and adjoin it as a sink. The rule applies because no edge enters $`N`$ from $`R`$. The resulting set has size at least $`c(H)`$ and hence exactly $`c(H)`$.

Otherwise choose an edge $`vz`$ with $`v\in N`$ and $`z\in R`$. Apply the order argument with the blocks

```math
\{e\},\quad N,\quad\{z\},\quad R-\{z\}.
```

Within $`N`$ and $`R-\{z\}`$ put neighbours of $`z`$ first, breaking ties by placing neighbours of $`v`$ first. We show that the resulting forward transitive set $`S`$ can be enlarged by one vertex, with $`e`$ a sink after reorienting.

* If $`e\notin S`$, append $`e`$ as a sink. The order prevents any arc from $`R`$ into $`N`$.
* If $`e\in S`$, put $`T=S-e`$. The sets $`T\cap N`$ and $`T\cap R`$ are anticomplete. An edge between them would point from $`N`$ to $`R`$ and would require a shortcut from $`e`$ into $`R`$. If $`z\notin T`$, adjoin $`z`$ as a sink by the priority given to its neighbours in each part. Restore $`e`$ as a sink. No arc enters $`N`$ from $`R`$.
* If both $`e,z\in S`$, then $`v\notin T`$. Consider an arc $`x\to y`$ of $`T`$ with $`y`$ adjacent to $`v`$. If $`x=z`$ then $`x`$ sees $`v`$. Otherwise $`y\ne z`$, since $`z`$ comes first in $`R`$ and the two selected parts are anticomplete. The priority for neighbours of $`z`$ shows that $`zy`$ implies $`zx`$. Conversely, if $`zx`$ is present then $`x\in R`$ and transitivity on $`z\to x\to y`$ gives $`zy`$. Thus $`x,y`$ agree on adjacency to $`z`$ and the tie-breaker forces $`x`$ to see $`v`$. Adjoin $`v`$ to $`T`$ as a sink. Reverse this transitive orientation, making $`v`$ a source, and restore $`e`$ as a sink. Again no arc enters $`N`$ from $`R`$.

The resulting transitive set contains $`e`$ and has size $`|S|+1\ge c(H)`$. This proves the theorem.

## A criterion for attaining a score

By contraposition, if a prescribed $`e\in H`$ cannot occur as a sink in a maximum transitive subset of the terminal set $`H`$, some orientation of the full graph has score $`c(H)`$.

In particular suppose $`H-e`$ admits a transitive orientation. Suppose two subsets of $`H`$ intersect only at $`e`$ and each forbids a transitive orientation with $`e`$ a sink. A transitive subset containing $`e`$ as a sink must omit two different vertices. Since $`c(H)\ge |H|-1`$, the criterion applies.

A cycle $`e,a,b,c,d,e`$ gives such an obstruction when $`eb,ac,bd,ec`$ are absent. The diagonal $`ad`$ is unrestricted. If $`e`$ is a sink, the first three missing shortcuts successively force $`a\to b`$, $`c\to b`$ and $`c\to d`$. Then $`c\to d\to e`$ requires the last missing shortcut.

## A family distinguishing compulsory inclusion

For $`m\ge2`$ start with a complete bipartite graph with classes

```math
X=\{a_i,c_i\mid 1\le i\le m\},\qquad
Y=\{b_i,d_i\mid 1\le i\le m\}.
```

Delete the $`m`$ edges $`a_i d_i`$. Add a vertex $`e`$ adjacent precisely to their $`2m`$ endpoints. Let this be $`G[H]`$. Allow any exterior with a spanning path, including an empty exterior, and arbitrary edges to $`H`$.

The five-cycles $`e,a_i,b_i,c_i,d_i,e`$ are induced and pairwise disjoint outside $`e`$. Each forbids even an unrestricted transitive orientation, since sources and sinks would have to alternate around an odd cycle. A set containing $`e`$ must therefore omit at least one other vertex per cycle to admit a transitive orientation. Deleting $`e`$ leaves a bipartite graph. Hence $`c(H)=4m`$ and $`H-e`$ is the unique maximum transitive subset. For every $`x\in H`$ we still have $`d(H,x)=4m`$. The maximum set omits $`e`$, and either bipartition class can consist of sinks. Since no maximum set contains $`e`$, the sink theorem gives score $`4m`$ for $`G`$.

The induced graph on $`H`$ is $`2m`$-regular and has diameter two. Two vertices in one class have a common neighbour in the other. The deleted pairs connect through $`e`$, and $`e`$ reaches each of its non-neighbours through a surviving edge of the bipartite graph.

Its vertex connectivity is $`2m`$. Remove at most $`2m-1`$ vertices. Both classes survive and together retain at least $`2m+1`$ vertices. If each retains at least two, the larger retains at least three. Any pair in the smaller then has a common neighbour and every vertex of the larger sees the smaller. If $`e`$ survives it still has a neighbour. If one class retains just one vertex, the other is intact and $`e`$ survives. The lone vertex is adjacent to the intact class except possibly its former matching partner, and such a pair connects through $`e`$. Conversely deleting the $`2m`$ neighbours of $`e`$ isolates it.

## Lean verification

[GPSourceChoice.lean](GPSourceChoice.lean) proves `source_choice` using the [directed balls](GPGeoPotential.lean). [GPSourceReversal.lean](GPSourceReversal.lean) proves `source_reversal` using the [selected reversal lemma](GPGeoReversal.lean). [GPSourceForce.lean](GPSourceForce.lean) combines them in `source_force` and its path version `source_state`.

[GPSourceAnchor.lean](GPSourceAnchor.lean) independently proves `anchor_extension`, `compulsory_anchor` and `compulsory_cap` using the [weighted order argument](GPWeightedOrder.lean). Its `anchor_score`, `anchor_obstructions` and `anchor_path_obstruction` give the criterion and the five-vertex obstruction. The family above is a written application.

Clear1nsight used OpenAI Codex for the arguments and formalization. See [the verification instructions](INTERVAL.md#lean-verification).
