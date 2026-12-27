# Terminal sets with a cut vertex

For a finite simple graph $`G`$, a set is in general position in an orientation when each shortest directed path meets it in at most two vertices. The largest size of such a set is the **score**. A transitive orientation has a forward shortcut for every directed two-edge path. Each general position set induces a transitive orientation, since a two-edge directed path without such a shortcut is shortest.

Call a vertex set $`H`$ terminal if its complement has a spanning path or is empty. We identify vertex sets with their induced subgraphs. Write $`c(H)`$ for the maximum order of a transitively orientable induced subgraph, and $`d(J,e)`$ for the same maximum on $`J`$ with $`e`$ a sink if present.

**Theorem.** Suppose $`H`$ is a connected terminal set admitting no transitive orientation. If $`H`$ has a cut vertex then $`c(H)`$ is a score of the full graph.

**Corollary.** The capacity of every Hamilton suffix or prefix with a cut vertex occurs as a score. If the segment is transitively orientable, apply the [comparability suffix theorem](COMPARABILITY.md), reversing the path for a prefix. Otherwise apply the theorem above. The cut vertex is required only in the induced segment. Its deletion may leave the full graph connected.

Thus a missing score $`2\le t\le c(G)`$ would force every end segment of capacity $`t`$ on every Hamilton path to be two-connected. Such segments exist on both ends since adding a vertex increases capacity by at most one. Each would have more than $`t`$ vertices, since a segment of order $`t`$ and capacity $`t`$ is transitively orientable.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). The [separating-pair theorem](TWO-CUT.md) concerns cuts of the full graph. Here the terminal set can have arbitrary edges to the complementary path.

## Reduction to a clique

Fix a cut vertex $`e`$ of $`H`$. At least one component of $`H-e`$ is noncomplete. Otherwise make $`e`$ a sink and order each clique with neighbours of $`e`$ first to orient $`H`$ transitively. If two components are noncomplete, split the components into two parts containing an induced three-vertex path each and use the [two-side theorem](DUAL.md). We may therefore take a nonempty clique component $`K`$ of $`H-e`$ with $`J=H-K`$ connected and $`J-e`$ containing an induced three-vertex path. Fix a neighbour $`u\in K`$ of $`e`$. Put $`k=|K|`$ and $`d=d(J,e)`$. Then

```math
c(H)=k+d.
```

For the lower bound use an anchored optimum in $`J`$, order $`K`$ with neighbours of $`e`$ first, and direct every edge between $`K`$ and $`e`$ into $`e`$. For the upper bound, a transitive set omitting $`u`$ has size at most $`k-1+c(J)\le k+d`$, by deleting $`e`$. If $`u,e`$ are both present, the edge between them forces $`e`$ to be a source or sink on the selected portion of $`J`$. Omitting $`e`$ already gives the required bound.

Assume $`t=k+d`$ is missing. Call a cut orientation high if its score exceeds $`t`$. Direct the complementary path forward with chords backward and its boundary into $`H`$. Fix the edge $`u\to e`$ throughout. A high orientation exists by the transitive construction for $`k+d`$, directing the remaining boundary of the transitive set outwards inside $`H`$. Any vertex of $`J-e`$ selected in a maximum general position set may be made a sink while preserving high score and all these constraints, by the [selected-sink observation](BRIDGE.md#using-a-missing-score). Indeed, keeping all other selected vertices loses at most one, and $`t`$ is missing. At most two selected vertices lie on the complementary path, since no arc advances more than one position and the path cannot be left and re-entered. Every maximum set $`S`$ in a high orientation satisfies $`|S\cap H|\ge k+d-1`$.

Write $`N=N_J(e)`$ and $`R=J-(N+e)`$. The next step also works when $`R`$ is empty.

## Forcing all arcs away from the cut vertex in the second part

Among high orientations maximize the number of arcs from $`e`$ into $`N`$. Suppose some $`v\in N`$ still points to $`e`$. Keep the maximizing pattern of edges incident to $`e`$ and apply the following tie-breakers in sequence.

1. Within $`N`$, maximize the number of arcs from non-neighbours of $`v`$ to neighbours of $`v`$, counting $`v`$ itself as a non-neighbour.
2. Maximize the number of arcs from $`N`$ to $`R`$.
3. In $`J-e`$, let $`B_i`$ be the vertices reachable from $`v`$ in at most $`i`$ steps. Let $`P_i`$ consist of the pairs $`(a,b)`$ with $`a\in B_i`$ and either $`b\in B_i`$ or $`a\to b`$. Minimize the counts $`|P_i|`$ in decreasing order of $`i`$, starting at $`|J|`$, beyond which the sets are constant.

At each maximization keep the maximizing set of arcs fixed before continuing. Fix a maximum general position set $`S`$ in the resulting orientation. Every selected neighbour of $`e`$ in $`J`$ receives its edge from $`e`$, since otherwise making it a sink increases the initial count. Thus $`v`$ is absent. By the first tie-breaker, each selected neighbour of $`v`$ in $`N`$ receives all its edges from non-neighbours of $`v`$ in $`N`$, including $`v`$ itself. Making that neighbour a sink could only add such arcs. Similarly every selected vertex of $`R`$ receives all its edges from $`N`$, by the second tie-breaker.

No selected vertex $`w`$ of $`R`$ is internal to a shortest path from $`v`$ in $`J-e`$. Otherwise write $`m`$ for the distance to $`w`$ along that path and $`b`$ for the next vertex. Make $`w`$ a sink, preserving all earlier counts. For $`i\ge m`$, the set $`B_i`$ can only shrink. Indeed it already contained $`w`$ and every new path to another vertex avoids $`w`$. Also $`w`$ stays in $`B_i`$, so the new arcs into it cannot add a pair to $`P_i`$. But $`P_m`$ loses $`(w,b)`$ since $`b`$ was at distance $`m+1`$ and $`w`$ no longer points to it. This contradicts the final tie-breaker. In particular no selected edge of $`R`$ points from a neighbour of $`v`$ to a non-neighbour, by considering two-edge geodesics from $`v`$.

Let $`T=S\cap(N\cup R)`$. If both $`u,e`$ are absent, $`|T|\ge d`$ and we can append $`e`$ as a sink, since selected edges across $`N,R`$ point into $`R`$. This contradicts $`d`$. If either $`u`$ or $`e`$ is present, the selected parts of $`N,R`$ are anticomplete. Indeed any edge between them gives

```math
u\to e\to n\to r,\qquad n\in S\cap N,\quad r\in S\cap R.
```

This is geodesic, since paths cannot exit $`H`$, every path from $`K`$ to $`J-e`$ passes through $`e`$, and $`e`$ misses $`r`$. Its suffix from $`e`$ is also geodesic, so either choice of selected vertex violates general position.

Now append $`v`$ as a source and $`e`$ as a sink to $`T`$, with $`v\to e`$. The conditions on the order of the neighbours of $`v`$ inside each part make this transitive, and there are no selected edges across the parts. It follows that $`|T|\le d-2`$. Thus $`S`$ contains $`e`$ and all of $`K`$. The path $`u\to e\to n`$ then forbids selecting any $`n\in N`$.

Reverse just $`v\to e`$. The set $`S-e`$ remains in general position. All old shortest paths between retained endpoints avoided the selected vertex $`e`$ and still exist. Thus a new violating geodesic must use $`e\to v`$. Its prefix ending at $`e`$ was shortest before the reversal. A shorter old route avoiding $`v\to e`$ would still exist, and one using it would reach $`v`$ earlier than the new geodesic. No retained vertex can be internal to this prefix by old general position. The suffix starting at $`v`$ cannot exit $`H`$ or enter $`K`$, since the latter would repeat $`e`$. Thus it is a shortest path from $`v`$ in $`J-e`$, with no selected internal vertex by the final tie-breaker and the exclusion of $`N`$. As $`v`$ itself is unselected, this proves the claim. The new score is at least $`t`$, hence above $`t`$, contradicting maximality of the number of arcs from $`e`$ into $`N`$.

## An order after forcing these arcs

We now have $`e\to N`$, a condition preserved by sink moves in $`J-e`$.

If $`R`$ is empty, $`e`$ is universal in $`J`$ and $`c(N)=d-1`$. Impose the [ordinary excluding order](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) on $`N`$ by selected-sink moves. At most $`d-2`$ vertices of $`N`$ are selected since $`N=J-e`$ contains an induced three-vertex path. Thus $`e`$ and all of $`K`$ are selected. But then no vertex of $`N`$ can be selected, contradicting $`|S\cap N|\ge d-2>0`$.

Now suppose $`R`$ is nonempty. Choose an induced path $`e,v,z`$ with $`v\in N`$ and $`z\in R`$, possible by connectedness. Impose a forward order on $`J-e`$ using the weighted selected-sink argument. Put $`N`$ first, then $`z`$, then $`R-z`$. Refine each block with neighbours of $`z`$ first, then neighbours of $`v`$ first within each resulting block. The [weight argument](BRIDGE.md#using-a-missing-score) ensures that every selected vertex receives its arcs from all earlier vertices, including unselected ones.

For the new maximum set $`S`$ put $`T=S\cap(N\cup R)`$ again. As above $`u,e`$ cannot both be absent, so the selected portions of $`N,R`$ are anticomplete. We show $`|T|\le d-2`$ again.

* If $`z`$ is absent, append $`e,z`$ as sinks. Their neighbours are first in each selected component.
* If $`z`$ is present, no selected vertex of $`N`$ sees $`z`$, so $`v`$ is absent. In $`R`$ no selected neighbour of $`z`$ sees a selected non-neighbour of $`z`$, by transitivity and the forward order starting at $`z`$. Thus neighbours of $`v`$ are first in each selected component of $`R`$, including that of $`z`$. This also holds in $`N`$. Append $`v`$ as a sink and $`e`$ as a source with $`e\to v`$. This gives the bound by reversing the transitive orientation.

Consequently $`e`$ and all of $`K`$ are selected and no vertex of $`N`$ is selected. No selected vertex $`r`$ of $`R`$ sees $`v`$ since $`v\to r`$ would make $`u,e,r`$ lie on a geodesic. In particular $`z`$ is absent. We can now append $`e,v,z`$ to $`T`$, with $`v`$ pointing to $`e,z`$ and all neighbours of $`z`$ pointing to $`z`$. This is transitive since $`v,e`$ miss $`T`$ and the neighbours of $`z`$ are first there. We obtain at least $`(d-2)+3=d+1`$ vertices in $`J`$ including $`e`$ as a sink, a contradiction.

## An example in a three-connected graph

Take a chordless cycle $`e,x,y,z,a,e`$ and a clique $`K`$ of order $`k\ge 2`$. Join each vertex of $`K`$ to $`e`$ alone on the cycle. These vertices form $`H`$. Add three more vertices $`p,q,r`$ inducing a triangle. Join every vertex of $`H`$ to exactly two of them, with $`a`$ missing $`p`$, $`y`$ missing $`q`$ and the others missing $`r`$. This graph has a Hamilton path in the order $`r,q,p,K,e,x,y,z,a`$. It stays connected after deleting any two vertices. If at least two triangle vertices survive, every surviving vertex of $`H`$ meets the remaining triangle. Otherwise $`H`$ is intact and connected, and the surviving triangle vertex meets it.

The suffix $`H`$ has cut vertex $`e`$. Its capacity is $`k+4`$, since a transitive orientation of a chordless five-cycle would have to alternate sources and sinks. Deleting $`a`$ suffices. Orient $`K`$ transitively into $`e`$, with $`x`$ pointing to $`e,y`$ and $`z`$ pointing to $`y`$. The corollary gives $`k+4`$ as a score of the full graph. Its maximum is at least $`k+6`$. Indeed, add $`q`$ to this transitive set as a sink. Its only non-neighbour $`y`$ is a sink already. Now add $`p`$ as a universal source.

## Lean verification

[GPGeoTerminal.lean](GPGeoTerminal.lean) proves `terminal_cut`, using the clique case in [GPGeoCut.lean](GPGeoCut.lean). [GPGeoSuffix.lean](GPGeoSuffix.lean) proves `suffix_cut_score` for any suffix with a cut vertex. The forcing argument uses the [arc counts](GPGeoWeights.lean), the [directed balls](GPGeoPotential.lean) and the [single-edge reversal](GPGeoReversal.lean) in [GPGeoRaise.lean](GPGeoRaise.lean). The [last order](GPGeoRank.lean) and [anchored extensions](GPGeoEnd.lean) complete the proof. Clear1nsight used OpenAI Codex for the proof and formalization.

The [verification script](verify_interval.sh) checks both theorem statements, as well as the shortest-path and reversal lemmas, and replays the proof modules. The example is a written application.
