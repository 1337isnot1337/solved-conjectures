# Paying for unmatched boundary gates

**Status:** completed scoped reduction for minimum-order counterexamples. Direct written self-audit, no independent review, no formal certification and no resolution of Bermond–Thomassen.

Fix $`d\ge k\ge1`$ and let $`D`$ be a minimum-order counterexample to packing $`k`$ disjoint directed cycles at minimum out-degree $`d`$. For a nonempty proper set $`S`$ put $`U=V(D)\setminus S`$. Write $`P(S)`$ for the exterior predecessors of $`S`$ and $`X(S)`$ for the sinks of $`D[S]`$. A tail in $`U`$ is deficient if it has fewer than $`d`$ out-neighbors in $`U`$. Each deficient tail is in $`P(S)`$.

## A paid private-path criterion

Assume $`|U|\ge d`$ and that we have $`t`$ disjoint directed cycles inside $`S`$. Suppose private paths, with pairwise disjoint interiors and endpoints in $`S`$, link all but at most $`t`$ deficient tails to different sinks of $`D[S]`$, avoiding the $`t`$ cycles. This is impossible.

Indeed, in $`D[U]`$ restore every linked tail's degree using arcs to its sink's out-neighbors, as in the [private-gate theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/PRIVATE-GATE-SUPPRESSION.md). Temporarily permit loops, which enables degree restoration even at order $`d`$. Restore each unmatched deficient tail by adding arbitrary outgoing arcs in $`U`$. In the resulting digraph a packing of $`k`$ cycles exists by minimal order and the classical loop conversion. For completeness, if its order is $`d`$, all loops are present and already supply $`d\ge k`$ cycles. Otherwise a counterexample with loops can have all looped rows completed without changing cycle packing with loops, after which removing the loops cannot increase packing and leaves minimum out-degree at least $`d`$. It would be a smaller loopless counterexample.

Discard every cycle using an arbitrary added arc. There are at most $`t`$ such cycles because their tails come from the unmatched set. Lift the other cycles along the private paths, using at most one arc per linked tail and thus at most once per path. These lifted cycles avoid the protected $`t`$ cycles in $`S`$, any of which may be used to replace the discarded cycles. This contradicts the conjectured failure for $`D`$.

## Tight sink sets

Let $`S`$ satisfy $`|P(S)|=|X(S)|+1`$ and $`X(S)\ne\varnothing`$. For every $`p_0\in P(S)`$ there exist $`|X(S)|`$ disjoint private paths from $`P(S)\setminus\{p_0\}`$ to $`X(S)`$; these use every start and every sink.

To prove this, put $`a=|X(S)`$. If the paths do not exist, the vertex form of Menger's theorem gives a separator $`Q`$ of size at most $`a-1`$, allowed to meet the starts or sinks. Use the auxiliary graph on $`S\cup(P(S)\setminus\{p_0\})`$ with arcs inside $`S`$ or arcs entering $`S`$ from the retained starts. Let $`T`$ be the vertices of $`S\setminus Q`$ unreachable from those starts in this auxiliary graph after deleting $`Q`$. Put $`j=|Q\cap X(S)|`$. Every original sink not in $`Q`$ belongs to $`T`$ and remains a sink. Every exterior predecessor of $`T`$ belongs to $`Q\cup\{p_0\}`$; moreover no original sink in $`Q`$ can point to $`T`$. Therefore
```math
|X(T)|\ge a-j,\qquad |P(T)|\le |Q|+1-j\le a-j.
```
The set $`T`$ is nonempty since $`j<a`$. This contradicts the [strict sink-boundary theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/SINK-BOUNDARY.md).

**Consequences.** First, every member of $`P(S)`$ is deficient. Otherwise select a nondeficient $`p_0`$ as the one omitted and use the paid criterion with $`t=0`$. Second, every directed cycle of $`D[S]`$ meets the union of the paths in **every** full linkage with **any** omitted start. Otherwise choose that cycle as the single protected replacement and apply the paid criterion with $`t=1`$. In particular each directed cycle in $`D[S]`$ contains a vertex that lies on some path to a sink of $`D[S]`$. No directed cycle can lie in a component that is unable to reach any induced sink. For a supplied tight set and a supplied internal cycle this can be tested by deleting that cycle in the auxiliary graph and checking maximum vertex-disjoint paths for each choice of spare start.

## Attribution and limit

The loop convention and safe contractions are classical, described in [Bang-Jensen, Wang and Wang, §4](https://arxiv.org/html/2610.11517v1#S4); Menger's theorem is standard. The repository's strict sink-boundary proof already shrinks failed private linkages. The additional argument here admits one spare start at a tight boundary, then charges failure at that start to a cycle avoiding all private paths. The exact general conjecture is still open; a tight set need not contain a cycle, and if it does, the proof does not supply a linkage that avoids it. Direct audit checked disjointness of all lifted segments, the temporary loops, the case of order exactly $`d`$, and the subtraction of separator vertices that were already sinks.
