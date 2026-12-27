# A separated segment of a Hamilton path

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton order $`L,X,R`$, all three blocks nonempty. Write $`p`$ for the last vertex of $`L`$ and $`q`$ for the first vertex of $`R`$. Suppose every edge from $`X`$ to its complement ends at $`p`$ or $`q`$. Write $`U=L\cup R`$. Every integer from two through $`c(U)`$ occurs as the general position number of an orientation of $`G`$.

Here $`c(B)`$ is the largest order of an induced comparability subgraph of $`G[B]`$, called its capacity. We write $`c(G)=c(V(G))`$. The block $`X`$ can have arbitrary chords. The attachments $`p,q`$ need only have the adjacencies required by the Hamilton path, and the edge $`pq`$ is optional. When another vertex remains outside the segment and its two attachments, the [upper range](HIGH.md) completes the interval.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). It generalizes the lower part of the [clique argument in #3056](https://github.com/1337isnot1337/solved-conjectures/pull/3056) by keeping just one vertex of the block off the geodesic. We use the [degree-two proof from #3051](https://github.com/1337isnot1337/solved-conjectures/pull/3051) for the exterior portions of the Hamilton path.

## Placing the segment

It suffices that $`G`$ is traceable and the specified nonempty set $`X`$ admits a spanning traversal from $`p`$ to $`q`$. In other words, some path from $`p`$ to $`q`$ has interior exactly $`X`$. As before all edges leaving $`X`$ must end at $`p`$ or $`q`$.

To see this, read a Hamilton path as $`I,p,M,q,J`$, with any of $`I,M,J`$ possibly empty. Each of these three pieces lies entirely in $`X`$ or entirely outside it. If $`I`$ meets $`X`$, then $`I\subseteq X`$. The vertices outside $`X`$ on $`p,M`$ form an initial segment starting at $`p`$, and likewise on $`q,J`$. Traverse the first segment backwards, use the prescribed path through $`X`$, then finish on the second segment. The case when $`J`$ meets $`X`$ is symmetric. If neither outer piece meets $`X`$, then $`X=M`$ already.

## Orders and missing scores

A set is in general position if each directed geodesic meets it in at most two vertices. The score is the largest size of such a set. By the [endpoint argument](BRIDGE.md) the maximum score is $`c(G)`$. Removing a vertex reduces capacity by at most one. Write $`B+v`$ for adjoining a vertex and $`B-v`$ for deleting one.

For $`q\in B`$, let $`d(B,q)`$ be the maximum size of a transitively orientable subset of $`B`$ permitting $`q`$ as a sink if present. If $`B`$ contains an induced three-vertex path then the [ordering lemma](DEGREE-TWO.md#two-facts-about-orders) gives an order of $`B`$ with all forward transitive subsets of size at most $`d(B,q)-1`$. A forward transitive subset is one on which directing all edges forward gives a transitive orientation.

If a target $`t`$ is missing, we can [impose any order](BRIDGE.md#using-a-missing-score) on the edges between selected vertices of $`B`$ starting with score at least $`t`$ by making selected vertices in $`B`$ sinks. Any orientation constraints preserved by those moves are retained, and the resulting score is above $`t`$. Since a general position set induces a transitive orientation, the selected vertices in $`B`$ now form a forward transitive subset.

Put $`u=c(U)`$ and suppose $`t\in[2,u]`$ is missing. The [first four scores](COMPARABILITY.md) and [one below the maximum](BRIDGE.md#one-below-the-maximum) give $`5\le t\le u`$ and $`t\le c(G)-2`$. We can assume $`|X|\ge2`$ by the [degree-two result](DEGREE-TWO.md). The deletion of $`p,q`$ disconnects $`G`$, since $`|U|\ge t`$. The [endpoint result](ENDPOINT-CUT.md) gives $`|L|,|R|\ge2`$. Read either direction of this path, renaming $`p,q`$ accordingly. Write $`y`$ for the last vertex of $`X`$ next to $`q`$ and let $`Z`$ be the rest of $`X`$ in reverse path order starting at the predecessor $`r`$ of $`y`$.

## Keeping an arc to the exit

Take any path $`P`$ from $`p`$ in $`G[U]`$ avoiding $`q`$. Set $`A=Z,P`$, $`B=U\setminus P`$ and $`H=B+y`$. The only neighbour of $`y`$ in $`B`$ is $`q`$. Thus

```math
c(H)=1+d(B,q).
```

For the lower bound take an extremal transitive subset of $`B`$ with $`q`$ a sink if present, and add $`y`$ with $`y\to q`$ when applicable. For the upper bound, omitting $`y`$ gives size at most $`c(B)\le d(B,q)+1`$ by deleting $`q`$. If $`y`$ and $`q`$ are both present, then $`q`$ must be a source or a sink on the chosen vertices of $`B`$. Indeed the edge between $`q`$ and $`y`$ forbids a two-step path through $`q`$ without its shortcut. Reverse all arcs if needed.

**Claim.** If $`B`$ contains an induced three-vertex path then $`c(H)`$ is attained.

Suppose otherwise. Orient $`A`$ forward, its chords backward, its boundary into $`H`$, and use the preceding transitive construction to attain $`c(H)`$ inside $`H`$, directing the boundary of the chosen transitive subset outward in $`H`$. In particular $`y\to q`$ holds even if $`q`$ was omitted. Force the order on $`B`$ bounding the selected vertices there by $`d(B,q)-1`$. This preserves $`y\to q`$. Since $`A`$ is geodesic and the score is above $`d(B,q)+1`$, the resulting maximum set $`S`$ contains $`y`$.

Reverse just $`r\to y`$. Now $`y,A`$ is geodesic with boundary into $`B`$. We show that $`S-\{y\}`$ stays in general position. Otherwise a new geodesic between retained endpoints with an internal retained vertex must use $`y\to r`$, since old shortest paths between retained endpoints avoided $`y`$ and still exist. The predecessor $`a`$ of $`y`$ belongs to $`Z`$ or equals $`p`$. The first endpoint belongs to $`A`$. The final endpoint lies outside $`A`$, since at most two vertices in $`A`$ were selected and there is no return from $`B`$.

A shortest path from $`y`$ through $`r`$ cannot exit at $`q`$, since $`y\to q`$ is direct. Every other exit to $`B`$ must be from $`P`$, because the only outside neighbours of $`X`$ are $`p,q`$. To reach $`P`$ from $`r`$ in $`A`$, every vertex from $`r`$ through $`p`$ must be traversed, since arcs advance the rank by at most one. In particular the path repeats $`a`$. This proves preservation.

The score is therefore still at least $`d(B,q)+1`$. Forcing the same order on $`B`$ again gives score above $`d(B,q)+1`$ but at most $`2+(d(B,q)-1)`$ by the enlarged geodesic. This proves the claim.

## The starting capacity

At $`P=\{p\}`$, we have $`c(H)\ge u-1`$ by deleting $`p,q`$ from a largest transitive set on $`U`$ and adjoining $`y`$. In fact $`c(H)\ge t`$ in the missing-score situation. Otherwise $`t=u`$, $`d(U-p,q)=u-2`$ and $`c(U-p)=u-1`$. Thus $`U-p`$ contains an induced three-vertex path, since on a union of disjoint cliques $`q`$ can always be made a sink.

In that event take $`X`$ as a geodesic with boundary into $`U`$, attaining $`u`$ in $`U`$. Force on $`U-p`$ the order excluding all forward transitive subsets of size $`d(U-p,q)`$. The resulting maximum set has at most $`u-3`$ vertices on $`U-p`$, possibly $`p`$, and at most two on $`X`$. This contradicts a score above $`t=u`$.

## The two exterior lengths

Remove successive vertices along a path in $`U`$ starting at $`p`$ and let $`P`$ be the prefix removed. Each step decreases $`c(H)`$ by at most one. Whenever $`c(H)=t`$ with $`q`$ not yet removed, the claim forces $`B`$ to be a disjoint union of cliques. Thus $`d(B,q)=|B|`$ and $`|B|=t-1`$.

Use the [next step from the degree-two proof](DEGREE-TWO.md#what-a-missing-score-forces). If the next vertex $`v`$ differs from $`q`$, then $`q`$ must be isolated in $`B-v`$. Otherwise $`(B-v)+y`$ is terminal with complement path $`Z,P,v`$. It has order $`t-1`$ and contains the induced path $`y,q,b`$ for a remaining neighbour $`b`$ of $`q`$. Deleting $`q`$ leaves disjoint cliques each uniformly adjacent or nonadjacent to $`q`$. The [adding-one-vertex argument](DEGREE-TWO.md#orientation-lemmas-for-terminal-sets) gives $`t`$.

Each outer clique has length at most $`t-3`$ by the [clique-plus-two construction](CONSECUTIVE-PAIR.md#the-low-scores). If $`R`$ were complete, removing all of $`L`$ in reverse order would leave capacity at most $`|R|+1\le t-2`$. Thus when $`t`$ is reached, a further step is available and $`q`$ retains a neighbour in $`R`$. This is impossible. Interchanging the two sides excludes a complete $`L`$.

Take an admissible crossing $`ab`$, with $`a\in L,b\in R`$ and strict outer prefixes $`C,D`$ satisfying $`c(C)+c(D)\le t-2`$. Use the detour $`p,\ldots,a,b,\ldots,q`$. After the last step the remaining capacity is $`1+c(C\cup D)\le t-1`$. Therefore equality to $`t`$ is reached before $`q`$ is removed. At least one vertex of the detour remains, and at most two remain by the one-further-step argument. Thus $`C,D`$ are cliques and

```math
|C|+|D|\in\{t-2,t-3\}.
```

This holds in either direction and every Hamilton order preserving a separated middle block.

The [minimum-crossing proof](DEGREE-TWO.md#excluding-crossing-edges-of-small-exterior-capacity) now applies. Minimize the sum over all admissible edges and all such orders. No earlier crossing is possible from $`C`$ to $`D+b`$ or from $`D`$ to $`a`$. At sum $`t-2`$ use the terminal set $`(C+a)\cup(D+b)`$. At sum $`t-3`$ include the next vertex after $`a`$ towards the middle. If this belongs to $`L`$ the proof only uses the profile and permitted prefix changes. If it belongs to $`X`$, then $`a=p`$ and it misses $`C`$ and $`D+b`$, since $`b=q`$ would imply $`|U|=t-1<u`$. These are exactly the inputs of Cases 2 and 3 there. No admissible edge remains.

The [argument for the remaining two ends](DEGREE-TWO.md#the-remaining-two-ends) uses $`t\le u\le c(L)+c(R)`$ and the same outer-clique bounds. Its occasional vertex in $`X`$ misses each of the two strict outer cliques. Every path change preserves the entire middle block and its attachments. This gives $`t`$, a contradiction.

## Lean verification

[GPMiddle.lean](GPMiddle.lean) proves `separated_middle` for the given Hamilton order and `traceable_block` using [placement of a spanning traversal](GPMiddleReposition.lean). The [one-edge reversal](GPMiddleReversal.lean) and the [order forcing](GPMiddleForce.lean) apply to the [path with the interior prepended](GPMiddleJoin.lean). The [starting bound](GPMiddleStart.lean) and [prefix argument](GPMiddleProfileCore.lean) give the [two exterior lengths](GPTwinProfile.lean). The final [crossing](GPTwinCrossTerminal.lean) and [remaining ends](GPTwinFar.lean) lemmas now allow the general block.

Clear1nsight used OpenAI Codex for the argument and formalization. The [verification script](INTERVAL.md#lean-verification) checks both versions of the inclusive bound.
