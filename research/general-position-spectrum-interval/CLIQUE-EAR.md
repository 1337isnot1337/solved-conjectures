# A clique with two common outside neighbours

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton path. Suppose $`X`$ is a nonempty clique and there are distinct vertices $`p,q`$ outside $`X`$ such that

```math
N(v)=(X\setminus\{v\})\cup\{p,q\}\qquad (v\in X).
```

Then the spectrum of general position numbers over all orientations of $`G`$ is exactly $`[2,c(G)]\cap\mathbb Z`$. Here $`c(S)`$ is the largest order of a transitively orientable induced subgraph of $`G[S]`$, and $`c(G)=c(V(G))`$. The edge $`pq`$ is optional. The [examples](#examples-with-unbounded-minimum-degree) allow arbitrarily large minimum degree.

**Corollary.** The same conclusion holds if deleting two vertices leaves a component of order at most two. More generally, it suffices that some nonempty set of at most two vertices has all outside neighbours among the given pair. If a vertex has degree at most two, use the [leaf](BRIDGE.md) or [degree-two](DEGREE-TWO.md) theorem. Otherwise the small set has two vertices, and both must meet all three possible neighbours. They form the clique of the theorem.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). We use their [Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4) for the endpoints. The proof extends the [degree-two argument from #3051](https://github.com/1337isnot1337/solved-conjectures/pull/3051). Arbitrary separating pairs in traceable graphs remain outside this result.

Write $`U=V(G)\setminus X`$, $`u=c(U)`$ and $`m=|X|`$. When $`m=1`$ we have the degree-two theorem. For $`m\ge 2`$, the high scores come from varying the orientation inside $`X`$. For a lower target we put all but two vertices of $`X`$ onto a path, then move one more onto the path by changing its incident arcs. This recovers the two exterior lengths from the degree-two proof.

## Orders and missing scores

A set is in general position if each directed geodesic meets it in at most two vertices. The **score** is the largest size of such a set in the given orientation. Such a set induces a transitive orientation, since two consecutive arcs without a forward shortcut give a geodesic. Conversely a transitive set with its entire boundary directed outward is in general position. Thus the maximum score is $`c(G)`$, and restoring a deleted vertex raises capacity by at most one.

Suppose $`t`$ is missing. Making a selected vertex in a maximum set a sink or a source decreases the score by at most one. Indeed no shortest path between two other selected vertices used it, and no path between them can use it after the change. Thus these moves preserve a score above $`t`$. Whenever making a selected vertex in $`B`$ a sink preserves the required orientation constraints, we can [force any prescribed order](BRIDGE.md#using-a-missing-score) on $`B`$ starting with score at least $`t`$. The resulting score is above $`t`$ and the edges between selected vertices in $`B`$ in a maximum set all point forward in that order.

## Scores above the outside capacity

The [comparability theorem](COMPARABILITY.md) settles the case $`c(G)=|V(G)|`$. We may therefore assume $`c(G)<|V(G)|`$. Consider $`u<t<c(G)`$, so $`m\ge2`$ by the bound on capacity growth. Put $`h=c(G)-m`$.

Every maximum transitive set meets $`X`$. Any transitive subset meeting $`X`$ can be enlarged to include all of $`X`$. Keep a single representative and replace it by a linearly ordered clique with identical external arcs. Every two-step path still has a forward shortcut. Thus every transitive subset meeting $`X`$ uses at most $`h`$ vertices outside $`X`$, and $`h\le u`$.

For $`2\le s\le m`$, start with such a maximum transitive set $`T`$ containing $`X`$. Make the external arcs of all vertices of $`X`$ identical inside $`T`$, direct the boundary of $`T`$ outward, and finish the rest arbitrarily. Replace just the orientation of $`X`$ by one of score $`s`$, available by the comparability theorem on a clique. No directed path leaving $`X`$ can return. Indeed a return inside $`T`$ would give a directed cycle after contracting $`X`$ to its representative, and no path can leave $`T`$ and return. Hence every general position set uses at most $`s`$ vertices of $`X`$.

Select $`T\setminus X`$ together with a largest general position set in $`X`$. This is in general position. Between distinct contracted vertices of $`T`$, reachability implies a direct arc, and every arc incident with the representative lifts to each vertex of $`X`$. Thus the resulting score $`g`$ satisfies

```math
h+s\le g\le\max(u,h+s).
```

Taking $`s=t-h`$ gives $`t`$ whenever $`t\ge h+2`$.

The sole remaining possibility is $`t=u+1`$ and $`h=u`$. Now $`U`$ contains an induced three-vertex path. Otherwise it is a union of disjoint cliques, giving $`u=|U|`$ and $`c(G)=|V(G)|`$. Start with $`s=2`$, giving score $`u+2`$. If $`t`$ were missing, force the [order on $`U`$ excluding all maximum transitive subsets](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets). These moves may change arcs between the parts, but they preserve the orientation of $`X`$ and the absence of a return path to $`X`$. A new such path could not pass through a sink. We obtain at most $`u-1`$ selected vertices of $`U`$ and at most two in $`X`$, contradicting a score above $`t`$.

More generally, let $`X`$ be any clique of at least two vertices with identical outside neighbourhoods, allowing any number of common outside neighbours. If $`G[U]`$ has an induced three-vertex path or $`c(G)<|V(G)|`$, this argument gives every score above $`u`$ through $`c(G)`$ without assuming a Hamilton path in $`G`$.

## Putting the clique in the middle

Now consider a missing score $`5\le t\le u`$. The [comparability suffix theorem](COMPARABILITY.md) gives the smaller scores. Assume $`m\ge2`$. Since $`|U|\ge t`$, deleting $`p,q`$ separates $`X`$ from a nonempty set. By the [endpoint theorem](ENDPOINT-CUT.md) neither $`p`$ nor $`q`$ can be an endpoint of any Hamilton path.

We can choose a Hamilton path with both endpoints outside $`X`$. Otherwise read one starting at a vertex of $`X`$, with $`p`$ before $`q`$ after renaming them. Every vertex of $`X`$ must then come before $`p`$. In fact, if the path ever re-entered $`X`$ from outside it, the preceding vertex would be $`p`$ or $`q`$. Reverse the whole prefix strictly before that re-entry. The old initial vertex is adjacent to the re-entry vertex, so this gives a Hamilton path starting at the preceding vertex, which is impossible. Thus $`X`$ is the initial segment before $`p`$. Reverse the prefix strictly before $`q`$. This gives a path with both endpoints outside $`X`$.

In this new order $`X`$ can only occur as a single segment between the attachments. Indeed every internal run of $`X`$ has a distinct attachment at each end. After renaming, write the path as $`L,X,W`$, with $`p`$ last in $`L`$, $`q`$ first in $`W`$. Both sides have at least two vertices. Any order within $`X`$ works.

## Moving one more vertex onto a geodesic

Fix distinct $`x,y\in X`$. Let $`Z=X\setminus\{x,y\}`$ in any order. Take a path $`P`$ in $`G[U]`$ starting at $`p`$, and put $`A=Z,P`$, $`B=U\setminus P`$ and $`H=B\cup\{x,y\}`$. If $`B`$ contains an induced three-vertex path, then **the score $`t=c(H)`$ occurs**.

If $`q\notin B`$, we have $`t=c(B)+2`$. Otherwise write $`d(B,q)`$ for the maximum order of a transitive subset with $`q`$ a sink if present. Then $`t\ge d(B,q)+2`$, by adjoining the edge $`xy`$ with all edges to a selected $`q`$ directed into it. Apply the [ordinary ordering lemma](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) in the first case and the [ordering lemma with a sink](DEGREE-TWO.md#two-facts-about-orders) in the second. Each supplies an order of $`B`$ with forward transitive subsets of size at most $`t-3`$.

Suppose $`t`$ were missing. Direct $`A`$ forward, its chords backward and its boundary into $`H`$. Attain $`t`$ inside $`H`$. Force the chosen order of $`B`$ extended arbitrarily to $`H`$. The path $`A`$ is geodesic. A resulting maximum set has more than $`t`$ vertices, with at most two on $`A`$ and at most $`t-3`$ in $`B`$. Thus it contains $`x,y`$.

Make $`x`$ a source. The path $`A`$ stays geodesic since $`x`$ cannot be internal to a path between its vertices, and no path can leave $`H\setminus\{x\}`$. Force the same order of $`B`$ again, now inside $`H\setminus\{x\}`$. The score stays above $`t`$, and a resulting maximum set $`S`$ again contains $`x,y`$.

Let $`r`$ be the first vertex of $`A`$. Keep $`x\to r`$ and reverse all other arcs from $`x`$ into $`A`$. Now $`x,A`$ is a geodesic with its entire boundary directed outward. We claim that **$`S\setminus\{x\}`$ stays in general position**.

Suppose a new shortest path between retained vertices $`v,w`$ has a third retained vertex inside it. It must use a reversed arc, since every old path between vertices other than $`x`$ survives the change. Write the new path as

```math
v,\ldots,a,x,b,\ldots,w.
```

We have $`a\in A`$ and $`v\in A`$, since no path enters $`A\cup\{x\}`$. Also $`w\notin A`$, since otherwise all three retained vertices would lie in $`A`$. The arc $`a\to y`$ exists both before and after the change, so $`b,w`$ differ from $`y`$. Thus $`w\in B`$.

In fact $`a,b`$ are the two attachments $`p,q`$ in some order. To see this, suppose $`b\in Z`$. Then $`b=r`$, and $`a`$ must be its immediate successor on $`A`$, since any later neighbour of $`x`$ in $`A`$ has a backward chord to $`r`$. From $`r`$ a next step is necessary because $`w\notin A`$. But $`r`$ can only go to $`a`$, to $`y`$, or possibly to $`q`$ outside $`A`$. The first repeats a vertex and the other two give shortcuts directly from $`x`$. This excludes $`b\in Z`$. Hence $`b`$ is an attachment. If $`b`$ belongs to $`A`$, it must be its first vertex, so $`Z`$ is empty. Otherwise every member of $`Z`$ points directly to $`b`$. In either case $`a\notin Z`$, making it the other attachment.

* The prefix from $`v`$ through $`a`$, followed by $`a\to y`$, was shortest in the old orientation. A shorter route to $`y`$ would enter via $`a,b`$ or $`Z`$, since $`x`$ was a source. Via $`a`$ it would shorten the new prefix to $`a`$. Via $`b`$ or $`Z`$ it would shorten the new prefix through $`a,x,b`$, using the direct arcs from $`Z`$ to $`b`$ when $`Z`$ is nonempty.
* The suffix from $`x`$ through $`b`$ to $`w`$ was also shortest in the old orientation. A shorter old route must first exit $`X`$ by $`a`$ or $`b`$. Its tail after that exit survives, shortening the new route from $`a`$ or $`b`$ to $`w`$ respectively.

The first old geodesic excludes any retained vertex strictly after $`v`$ through $`a`$, since $`v,y\in S`$. The second excludes one from $`b`$ up to but excluding $`w`$ since $`x,w\in S`$. This proves the claim.

Thus the score is still at least $`t`$. But forcing the order on $`B`$ again gives a score above $`t`$ and at most $`2+1+(t-3)=t`$, counting at most two vertices on the enlarged path, possibly $`y`$, and the chosen vertices in $`B`$. This proves the asserted score.

## The two exterior lengths

For our missing score $`t`$, use [one below the maximum](BRIDGE.md#one-below-the-maximum) and restrict a largest transitive subset of $`U`$ to the two sides $`L,W`$. This gives

```math
5\le t\le\min(u,c(G)-2),\qquad t\le c(L)+c(W),\qquad |G|\ge t+2.
```

Use any Hamilton order $`L,X,W`$ as above, reading each side from its outer endpoint towards $`p`$ or $`q`$. Every outer clique has length at most $`t-3`$ by the [clique-plus-two construction](CONSECUTIVE-PAIR.md#the-low-scores).

Along any path in $`G[U]`$ starting at $`p`$, remove successive vertices and let $`P`$ denote the prefix removed. As above, put $`B=U\setminus P`$ and $`H=B\cup\{x,y\}`$. At the first step $`c(H)\ge u`$. Indeed, delete $`p,q`$ from a largest transitive subset of $`U`$, and add the disjoint edge $`xy`$. Subsequent steps decrease capacity by at most one. Whenever the capacity reaches $`t`$, the [geodesic extension](#moving-one-more-vertex-onto-a-geodesic) makes $`B`$ a union of disjoint cliques. The graph $`H`$ is now transitively orientable, by making $`q`$ a sink if present and ordering each clique. Thus $`|B|=t-2`$.

If $`q\in B`$, it is isolated there. Indeed, $`B+y=B\cup\{y\}`$ is a terminal set with complement path $`x,Z,P`$. A neighbour $`w`$ of $`q`$ in $`B`$ supplies the induced path $`y,q,w`$ in that terminal set. Deleting $`q`$ leaves cliques with uniform adjacency to $`q`$, so [adding one vertex](DEGREE-TWO.md#orientation-lemmas-for-terminal-sets) would give score $`|B+y|+1=t`$.

If $`W`$ were complete, removing $`L`$ from $`p`$ backwards would leave capacity at most $`|W|+2<t`$. Stopping at capacity $`t`$ would force $`q`$ to be isolated in a set containing $`W`$, impossible as $`|W|\ge2`$. Thus neither side is complete.

For a crossing edge $`ab`$, $`a\in L`$, $`b\in W`$, write $`C,D`$ for the respective strict outer prefixes and $`i=|C|`$, $`j=|D|`$. Call the edge admissible if $`c(C)+c(D)\le t-2`$. Follow the detour path $`P`$ from $`p`$ back to $`a`$, across to $`b`$ and on to $`q`$. After removing $`Z`$ and this entire path the residual capacity is $`2+c(C\cup D)\le t`$. Stop at capacity $`t`$. If $`q`$ remains, the unused detour suffix consists of $`q`$ alone, since $`q`$ is isolated in $`B`$. Thus $`B`$ is $`C\cup D`$ with either zero or one more vertex. Consequently $`C,D`$ are cliques and

```math
i+j\in\{t-2,t-3\}.
```

These conclusions hold for every admissible edge in every such order.

This is exactly the profile in [the minimum crossing proof](DEGREE-TWO.md#excluding-crossing-edges-of-small-exterior-capacity). Minimize $`i+j`$ over admissible crossings and all such orders. There are no edges from $`C`$ to $`D+b`$ or from $`D`$ to $`a`$. At sum $`t-2`$ the terminal set $`(C+a)\cup(D+b)`$ gives $`t`$ by Case 1 there. At sum $`t-3`$ include also the next vertex after $`a`$ towards the middle. Cases 2 and 3 there use only the adjacencies of this next vertex. If it lies in $`L`$, the profile and the same permitted prefix changes apply. If it lies in $`X`$, then $`a=p`$, and it misses both $`C`$ and $`D+b`$. Indeed $`b=q`$ would imply $`|U|=i+j+2=t-1`$, contrary to $`t\le u`$. Thus the same terminal constructions work. All required prefix changes keep $`X`$ between $`p`$ and $`q`$.

No admissible crossing exists. The [remaining two ends proof](DEGREE-TWO.md#the-remaining-two-ends) now applies. Its numerical inputs are $`t\le c(L)+c(W)`$, the bound $`t-3`$ on outer clique lengths and noncompleteness of both sides. Its only use of the intervening vertices is when the next vertex after the first noncomplete prefix belongs to $`X`$. In that case the vertex misses the outer clique and the opposite outer segment, which excludes $`q`$. In every other case the path changes preserve the entire middle block. This again gives $`t`$ and proves the theorem.

## Examples with unbounded minimum degree

Use the [second example from the degree-two proof](DEGREE-TWO.md#an-example-outside-the-separating-pair-positions), replacing its added vertex by an $`m`$-clique $`X`$ joined to the same two vertices $`p,q`$. In detail, take a blowup of a five-cycle with part sizes $`(3r,2r,3r,2r,2r)`$, $`m,r\ge2`$, joining consecutive parts completely. Make parts two, four and five cliques, and choose $`p,q`$ from part two. Join each vertex of $`X`$ to both. The Hamilton order in part labels is

```math
(1,5)^{2r},\ (1,2)^r,\ X,\ (2,3)^r,\ (4,3)^{2r},
```

using $`p,q`$ immediately before and after $`X`$. The minimum degree is at least $`\min(m+1,4r)`$, so it is unbounded when $`m=r\to\infty`$. The graph still contains an induced five-cycle, and its unique separating pair is $`p,q`$, since deleting any two vertices leaves every original part nonempty.

In any Hamilton order there are $`6r`$ independent vertices in parts one and three. Each of the $`6r-1`$ internal gaps between successive such vertices requires a vertex from parts two, four or five. There are only $`6r`$ of these available. If $`X`$ occurs in an internal gap, it needs both $`p,q`$, one on each side, using up the one spare vertex. Both endpoints must then be independent-part vertices. Otherwise $`X`$ occurs at an outer end, using exactly one of $`p,q`$ there. The other attachment lies alone in an internal gap. In both cases neither $`p`$ nor $`q`$ can be a path endpoint, and they cannot be consecutive. In particular the graph has no Hamilton cycle. These examples are outside the degree-two, consecutive and endpoint results.

## Lean verification

[GPTwinFull.lean](GPTwinFull.lean) proves `traceable_ear_spectrum` and `traceable_ear_interval` for every nonempty clique with the stated neighbourhoods. The corollary in [GPTwinSmall.lean](GPTwinSmall.lean) gives `traceable_small_cut_spectrum` and `traceable_small_cut_interval` without requiring the small set to be connected.

The high scores use `twin_upper` and `twin_upper_gap` in [GPTwinUpper.lean](GPTwinUpper.lean). The [geodesic extension](GPTwinGate.lean) uses [the change at a single vertex](GPTwinTransfer.lean). The formal proof now obtains [the two exterior lengths](GPTwinProfile.lean) from the [general separated segment argument](SEPARATED-MIDDLE.md), which keeps only one vertex off the path. [GPTwinCrossTerminal.lean](GPTwinCrossTerminal.lean) and [GPTwinFar.lean](GPTwinFar.lean) complete the two crossing cases using the earlier degree-two constructions.

Clear1nsight used OpenAI Codex for the proof and formalization. The [verification script](INTERVAL.md#lean-verification) checks the entire stated interval, including the endpoints. The example family above is proved separately in the text.
