# Full spectra for traceable graphs with a degree-two vertex

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton path and a vertex of degree two. Its spectrum of general position numbers over all orientations is exactly $`[2,c(G)]\cap\mathbb Z`$, where $`c(S)`$ is the largest order of a transitively orientable induced subgraph of $`G[S]`$ and $`c(G)=c(V(G))`$.

The theorem allows triangles, including one through the degree-two vertex. The [examples below](#an-example-outside-the-separating-pair-positions) have no Hamilton cycle. In every Hamilton path their unique separating pair consists of two nonconsecutive internal vertices. The [proof in Lean](GPDegreeFull.lean) covers the entire interval.

The [clique extension](CLIQUE-EAR.md) replaces the degree-two vertex by an arbitrary nonempty clique, each of whose vertices has the same two outside neighbours.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). We use their [Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4) for the maximum and the Hamilton path orientation. The case of an arbitrary separating pair in a traceable graph remains outside this argument.

The main step is to follow a path from one neighbour of the degree-two vertex until the vertices left over have capacity equal to a prescribed score. A missing score would force a particularly simple structure on those vertices. We first establish the ordering and orientation facts used to analyze that structure. [Shorter proofs](DEGREE-TWO-SHORT.md) are available for an upper interval in terms of the clique number and for the triangle-free case.

## Two facts about orders

Throughout, a union of disjoint cliques means that there are no edges between the cliques. A set is in general position if each directed geodesic meets it in at most two vertices. The **score** is the largest size of such a set. Every general position set induces a transitive orientation, since a two-edge directed path lacking a forward shortcut is geodesic. Conversely a transitive set with all its boundary edges pointing outward is in general position. Thus $`c(G)`$ is the maximum score. Capacity increases by at most one when adding a vertex. Restricting a transitive orientation to each side of a partition gives $`c(C\cup D)\le c(C)+c(D)`$.

We use the [missing-score argument](BRIDGE.md#using-a-missing-score). Suppose all boundary edges point into a set $`H`$ and some orientation of this cut scores at least $`t`$. If $`t`$ is missing, for any order of $`H`$ we can find an orientation of the same cut with score above $`t`$ and a maximum set whose selected edges in $`H`$ all point forward. Indeed, making a selected vertex a sink drops the score by at most one, so it preserves the strict threshold. Maximizing a weight in which forward edges of earlier rank dominate those of later rank forces the desired order. The bound on the drop also holds for making a selected vertex a source, by reversing all arcs.

For $`q\in B`$ write $`d(B,q)`$ for the largest size of a subset of $`B`$ admitting a transitive orientation with $`q`$ a sink if present. A subset is forward transitive in an order if directing its edges forward gives a transitive orientation.

**Ordering lemma.** If $`B`$ contains an induced three-vertex path, there is an order of $`B`$ in which every forward transitive subset has size at most $`d(B,q)-1`$.

To see this, partition $`B-\{q\}`$ into the neighbours $`X`$ of $`q`$ and the non-neighbours $`Y`$. If an edge joins $`X`$ and $`Y`$, the [prescribed-first proof](CONSECUTIVE-PAIR.md#an-ordering-lemma-with-a-prescribed-first-vertex) works directly. In the case of an induced three-vertex path in $`X`$, use the first construction there. Otherwise $`X`$ is a union of disjoint cliques, and the crossing edge supplies the required $`w\in Y`$. Neither construction needs connectedness once the crossing is given.

If no such edge exists, we can make $`q`$ a sink on any transitive subset containing it. Every arc entering a neighbour of $`q`$ from a vertex other than $`q`$ starts at another neighbour. Thus $`d(B,q)=c(B)`$, and the [ordinary ordering lemma](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) suffices.

More precisely, requiring $`q`$ to be first works exactly when there is a crossing edge or an induced three-vertex path in $`B-\{q\}`$. With no crossing edge but such a path, put $`q`$ first and use the ordinary ordering lemma on the remainder. We have $`d(B,q)=1+c(B-\{q\})`$ by the same sink construction. When both conditions fail, the remainder is a union of disjoint cliques, each wholly adjacent or wholly nonadjacent to $`q`$. Every order starting with $`q`$ then makes the entire set transitive.

## Moving a degree-two vertex onto a geodesic

Let $`N(x)=\{p,q\}`$. Suppose $`A`$ supports a spanning path starting at $`p`$, with $`x,q\notin A`$. Write $`H=V(G)\setminus A`$ and $`B=H-\{x\}`$. If $`B`$ contains an induced three-vertex path, then **the score $`t=c(H)`$ occurs**.

Indeed $`t\ge 1+d(B,q)`$. Adjoin $`x`$ as a source to a transitive set attaining $`d(B,q)`$. Its only possible neighbour in that set is $`q`$, a sink if present. Choose the order of $`B`$ from the ordering lemma, so that its forward transitive subsets have size at most $`t-2`$.

Orient the path on $`A`$ forward with its chords backward, and direct the boundary into $`H`$. The path is geodesic, and a set of size $`t`$ in general position in $`H`$ remains in general position. Suppose $`t`$ were missing. Extend the chosen order arbitrarily to $`H`$ and force the order by the missing-score argument. At most two vertices of $`A`$ and at most $`t-2`$ vertices of $`B`$ can be selected in the resulting maximum set. Since the score is above $`t`$, this set contains $`x`$.

Make $`x`$ a source, retaining score at least $`t`$. The only edge from $`x`$ into $`A`$ now points to its first vertex $`p`$, so the path $`x,A`$ is geodesic. The entire boundary points into $`B`$. Force the order of $`B`$ again. A score above $`t`$ would now be at most $`2+(t-2)=t`$, a contradiction.

## Orientation lemmas for terminal sets

Call $`H`$ a **terminal set** if its complement has a spanning path or is empty. In the cut orientation direct this path forward with chords backward, and direct the boundary into $`H`$. At most two vertices off $`H`$ can be selected. In particular, the union of an initial and a disjoint final segment of a Hamilton path is terminal, since the intervening vertices form a path.

Suppose $`H`$ admits a transitive orientation. This gives a cut orientation of score at least $`|H|`$. If $`|H|`$ is missing, impose any order on $`H`$ by the [missing-score argument](BRIDGE.md#using-a-missing-score). A maximum set in the resulting orientation omits at most one vertex of $`H`$. Thus **an order directing induced three-vertex paths with empty common intersection suffices to attain $`|H|`$**. Each such path needs an omission, as its three vertices cannot all be selected with both edges pointing forward.

Similarly, if $`H`$ contains an induced three-vertex path and a cut orientation scores at least $`|H|+1`$, then the score $`|H|+1`$ occurs. Missing it would force all of $`H`$ to be selected, impossible after imposing the order of that path.

**Adding one vertex.** Suppose $`H`$ contains an induced three-vertex path, its complement is nonempty, and deleting $`v\in H`$ leaves disjoint cliques, each wholly adjacent or wholly nonadjacent to $`v`$. Then $`|H|+1`$ occurs.

Use the [first-entry argument](COMPARABILITY.md). If $`v`$ has a neighbour outside $`H`$, choose one as $`z`$ and make $`v`$ a sink within $`H`$. Otherwise choose any $`z`$ outside and make $`v`$ a source within $`H`$. For $`u\in H`$, let $`f(u)`$ be the shortest distance from $`z`$ to $`u`$ first entering $`H`$ at $`u`$, or infinity if no such path exists. In the two cases $`f(v)`$ is respectively one or infinity. Order each clique by nonincreasing $`f`$. This gives a transitive orientation with $`f`$ nonincreasing along every arc inside $`H`$. Any path from $`z`$ to $`u`$ that enters at $`w\ne u`$ has length at least $`f(w)+1>f(u)`$. Thus $`H\cup\{z\}`$ is in general position and the preceding paragraph applies.

**Several cliques.** Suppose deleting $`v`$ from $`H`$ leaves disjoint cliques. One of them, $`C`$, contains a neighbour $`u`$ and a non-neighbour $`c`$ of $`v`$. Another contains a neighbour $`w`$ of $`v`$. Then $`|H|`$ occurs.

Extend the [two-clique proof](GPTwoCliques.lean). Make $`v`$ a sink and linearly order each clique with neighbours of $`v`$ first. The orientation on $`H`$ is transitive. Suppose $`|H|`$ is missing. Every maximum set omits at most one vertex of $`H`$, also after making a selected vertex of $`H`$ a sink, since this drops the score by at most one.

If $`u`$ is selected, make it a sink. The directed path $`w,v,u`$ needs an omission, so $`c`$ must now be selected. Make $`c`$ a sink. Now $`w,v,u,c`$ is geodesic, since every route from $`w`$ to $`C`$ uses $`v`$, which misses $`c`$, and no path leaves $`H`$. This needs two omissions.

Consequently all neighbours of $`v`$ in $`C`$ were omitted from the original maximum set. Hence $`u`$ is unique and $`v`$ was selected. Reverse only $`u\to v`$. The same geodesic $`w,v,u,c`$ now bounds the score by $`|H|`$. For equality, the old set has size $`|H|+1`$ since it omits $`u`$ and uses at most two vertices outside $`H`$. Removing $`v`$ leaves a set in general position in the new orientation. A new geodesic violating this must use $`v\to u`$, since the old sink $`v`$ could not occur in a shorter old path between retained vertices. From $`u`$ the path goes directly to its endpoint in $`C`$, so any internal retained vertex occurs before $`v`$. The prefix ending at $`v`$ was shortest in the old orientation. Any shorter route using $`u\to v`$ would reach $`u`$ earlier, and any other shorter route would still exist. This contradicts old general position.

**Connected terminal sets.** Let $`H`$ be connected, transitively orientable and of order at least five. If $`H`$ has no universal vertex and deleting any one vertex leaves a noncomplete graph, then $`|H|`$ occurs. Indeed, if the induced three-vertex paths have no common vertex, the [ordering lemma](COMPARABILITY.md#ordering-induced-three-vertex-paths) gives an order directing such paths with empty common intersection. Otherwise deleting a common vertex $`v`$ leaves disjoint cliques. There are at least two, and connectivity makes $`v`$ meet each. Since $`v`$ is not universal, the several-clique argument applies.

## What a missing score forces

Every pair of vertices is in general position. The [comparability suffix theorem](COMPARABILITY.md) gives all scores through the smaller of four and the order $`n`$. The maximum occurs, so suppose a target $`5\le t<c(G)`$ is missing.

We can assume the degree-two vertex $`x`$ is internal to the Hamilton path. If it is an endpoint, read the path from there. For the order $`x,p,M,q,F`$ start with the reverse of $`M`$, then continue with $`p,x,q,F`$. This also works for empty $`M`$. Write the resulting path as $`L,x,W`$, with $`p`$ last in $`L`$ and $`q`$ first in $`W`$. Read each side from its outer endpoint towards $`x`$, with ranks starting at zero.

Write $`C+a=C\cup\{a\}`$ and $`C-v=C\setminus\{v\}`$. A clique $`C`$ with two extra vertices $`y,a`$ admits a transitive orientation with $`a`$ a sink. In the [six-block construction](GPPairClique.lean), take the common neighbours in $`C`$, then $`y`$, neighbours of $`a`$ alone, $`a`$, neighbours of neither, and neighbours of $`y`$ alone. Order within each block arbitrarily and direct all edges forward. The clique vertices preceding $`y`$ see both extra vertices, and those reached directly from $`y`$ are all in the last block. The neighbours of $`a`$ in $`C`$ form an initial segment of $`C`$. Thus every directed two-step path has a forward shortcut. In particular, **each outer clique has length at most $`t-3`$**, since a clique of order $`t-2`$ at either end with the next two vertices would give $`t`$ by the suffix theorem.

Take a nonempty initial segment $`A`$ of a path starting at $`p`$ that avoids $`x,q`$, and suppose $`c(V(G)\setminus A)=t`$. Write $`B=V(G)\setminus(A\cup\{x\})`$. By the [degree-two argument](#moving-a-degree-two-vertex-onto-a-geodesic), $`B`$ contains no induced three-vertex path. Thus it consists of disjoint cliques. The set $`B+x`$ is transitively orientable, since we can order each clique and make $`q`$ a sink. In particular $`|B|=t-1`$.

**One further step.** Suppose the last vertex of $`A`$ sees some $`v\in B-\{q\}`$ and $`q`$ still has a neighbour $`w`$ in $`B-\{v\}`$. Append $`v`$ to the path on $`A`$. Then $`H=(B-\{v\})+x`$ is terminal, has order $`t-1`$ and contains the induced path $`x,q,w`$. Deleting $`q`$ from $`H`$ leaves disjoint cliques, each wholly adjacent or wholly nonadjacent to $`q`$. The adding-one-vertex argument gives $`t`$, a contradiction.

If an entire side, say $`W`$, is complete, remove $`L`$ starting at $`p`$ in reverse order. The final capacity is at most $`|W|+1\le t-2`$. Each step lowers capacity by at most one, so stop at $`t`$. The resulting $`B`$ consists of $`W`$ and the unused initial segment of $`L`$, both cliques. Each has at least two vertices since $`|B|=t-1`$ and each outer clique has order at most $`t-3`$. We can take one further step along $`L`$ and $`q`$ retains a neighbour in $`W`$, a contradiction. Hence both sides are noncomplete.

## Excluding crossing edges of small exterior capacity

For $`a\in L`$ and $`b\in W`$ let $`C,D`$ be their respective strict outer prefixes. Call the edge $`ab`$ **admissible** if

```math
c(C)+c(D)+2\le t.
```

In particular an edge whose two ranks sum to at most $`t-2`$ is admissible. For any admissible edge follow the [detour](GPDegreeDetour.lean) from $`p`$ back to $`a`$, across to $`b`$ and on to $`q`$. Removing it from the start up to but excluding $`q`$ leaves capacity at most $`c(C)+c(D)+2\le t`$. Stop when the capacity first reaches $`t`$.

The resulting $`B`$ consists of $`C,D`$ and the unused suffix of the detour ending at $`q`$. Each nonempty segment is connected, hence a clique. The unused suffix has one or two vertices. With at least three we could take one further step and leave $`q`$ a neighbour. Thus $`C,D`$ are cliques of orders $`i,j`$ satisfying

```math
i+j=t-2\quad\text{or}\quad i+j=t-3.
```

These conclusions apply to **every admissible edge in every such Hamilton order**. If any exist, minimize $`i+j`$ over all of them. There are no edges from $`C`$ to $`D+b`$ or from $`D`$ to $`a`$, since each would be admissible with a smaller rank sum.

**Case 1.** Suppose $`i+j=t-2`$. Both orders are positive by the outer clique bound. Take $`H=(C+a)\cup(D+b)`$, of size $`t`$ with only the bridge $`ab`$ between the two pieces. It is terminal and connected. Make $`a`$ a source and $`b`$ a sink within $`H`$, ordering $`C`$ with neighbours of $`a`$ last and $`D`$ with neighbours of $`b`$ first. This is transitive. No vertex is universal. For $`c_0\in C`$ and $`d_0\in D`$ the disjoint pairs $`a,d_0`$ and $`b,c_0`$ are nonedges, so deleting one vertex cannot leave a clique. The connected terminal criterion gives $`t`$.

In the next two cases $`i+j=t-3`$. Write $`y`$ for the next vertex after $`a`$ towards $`x`$, possibly $`x`$ itself. Take $`H=(C+a+y)\cup(D+b)`$ of size $`t`$. The path segments and $`ab`$ make $`H`$ connected.

**Case 2.** Suppose $`C+a`$ is noncomplete, reversing the path first if only $`D+b`$ is noncomplete. There is no edge from $`y`$ to $`D+b`$. Indeed, if $`y\in L`$ then any such edge would be admissible since $`c(C+a)\le i+1`$ and its other strict prefix has order at most $`j`$. But $`C+a`$ would then have to be a clique. If $`y=x`$, only $`q`$ could be adjacent across, and $`q\notin D+b`$ since otherwise $`a=p,b=q`$ would give $`n=i+j+3=t`$.

Orient $`C+a+y`$ transitively with $`a`$ a source by reversing the six-block construction. Orient $`D+b`$ transitively with $`b`$ a sink. The arc $`a\to b`$ combines these transitively. No vertex is universal, since $`a`$ misses a member of $`C`$ and $`ab`$ is the only crossing. For $`j>0`$ the two disjoint nonedges from Case 1 still work. For $`j=0`$, the only neighbour of $`b`$ in $`H`$ is $`a`$, and deleting $`b`$ leaves the noncomplete $`C+a`$ inside the remainder. Again the connected terminal criterion gives $`t`$.

**Case 3.** Suppose $`C+a`$ and $`D+b`$ are complete. Both $`i,j`$ are positive by the outer clique bound. Now $`y`$ has no neighbour in $`C`$. Otherwise begin at $`a`$, traverse $`C`$ ending at that neighbour, then continue with $`y`$ and the remaining path. This preserves $`p,x,q`$, since $`y`$ cannot be $`x`$ in this case. The same edge $`ab`$ would now have smaller rank sum.

The edges from $`y`$ to $`D+b`$ may be arbitrary. Make $`a`$ a source, $`b`$ a sink, and direct every edge from $`D`$ to $`y`$. Linearly order $`D`$ with neighbours of $`y`$ first, and $`C`$ in any linear order. This is transitive. A two-step path through $`y`$ can only go to $`b`$ from $`a`$ or $`D`$, all adjacent to $`b`$. No vertex is universal and the two disjoint nonedges still work. Thus $`t`$ occurs, excluding the last case.

## The remaining two ends

We have proved that no admissible edge exists in any of the Hamilton orders under consideration. Let $`\ell,w`$ be the lengths of the longest outer cliques on the two sides of one such order.

If $`\ell+w+2\le t`$, split the target between the two ends. Each side has capacity at least the order of its first noncomplete prefix, respectively $`\ell+1,w+1`$, since a clique plus one vertex admits a transitive orientation. Also $`t\le c(L)+c(W)`$ because $`c(G)\le1+c(L)+c(W)`$. Write $`t=i+j`$ with $`\ell+1\le i\le c(L)`$ and $`w+1\le j\le c(W)`$. The shortest prefixes reaching capacities $`i,j`$ are anticomplete. An edge between them would have preceding capacities summing to at most $`t-2`$. Both prefixes contain an induced three-vertex path, so the [anticomplete ends argument](ANTICOMPLETE.md#splitting-the-target-between-the-ends) gives $`t`$.

Otherwise let $`C`$ be the initial clique of order $`\ell`$, followed by $`a,y`$ towards $`x`$. Here $`a\in L`$ since $`L`$ is noncomplete, and $`y`$ may be $`x`$. Take the outer clique $`D`$ of $`W`$ of size $`t-\ell-2`$, which lies between one and $`w`$. It excludes $`q`$ since $`W`$ is noncomplete. There is no edge between $`C+a+y`$ and $`D`$ by the rank sum bound, also when $`y=x`$ since its only neighbour in $`W`$ is $`q`$. Put $`N=N(a)\cap C`$, a nonempty proper subset of $`C`$.

* If $`N=\{v\}`$, take $`H=(C+a)\cup D`$, of order $`t-1`$. The vertices $`a,v`$ and any member of $`C-v`$ induce a path. Deleting $`v`$ leaves cliques, each fully adjacent or nonadjacent to $`v`$. The adding-one-vertex argument gives $`t`$.
* If $`y`$ has no neighbour in $`C`$, take $`H=(C+a+y)\cup D`$ of size $`t`$. Apply the several-clique result with $`v=a`$, the partially adjacent clique $`C`$ and the neighbour $`y`$ in another component of $`H-a`$.
* Otherwise $`|N|\ge2`$. Fix $`z\in C\setminus N`$. If $`y`$ has a neighbour $`h\in C`$ distinct from $`z`$, choose $`u\in N`$ distinct from $`h`$. Begin the path with $`a,u,z`$, traverse the rest of $`C`$ ending at $`h`$, then continue with $`y`$. This preserves the two steps at $`x`$, since $`y`$ cannot be $`x`$. The initial clique now has length two and $`z`$ has a unique neighbour in it. On this new path either the capacity split works or the first bullet applies.
* It remains that $`y`$ sees exactly $`z`$ in $`C`$. Choose distinct $`u,v\in N`$. In $`H=(C+a+y)\cup D`$ of size $`t`$, a transitive orientation exists by the six-block construction and the separate clique $`D`$. In the order $`y,a,v,z,u`$ the induced paths $`y,a,v`$ and $`y,z,u`$ and $`a,v,z`$ all point forward. Their common intersection is empty. Append all remaining vertices in any order. The two required omissions give $`t`$.

This contradiction proves the theorem.

## An example outside the separating-pair positions

For $`r\ge2`$ replace a five-cycle by independent parts of sizes $`(3r,2r,3r,2r,2r)`$, joining consecutive parts completely. Add $`x`$ adjacent to two vertices $`p,q`$ in part two. A Hamilton path uses the following part labels, taking distinct vertices and placing $`p,q`$ immediately before and after $`x`$.

```math
(1,5)^{2r},\ (1,2)^r,\ x,\ (2,3)^r,\ (4,3)^{2r}.
```

Parts one and three together with $`x`$ are independent and contain $`6r+1`$ of the $`12r+1`$ vertices. Every Hamilton path must alternate between this set and the remaining vertices, with both endpoints in the independent set. The unique separating pair is $`p,q`$, since deleting any two vertices leaves all five parts nonempty and at least one edge from $`x`$ to the rest whenever it survives and the pair is different. Thus neither separator can be an endpoint, and they cannot be consecutive.

The graph is triangle-free. To make it bipartite one must delete an entire part, since retaining each part leaves a five-cycle. Deleting part four suffices, with $`x`$ still adjacent only to vertices in the same bipartition class. Hence $`c(G)=10r+1`$. The maximum degree grows at least as fast as $`6r`$.

There is also a family with triangles. In the same construction add all edges within each of parts two, four and five. The independent set and the Hamilton path survive. Deleting $`p,q`$ still isolates $`x`$, and adding edges cannot create other separating pairs. Thus the restrictions on every Hamilton path still hold. Now $`x,p,q`$ form a triangle and parts four and five together form a clique of order $`4r`$. For $`k\ge4r`$ the [shorter upper interval](DEGREE-TWO-SHORT.md) is empty, since $`3k+2>12r+1`$. Taking one vertex in each part still induces a five-cycle, so the entire graph does not admit a transitive orientation.

## Lean verification

Clear1nsight used OpenAI Codex for the proof and formalization. The [combined replay](INTERVAL.md#lean-verification) checks both directions of `traceable_degree_two_spectrum` and the interval form `traceable_degree_two_interval` in [GPDegreeFull.lean](GPDegreeFull.lean).

* [GPPairOrder.lean](GPPairOrder.lean) proves the ordering lemmas. [GPDegreeGate.lean](GPDegreeGate.lean) moves the degree-two vertex onto a geodesic.
* [GPClusterEntry.lean](GPClusterEntry.lean) and [GPTwoCliques.lean](GPTwoCliques.lean) handle the disjoint cliques. [GPConnectedTerminal.lean](GPConnectedTerminal.lean) proves the connected terminal criterion.
* [GPDegreeProfile.lean](GPDegreeProfile.lean) bounds the two exterior lengths. [GPCrossBase.lean](GPCrossBase.lean) and [GPCrossTerminal.lean](GPCrossTerminal.lean) exclude the minimum crossing, using [GPTransitiveJoins.lean](GPTransitiveJoins.lean).
* [GPDegreeOuter.lean](GPDegreeOuter.lean) and [GPDegreeFar.lean](GPDegreeFar.lean) finish the remaining cases with the [prefix reorderings](GPFrontRotation.lean).

The proof uses no enumeration. Both example families are written constructions.
