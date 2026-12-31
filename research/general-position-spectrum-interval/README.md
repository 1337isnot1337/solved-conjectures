# The general position spectrum interval conjecture

**Two traceable parts joined by a complete bipartite cut attain every score from four through the maximum.** Each part must have a Hamilton path. The crossing edges must be exactly all pairs between two nonempty sets of contacts, one in each part. By the [proof](ALL-FOUR.md) and [Lean theorem](GPFour.lean), the only possible gap is score three in a graph that attains score two.

The spectrum is an interval if the cut is a [single bridge](GPSplit.lean), if the graph has a [cut vertex](SINGLETON.md), or if [one part has a Hamilton path ending at a contact](ENDPOINT.md) and each part has at least two contacts. With only one traceable part the [upper range](SPLIT.md) still holds.

**A module with a traceable exterior gives an upper interval.** Write $`c(H)`$ for the largest order of an induced comparability subgraph of $`H`$. Let $`B`$ be a nonempty set whose vertices have identical neighbours outside it. If the exterior has a Hamilton path, every score from $`c(B)+2`$ through $`c(G)`$ occurs. Stars show that this threshold is sharp. If $`B`$ also has a Hamilton path, the whole spectrum is an interval. The [proof](MODULE.md) includes a [seven-vertex example](GPModuleExample.lean) with scores three through seven and no path on six vertices.

**Cycles with independent copies have an exact interval spectrum.** Replace any pairwise nonadjacent positions of a cycle by nonempty independent sets, leaving the two original neighbours of every copy. The [upper endpoint](CYCLE-CLONES.md) is the order for even cycles and one less for odd cycles. For cycles of length at least five, the [lower endpoint](CYCLE-MINIMUM.md) depends on the three largest sizes and the distance between the two largest positions. For $`m\ge5`$ positions, score two occurs exactly when every size is at most two. For $`m=4`$ the graph is $`K_{n-2,2}`$ and the minimum is $`\max(2,\lceil(n-2)/2\rceil)`$. [Alternating doubled positions](CYCLE-CLONES.md#examples-with-unbounded-minimum-path-cover) can require arbitrarily many paths to cover the graph even when score two occurs.

**A path covering all but one vertex suffices for an interval spectrum.** Suppose $`G-z`$ has a Hamilton path. Every integer from $`3`$ through $`c(G)`$ occurs, where $`c(G)`$ is the largest order of an induced comparability subgraph. See the [proof for an arbitrary omitted vertex](ONE-VERTEX.md), [Lean theorems](GPAlmost.lean) and [replay instructions](INTERVAL.md#lean-verification). This is a partial answer to [Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25).

If $`z`$ is a leaf, the spectrum starts at two exactly when $`G`$ itself has a Hamilton path. The [leaf proof](LEAF.md) includes a nontraceable example with spectrum $`[3,9]\cap\mathbb Z`$. A [separate path theorem](PATH-TOUCH.md) gives every score above the capacity of a path's complement when an endpoint touches a noncomplete component there.

The [Hamilton path theorem](HAMILTON.md) gives the exact interval from $`2`$ through $`c(G)`$ for every traceable graph of order at least two. The conjecture for arbitrary graphs remains open.

The [source and sink theorems](SOURCE-FORCE.md) also apply to graphs without a Hamilton path. They describe how to prescribe a source while fixing the exterior, and when a terminal set must attain its capacity.

## Related results and earlier cases

The complete orientation spectrum is an interval for every pseudoforest. This page proves it for forests, and [UNICYCLIC.md](UNICYCLIC.md) adds the unicyclic components. More generally, the spectrum restricted to acyclic orientations is an interval for every distance-hereditary graph, and its upper endpoint agrees with the unrestricted upper endpoint. The lower endpoint can differ for cyclic graphs. We also give an exact formula and linear-time recurrence for the general position number of any oriented tree, as requested in the tree clause of Problem 5.2 of the [same paper](https://arxiv.org/html/2604.15909v1).

The [unicyclic case](UNICYCLIC.md) extends the unrestricted interval result to every pseudoforest by taking sums over components.

The [interval theorem](INTERVAL.md) covers all complete multipartite graphs and joins of an independent set of size $`r\ge2`$ with any graph of order $`s\ge1`$ if the join is traceable or $`r>s+1`$. The [full-spectrum classification](MULTIPARTITE.md) decides exactly which complete multipartite graphs attain every value from two through their order. Both results have [Lean proofs](INTERVAL.md#lean-verification).

Every [traceable bipartite graph](BIPARTITE-TRACEABLE.md) of order $`n\ge2`$ has spectrum $`[2,n]`$. Its [Lean proof](GPBipartite.lean) uses moves at selected vertices, keeping an initial part of the Hamilton path geodesic.

The [comparability theorem](COMPARABILITY.md) gives every score from two through the size of any transitively orientable suffix of a Hamilton path. It gives the full spectrum for traceable comparability graphs. [Traceable graphs with no triangles or five-cycles](ODD-GIRTH.md) also have the full interval. Both cases have Lean proofs. A [terminal five-cycle argument](FIVE-CYCLE.md) gives every score from two through the smaller of five and the maximum in any traceable graph. This last extension has a written proof with finite checks.

For [triangle-free graphs with a Hamilton path](TRIANGLE-FREE.md), let $`k`$ be the minimum number of deletions to make the graph bipartite. [Lean](GPTriangleBand.lean) gives every score from $`2k+6`$ to the maximum $`c(G)`$. A computer-assisted proof gives the scores through $`\min(8,c(G))`$ and the entire interval if $`k\le 2`$, the order is at most fourteen, or $`c(G)\le10`$.

The [full interval for maximum degree at most three](SUBCUBIC.md) holds for every triangle-free graph with a Hamilton path. More generally, a triangle-free terminal segment of maximum degree at most three gives all scores through its own maximum in any graph with a Hamilton path. The finite proof examines suffixes through order twenty.

For a traceable graph $`G`$ of order at least two, write $`c(G)`$ for the largest order of an induced comparability subgraph. The [cut-vertex theorem](CUT-VERTEX.md) and [separating-pair theorem](TWO-CUT.md) give the full interval $`[2,c(G)]`$ whenever deleting one or two vertices disconnects $`G`$.

The [Lean proof](GPTwoCut.lean) permits the two vertices anywhere on a Hamilton path. Its main reductions use the [consecutive case](CONSECUTIVE-PAIR.md), extending the [triangle-free argument](ANTICOMPLETE.md), and the [endpoint case](ENDPOINT-CUT.md), which already gives the result on a Hamilton cycle. A [separated segment](HIGH.md) of the path handles a further case. A [twelve-vertex example](TWO-CUT.md#why-a-separate-argument-is-necessary) rules out all three placements in every Hamilton order.

Several related criteria give the full interval.

- A [vertex of degree two](DEGREE-TWO.md) suffices. The [Lean proof](GPDegreeFull.lean) allows triangles through the vertex. [Shorter proofs](DEGREE-TWO-SHORT.md) cover the triangle-free case and give an upper interval in terms of clique number.
- A [clique in which each vertex has the same two outside neighbours](CLIQUE-EAR.md) gives examples with [unbounded minimum degree](CLIQUE-EAR.md#examples-with-unbounded-minimum-degree). This yields the [small component case](GPTwinSmall.lean).
- A [path](PATH-COMPONENT.md) or [clique](CLIQUE-COMPONENT.md) component after deleting two vertices suffices even if the remainder consists of just that component. This includes [all components of order at most three](CLIQUE-COMPONENT.md#three-vertices).
- The [placement lemma](SEPARATED-MIDDLE.md#placing-the-segment) applies if a path between the two deleted vertices has interior exactly one remaining component $`X`$. The [lower range](GPMiddle.lean) gives every score through $`c(V(G)\setminus X)`$, and with at least one more component the [upper range](GPDualMiddle.lean) completes the interval.
- A [Hamilton path whose endpoints are at distance at least seven](LONG-ENDS.md#distant-endpoints) also gives the full interval. The distance is measured in the original graph.

The [verification script](INTERVAL.md#lean-verification) checks the full interval conclusions, including both endpoints.

Every nonempty finite simple graph attains [one below its maximum](BRIDGE.md#one-below-the-maximum) if and only if some vertex has two distinct neighbours. A [Hamilton path and a bridge](BRIDGE.md) guarantee the full interval. Both conclusions have Lean proofs. A [two-path extension](SEPARATED.md) gives every score from $`3\Delta^3-4\Delta^2+4`$ through the maximum in a traceable graph of maximum degree $`\Delta\ge2`$. It also has a Lean proof.

The [bound on gaps along any path](TRACEABLE.md) also has a Lean proof. In particular, no two consecutive scores inside the range can both be missing in a traceable graph. Two written proofs give [exact spectra for traceable joins](TRACEABLE_JOINS.md) and [exact spectra for a universal vertex over traceable components](UNIVERSAL.md).

## Source forcing

For an acyclic orientation, every directed shortest path is an induced path of the underlying graph: any chord would be oriented forward along the path (a backward chord forms a directed cycle) and would shorten it. In a distance-hereditary graph every induced path is an undirected geodesic, so every directed shortest path in every acyclic orientation is also an undirected geodesic.

Given an acyclic orientation $D$, make any one vertex $v$ a source by orienting all edges incident to it away from it. The result $D'$ remains acyclic. Among vertices different from $v$, any directed geodesic of $D'$ uses no $v$. Its arcs already existed in $D$, and because its length equals the undirected distance, it was a directed geodesic also in $D$. Thus any general-position set in $D$, with $v$ removed if present, is still in general position in $D'$. In particular,
```math
\mathop{\mathrm{gp}}(D')\ \ge\ \mathop{\mathrm{gp}}(D)-1.
```

One can transform any acyclic orientation into any other acyclic orientation $E$ by successively forcing vertices to be sources in **reverse** topological order of $E$. For any edge $u\to w$ of $E$, its desired tail $u$ is forced last among its endpoints, so it ends up pointing the right way. Start with an acyclic orientation of maximum general position number and end with one of minimum number. The sequence can increase by more than one, but decreases by at most one; it must therefore visit every intermediate integer.

The upper endpoint is also the unrestricted maximum. Indeed, Theorem 4.4 of the source characterizes that maximum as the order of a largest induced comparability graph $H$. Orient $H$ transitively, orient its complement acyclically, and direct all edges between the two parts out of $H$. The resulting acyclic orientation keeps $H$ in general position because every directed path with both endpoints in $H$ stays in $H$ and all its geodesics have length at most one. This upper-endpoint argument works for every graph, not just the distance-hereditary case.

Every orientation of a forest is acyclic and every forest is distance-hereditary, so this proves the full conjecture for forests, not just for spiders and caterpillars. The restriction is real in general: a directed four-cycle has general position number two, while no acyclic orientation of the four-cycle does. A non-directed-cycle orientation with general position number two would have exactly two extreme vertices, giving a spanning directed geodesic by the two-extreme lemma in [#874](https://github.com/1337isnot1337/solved-conjectures/issues/874); orienting the remaining chord backward creates the very cycle, and orienting it forward shortens the path.

## Exact formula for an oriented tree

In an oriented tree, every directed path is a geodesic. Order vertices by directed reachability. A set is in general position precisely when its induced reachability poset has no three-element chain (equivalently, it is a union of two antichains). The [Greene–Kleitman chain-partition theorem](https://doi.org/10.1016/0097-3165(76)90077-7) therefore gives
```math
\mathop{\mathrm{gp}}(D)
=\min_{\mathcal C}\sum_{C\in\mathcal C}\min(2,|C|),
```
where the minimum ranges over all partitions of the reachability poset into chains. Chains need not be disjoint as underlying paths; the partition is of their assigned vertices. This is an application of the cited poset theorem, not a new priority claim for that theorem.

The following recurrence evaluates the number directly in linear time without constructing the reachability relation. For a rooted oriented subtree with root $v$, keep the maximum size of a valid set for each state $(s,i,o)$: $s$ indicates whether $v$ is chosen, and $i,o$ are the largest numbers of chosen vertices on directed paths ending and starting at $v$, respectively. Length-zero paths are included. The nine possible states have $`s\in\{0,1\}`$, $`i,o\in\{s,\ldots,2\}`$ and $i+o-s\le2$. Impossible states have value minus infinity.

Start at a root alone with values 0 and 1 for $(0,0,0),(1,1,1)$. Attach child subtrees one at a time. For edge $u\to v$, combine an old parent state $(s,i,o)$ with any child state $(s',i',o')$ by replacing $i$ by $\max(i,s+i')$ and keeping $o$. For edge $v\to u$, keep $i$ and replace $o$ by $\max(o,s+o')$. Add the two state values, discarding the result if $i+o-s>2$, and maximize among all contributors to each new state. The outgoing and incoming extremal paths can concatenate because they are in different branches, unless one is the length-zero path. Any new cross-branch path must pass through $v$ and is therefore covered by this check. Every valid set decomposes into such child and parent states, so the recurrence is exact. The largest value at the full root is the answer, with a constant number of operations per edge.

For the entire tree spectrum, store the set of all nine-entry tables attainable by each partial rooted subtree, rather than minimizing individual entries. Combine each pair of tables with either orientation of the joining edge, and deduplicate. The set of maxima of the final tables is exactly the entire spectrum because the merge is deterministic once the two tables and the edge direction are fixed. There are at most $(n+2)^9$ tables per node or partial subtree and only $n-1$ merge steps, so this is a polynomial-time exact endpoint and spectrum algorithm. No efficiency claim is made for this straightforward polynomial bound on arbitrary large trees.

## Remaining obstacle

In a general graph, making a vertex a source can remove directed shortcuts through it. A longer path avoiding it can become newly shortest, creating a collinear triple not present before. Also, source forcing only reaches acyclic orientations from an acyclic start. Neither issue is bypassed by the proof above.

One more general safe case: if the forced vertex belongs to some maximum general-position set in the old orientation, removing it from that set preserves the rest even on arbitrary graphs. Any old geodesic through that vertex between two other selected vertices would already violate general position. Therefore selected-pair distances remain unchanged after forcing, and any new geodesic on the remaining selected vertices already qualified before. Finding a route to a minimum orientation with enough such safe moves is open.

### Unbounded drop in a chordal graph

The failure of unrestricted source forcing can be arbitrarily large even with both orientations acyclic and the underlying graph chordal. Take a tree of $2m$ two-edge arms around one center $r$, and add a universal vertex $v$. Orient $m$ arms in towards $r$ and $m$ arms out from $r$. Put all vertices of the in-arm side, together with $r$, before $v$, and all vertices of the out-arm side after $v$, directing its incident edges accordingly. The result is acyclic.

The $4m$ vertices on the arms away from the center form a general-position set in this orientation. Within a side, vertices in different arms are unreachable from one another and a single arm has only two selected vertices. From an in-arm vertex to an out-arm vertex the path via $v$ has length two; any potential internal vertex of such a geodesic is $v$ or $r$, neither selected. No path runs in the reverse direction.

Now force $v$ to be a source, leaving the tree orientation intact. Directed distances among tree vertices become exactly their tree distances whenever reachable. A general-position set in the tree has at most $2m$ vertices: if both sides are represented, it uses at most one vertex per arm and omits the center; if only one side is represented it uses at most two per arm, but if the center is present it uses at most one per arm. The bound is attained by taking both vertices on every arm of one side. Thus after the source move the number is at most $2m+1$, a drop of at least $2m-1$. This does not refute the interval conjecture, which allows other orientations to fill gaps.

[Independent regression](check_trees.py) matched the linear-time recurrence and complete attained spectra against exhaustive directed-distance subset enumeration for 245 trees and 14,142 orientations. No Lean proof or external refereeing is claimed for this tree calculation.
