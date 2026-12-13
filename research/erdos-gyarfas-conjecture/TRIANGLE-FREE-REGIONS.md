# Triangle-free regions between triangles

**Written partial result for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026, eg19.** Self-audited. No independent review or formal verification. No resolution or priority claimed.

The [original question, item 3, p. 174](https://revistas.usp.br/resenhasimeusp/en/article/download/74798/78366) asks for a simple cycle of length $`2^k`$, $`k\ge2`$ (a *dyadic* cycle), in every nonempty finite simple graph of minimum degree at least three. Suppose it fails. Minimize order among counterexamples and then size, obtaining $`G`$. Consequently $`G`$ has no square and every edge has a degree-three end, since an edge with both ends of degree at least four could be deleted.

Choose any nonempty family of triangles on degree-three vertices, called marked triangles. They are disjoint, and distinct from any triangle sharing a vertex with another. Indeed a vertex of degree three common to two triangles forces a square. Contract each marked triangle to a *mark*, retaining all exterior edges. Let $`R`$ be the induced graph on all remaining vertices. It is unaltered by these contractions. A *contact* is an incidence of a mark with an edge going to $`R`$. Count two such edges at one mark separately.

## Consequences

The following statements allow arbitrarily large regions and no upper bound on the vertex degrees.

1. If $`R`$ is a pseudoforest (at most one cycle per component), there are **two distinct contacts at distance at most three in the graph induced by the marks**. The distance is between their marks and can be zero. The same holds if some components consist of any number of triangles sharing just one vertex with arbitrary trees attached. Precisely, in each such component deleting the triangle edges leaves a forest with exactly one triangle vertex per tree.
2. If $`R`$ is a union of paths and even cycles, **one mark has at least two contacts**. Allowing odd cycles too, some two contacts are at distance at most one in the marks. If $`R`$ is a matching with isolated vertices allowed, the assumed counterexample is impossible.
3. There is also a version for many cycles. In one round choose any number of vertex-disjoint four-vertex paths in the current remainder, each of whose vertices has degree at most two in that remainder. Remove their vertices from the remainder. If $`j`$ such rounds leave only components allowed in part 1, two contacts are at distance at most $`2j+3`$ in the marks. For this test the contacts and distances are always taken **before** the rounds. In particular one round suffices when removing four internal degree-two vertices from each of a collection of subdivided edges leaves a forest.

More precisely, under part 1 there is a simple cycle after contracting the marked triangles, alternating between $`b\ge1`$ nonempty runs of marks and $`b`$ nonempty paths in $`R`$ (a single vertex is allowed). Its **total** number of marks is strictly less than $`5b`$. The coefficient is two for paths and even cycles, three when arbitrary cycles are also allowed, one for a matching with isolates, and $`5+2j`$ after the rounds in part 3. A short run gives the distance assertions.

## Accounting for a passage

On a tree of ordinary vertices we retain all exterior edges, regarded as distinct *ports*. Vertex degrees include these edges, hence are at least three. Choose a matching of internal edges, contract each into a single vertex, and allow deletion of some other internal edges subject to minimum degree three. A pair $`u,v`$ has degree $`d(u)+d(v)-2`$ before deletions. Degrees can be counted with port multiplicity.

Charge each visited vertex of the new graph one departing edge. The target is **two** physical edges per visit. An ordinary singleton contributes one. A matched pair contributes two when the passage crosses between its ends, one when both incidences are at the same end. Call the difference from two the *deficit*. The deficit of a passage is the sum over its visits. Equivalently, on a tree path in the original vertices the deficit is its number of vertices minus twice its number of traversed matched edges. This also treats two different ports at one vertex.

Every port-to-port path considered after contraction is simple. In a tree, paths between ports lift uniquely. A simple cycle in a graph containing the contracted tree may use several disjoint passages. They lift disjointly because no contracted vertex is repeated.

## Tree lemma

**Any tree admits choices as above with deficit at most five on every remaining port-to-port path, including paths in components separated by the deletions.** When one port is designated as the incoming edge, the paths starting there can additionally be made to have deficit at most two.

Root at the vertex incident to the designated port. In a recursive subtree the edge toward its parent plays this role. A leaf of this rooted tree stays single. Otherwise pair the root $`x`$ with one child $`y`$. Delete each edge from $`x`$ to another child that has children of its own. At $`x,y`$ together at most $`d(x)-2`$ edges are deleted, so at least three remain.

Use the following two rules for the remaining subtrees. These are simultaneous inductions on the number of vertices.

* At every retained child edge outside the pair, apply the incoming-edge assertion recursively. On the $`x`$ side, every unpaired child left attached is a leaf. Hence its contribution is at most one, plus a possible one at the pair itself. From the incoming edge through $`y`$ the pair costs zero and the next subtree costs at most two. A path between branches meeting the pair costs at most $`2+1+2=5`$. Direct ports have branch cost zero.
* At the lower end $`z`$ of a deleted edge, pair $`z`$ with any child, which exists by the deletion rule. The pair can afford the deletion. Make no more deletions incident to that pair. Apply the incoming-edge assertion to every remaining child subtree. Again any passage through the pair costs at most five. There is no incoming path requirement in this separated component.

The rules reach only strictly smaller subtrees. An unrooted tree has a port, since a finite tree has a leaf or just one vertex. This proves the lemma.

## One cycle and bouquets

First let the component have exactly one cycle, of length $`\ell\ge5`$. Regard its vertices as a rim. Call a rim vertex occupied if it has an off-rim tree neighbor. Other exterior incidences can be ports. Apply the incoming-edge tree construction on hanging trees except where an edge is explicitly cut or paired below. The cost from the rim into any ordinary hanging branch is at most two.

Here are the needed local operations.

* Suppose we cut a rim edge at an occupied $`x`$. Pair $`x`$ with one child. Cut also the edges to all its other nonleaf children. With the rim cut there are at most $`d(x)-2`$ deletions at the pair. Use the two tree rules on the child subtrees. The passage from the surviving rim edge to a port costs at most two. Indeed a child left on the $`x`$ side is a leaf, while a turn from $`x`$ to the paired child crosses the pair. Internal paths cost at most five.
* A cut at an unoccupied vertex followed away from the cut by another unoccupied vertex can instead pair those two vertices. They give height at most one from their surviving rim edge, since all off-rim incidences are direct ports.

Use a cut between two occupied vertices if possible. Failing that, if the rim has both kinds of vertices and has consecutive unoccupied vertices, cut where an occupied vertex meets a run of at least two unoccupied vertices. The two operations leave a line of rim vertices between two ends of height at most two. Shorten this line two vertices at a time. Pair the first two vertices $`u,v`$ from one end and cut the edges from $`v`$ to all its nonleaf off-rim children. The old end and the branches at $`u`$ contribute at most two each. Passages from them to the forward rim edge at $`v`$ cross the pair. Branches retained at $`v`$ contribute at most one before the turn. This is a new end of height at most two, and all paths closed off in this step cost at most five. The separated children use the second tree rule. With one vertex left any passage through it costs at most $`2+1+2`$, and with none left the two ends contribute at most four together.

If the rim is entirely unoccupied, match consecutive pairs around it with at most one vertex left over. Cut an edge between consecutive pairs. There is one since $`\ell\ge5`$. Along the remaining rim path only the two end pairs and the possible leftover vertex can contribute. The cost is at most three, or two on an even cycle. On a path with direct ports the same pairing, leaving any leftover at an end, gives cost at most two. For a single vertex or a single edge the cost is at most one.

In the remaining case the two types strictly alternate. Pair consecutive vertices so each pair consists in rim order of an unoccupied and an occupied vertex. Cut one edge between pairs. In any passage using at least two pairs, only the first and last pairs can contribute. If both contribute, the two off-rim incidences must be at the last vertex of one pair and the first vertex of the other in rim order. One of these is unoccupied. Thus the cost is at most five even with the branches. A single pair adds at most one as before.

For a triangle, or several triangles meeting at a vertex $`h`$ with trees attached as in part 1, replace each triangle by a vertex. Designate one primary vertex, attach any ordinary edges at $`h`$ there, and add a virtual link from each other triangle vertex to the primary one. This is the [shared-corner quotient](TRIANGLE-SPARSITY.md#a-quotient-allowing-shared-corners). The virtual links denote no physical edge. Each nonprimary vertex has degree three. If there are $`s`$ triangles and $`d(h)=d`$, the primary degree is $`d-s+1\ge3`$. Apply the incoming-edge construction on all attached trees.

A passage in this central star visits $`v=1,2`$ or $`3`$ triangle vertices. Counting one ordinary departure, we can give it either $`2v`$ or $`2v-1`$ physical edges, whichever is specified by these rules.

* Without a virtual link use the direct edge between different corners, or no edge at equal corners.
* With one virtual link use a two-edge route within the nonprimary triangle to the common vertex. In the primary triangle use the direct edge if necessary.
* With two virtual links use the two-edge route in each nonprimary triangle and stay at the common vertex in between.

Only a passage using the primary triangle can use $`h`$. The rules thus work simultaneously on disjoint passages. The star costs at most one and each of the two attached trees at most two. All treated components now induce forests.

## Rounds and the cycle comparison

For a four-vertex path $`a,b,c,d`$ selected in a round, pair $`a,b`$ and $`c,d`$, and cut $`bc`$. These vertices are removed only from the remainder on which further choices are made. In the actual quotient both pairs stay, each with degree at least three. Their other incidences with earlier rounds or marks are retained.

In reverse order of the rounds, start from the final treated components, and put back the pairs of each round. Each of the two pairs has at most one incidence to any vertices of its own or later rounds, since $`b,c`$ had no other neighbors in that remainder. A pair therefore adds at most a leaf, or two pairs in the same round can be joined to one another with no attachment to the later rounds. The forest property persists. A passage across this forest has at most two visits in the earliest round on it, both at ends of the passage. Removing this layer leaves a path or nothing. Thus each round adds at most two to the bound on deficit.

We verify simplicity and minimum degree of the whole quotient. No matched ordinary edge is on a triangle. This holds even in the preliminary rounds, since a triangle on one of the four vertices would still be present at the first round touching it, and no path of four degree-at-most-two vertices could touch that triangle. The same reasoning leaves every residual triangle intact until the final treatment. The ordinary pairs, singletons and disjoint triangles give no parallel edges. Two links with distinct endpoints on both sides would give a square. When just one end repeats, two links to a pair would put the matched edge on a triangle, while two links to a triangle give a square using its longer arc. These arguments apply also at the individual triangles in a bouquet. Two triangles sharing a high vertex cannot have another link between them by square exclusion. The stars of virtual links are simple. Contracted pairs lose only the explicitly budgeted edges, ordinary singletons lose none, marked triangles have degree three, and the central stars meet the degree bound already checked.

The quotient has smaller order since there is at least one mark. By order minimality it has a simple dyadic cycle, of length $`r`$. This cycle must use a mark by the forest property. Suppose it uses $`t`$ marks. The residual passages have total deficit $`e\ge0`$ under the choices above. Each mark independently contributes two or three, including its departure, by the two paths through different corners of its triangle. Therefore we can lift to all lengths

```math
[2r-e,\,2r-e+t].
```

These are simple cycles. Disjoint visits use disjoint physical vertices, with consecutive identifications at the virtual links as checked above. In particular $`t\lt e`$, or $`2r`$ would be realized. There is a nonempty residual passage, and if there are $`b`$ passages in all, $`e\le(5+2j)b`$ or the sharper bound in part 2. Lifting the residual portion while keeping the marks contracted gives the asserted simple cycle and concludes the comparison.

## Why five occurs already on a tree

The constant five cannot be decreased for the stated local operation, even on cubic trees with ports. Take a center $`o`$ with three identical arms. In an arm take edges $`oa,ab,bc,bd`$, and give $`c,d`$ two leaf children each. Complete the degrees to three with ports. There are 25 vertices. Vertices in a chosen pair can lose just one incident edge between them and a singleton can lose none. No edge to a leaf can be deleted since that leaf could not be paired.

If $`oa`$ is deleted, then $`ab`$ is paired, leaving $`bc,bd`$ intact. Choose an unpaired leaf on each of $`c,d`$. The path between these two leaf ports has five vertices and crosses no matched edge.

If no such deletion occurs, in at least two arms $`oa`$ is unpaired. Each has a port reachable from $`o`$ at cost at least two within that arm. Indeed $`ab`$ cannot be deleted since $`a`$ would have no partner. If $`ab`$ is paired, at least one of $`bc,bd`$ remains, leading to a vertex with an unpaired leaf, for two units there. Otherwise $`a`$ already costs one. At least one link from $`b`$ to a child remains, and that child has an unpaired leaf providing another unit. Join the two paths through $`o`$, which itself costs one. This again gives at least five.

A [standard-library replay](check_triangle_free_regions.py) independently enumerates all 39,744 internal matchings on this example. For every path of excess cost it requires a deletion on that path, branching on permitted deletions with the shared capacity enforced. It finds no choices attaining four and gives a witness attaining five. The tree proof does not depend on computation.

## Scope and overlap

[EvanDashRust, ThreePortExactCompensation](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ThreePortExactCompensation.md) already contracts a matching of bare vertices and compensates same-end passages, including the case of bare maximum degree one. [ExceptionalLobeTriangleSmoothing](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ExceptionalLobeTriangleSmoothing.md) counts ordinary links missed by a matching in the cubic case. The [triangle-expansion problem](https://arxiv.org/abs/1109.5398) has all sites expanded, while [MathLab v2, ``4–5](https://doi.org/10.5281/zenodo.25118064) also allows mixed triangles at high vertices. The arguments here use deletions paid for by the contracted pairs to keep the cost of an entire tree passage bounded, even at unrestricted degrees.

The comparison does not exclude short runs of marks, dense residual components, or graphs without all-cubic triangles. The sharpness example concerns this particular operation on port trees only. It gives no counterexample to Erdős–Gyárfás.
