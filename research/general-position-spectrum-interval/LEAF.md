# A leaf attached to a graph with a Hamilton path

Write $`c(H)`$ for the maximum order of a subset of $`H`$ whose induced graph admits a transitive orientation. The score of an orientation is the largest size of a vertex set meeting each shortest directed path in at most two vertices.

**Theorem.** Let $`z`$ be a leaf of a finite simple graph $`G`$ such that $`A=G-z`$ has a Hamilton path. Every integer $`3\le t\le c(G)`$ occurs as an orientation score. Score two occurs exactly when $`G`$ has a Hamilton path. In particular the spectrum is an interval.

The proof uses the traceable theorem and the pivot-components lemma from [the Hamilton path proof](HAMILTON.md). All other steps are given below. In a missing-score argument, call an orientation high if its score is at least $`t`$, so in fact at least $`t+1`$. Write “selected” for vertices in a maximum general position set in the current orientation.

## A clique at the end of the path

Assume for now that $`z`$ has at least one neighbour in $`A`$, with no degree condition. If $`G`$ has a Hamilton path use the traceable theorem. Otherwise $`z`$ misses both endpoints of every Hamilton path of $`A`$. Suppose $`3\le t\le c(G)`$ is missing, so $`c(G)\ge t+1`$.

**End clique.** For every Hamilton order of $`A`$, its last $`t-2`$ vertices form a clique $`X`$ anticomplete to $`z`$.

Start with $`\{z\}`$ and insert the vertices of $`A`$ in reverse path order until the capacity first reaches $`t`$. Adding a vertex increases capacity by at most one. Write $`J`$ for the set just before that step and $`e`$ for the vertex then added. Thus $`c(J)=t-1`$ and $`c(J+e)=t`$. The vertices of $`J-z`$ form a nonempty suffix. It contains a neighbour of $`e`$. If $`J`$ contains an induced three-vertex path, apply `pivot_components` with exterior the complementary path starting at $`e`$. The neighbours of $`e`$ in $`J`$ are a union of complete components of $`J`$. As $`J-z`$ is connected and meets this union, it lies in one complete component. There can be no induced three-vertex path elsewhere since only $`z`$ remains. This contradiction proves $`J`$ is a disjoint union of cliques, hence $`|J|=t-1`$. Since $`z`$ misses the last path vertex, $`X=J-z`$ has the required properties.

Fix this Hamilton order. Write $`P=(p_0,\ldots,p_m=e)`$ for the path before $`X`$, and choose $`x\in X`$ adjacent to $`e`$. Let $`Y=X-x`$. Let $`Q`$ be $`P`$ followed by $`x`$. Use the orientation of either path directing it forward and all chords backward. It is geodesic with a uniformly directed boundary. All neighbours of $`z`$ lie on $`P`$ and none is $`p_0`$.

**Full selection.** With the path orientation of $`P`$ fixed and all boundary edges pointing into $`X+z`$, high orientations exist. Moreover every prescribed transitive order on $`X`$ gives a high orientation. Both statements hold also when every boundary edge points into $`P`$.

Indeed, fix any vertex $`a`$ of $`P`$. With boundary pointing outwards from $`P`$, order $`X`$ by nonincreasing first-entry distance from $`a`$, allowing infinity, and direct edges forward. Paths from $`a`$ to $`y\in X`$ entering $`X`$ at another point are longer than a direct entry to $`y`$. Thus $`a,X,z`$ together are in general position, giving score at least $`t`$. Reverse all arcs of the analogous construction for the reversed path orientation to obtain existence with the other cut direction.

Every high orientation of either cut has score exactly $`t+1`$, with $`X+z`$ and two path vertices selected, by the geodesic bound on $`P`$. For the outward cut, making any selected vertex in $`X`$ a sink preserves high score. Shortest paths between the other selected vertices avoided it and survive, while a path between them after the change avoids the sink and already existed. Thus at least $`t`$ vertices remain in general position. The inward cut permits the reversed move, making a selected vertex a source. Since every vertex of $`X`$ is selected again, repeating the move realizes every prescribed transitive order of $`X`$.

In particular each $`y\in Y`$ has a neighbour in $`P`$. Otherwise make $`y`$ the last vertex of $`X`$ in the outward cut. Every path vertex reaches $`y`$ via $`e,x`$, but every route from a path vertex to $`y`$ must enter $`X`$ at another selected vertex. This contradicts full selection.

## Two opposite cuts

Let $`q`$ and $`r`$ be the first and last indices of neighbours of $`z`$ on $`P`$. We still allow several neighbours.

Orient $`Q`$ as a geodesic and its boundary into $`Y+z`$. Order $`Y`$ by nonincreasing first-entry distance from $`p_0`$. Consider the $`t`$ vertices $`Y,z,p_0,x`$.

The upper bound on the score is $`|Y|+1+2=t`$ because $`Q`$ is geodesic. Shortest paths from $`x`$ to $`Y`$ are direct, and no shortest path from $`p_0`$ to $`Y`$ goes through another vertex of $`Y`$ by the order. Nor can it use $`x`$, since each vertex of $`Y`$ has a neighbour on $`P`$. Similarly a shortest path from $`p_0`$ to $`z`$ avoids $`x`$. The blocks $`Y`$ and $`z`$ are anticomplete and neither can be left. Thus the only possible violation is a shortest path from $`x`$ through $`p_0`$ to $`z`$. There must be such a violation since $`t`$ is missing. This path has length at least $`q+2`$. In particular $`x`$ has no edge to any $`p_j`$ with $`1\le j\le q`$ and $`j\lt m`$, as the backward chord followed by the forward path to $`p_q`$ and the edge to $`z`$ would be shorter.

For the opposite cut return to $`P`$ pointing forward and its boundary pointing into $`P`$. Use full selection with $`x`$ last in the transitive order of $`X`$, so every vertex of $`Y`$ points to $`x`$. Let $`S`$ be a maximum set. Reverse just $`x\to e`$, so $`Q`$ becomes geodesic with boundary from $`Y+z`$ into $`Q`$. The score is now at most $`t`$. Since $`t`$ is missing, $`S-x`$, of size $`t`$, must fail general position.

A violating geodesic between retained vertices must use $`e\to x`$. Otherwise it would be an old shortest path since the old shortest paths between these vertices avoided the selected vertex $`x`$ and survived. This violating geodesic cannot start in $`Y`$, whose vertices already point to $`x`$. It cannot start in $`Q`$, which it cannot leave and which contains only two retained vertices. Thus it starts at $`z`$, reaches $`e`$, proceeds to $`x`$ and then has another step, since $`x`$ is omitted. Its prefix through $`e`$ must be $`z,p_r,p_{r+1},\ldots,p_m=e`$ since no arc in $`Q`$ advances more than one rank. The next step after $`x`$ goes to some $`p_j`$ with $`j\lt r`$ since a shortest path cannot repeat a vertex. We have shown that $`x`$ is adjacent to $`p_0`$ or to a vertex strictly between $`p_q`$ and $`p_r`$.

## The cycle case for a leaf

For a leaf $`q=r`$, so $`xp_0`$ is an edge. Then $`Q`$ closes to a cycle $`C`$ spanning $`A-Y`$. If $`Y`$ is empty, start a Hamilton path at $`z`$, enter $`C`$ at its neighbour and traverse $`C`$, a contradiction. When $`Y`$ is nonempty each vertex of $`C`$ touching $`Y`$ sees the whole clique $`Y`$ and misses $`z`$. Indeed traverse $`C`$ ending at that vertex and continue through $`Y`$. The last $`t-2=|Y|+1`$ vertices of this Hamilton path of $`A`$ form a clique anticomplete to $`z`$, as proved above. Also, neither neighbour on $`C`$ of the contact with $`z`$ can touch $`Y`$. Otherwise start at $`z`$, enter at this contact, traverse $`C`$ finishing at that neighbour and continue through $`Y`$. The clique $`Y`$ has at least two distinct contacts with $`C`$, namely $`x`$ and a vertex of $`P`$ by full selection.

Write $`c`$ for the neighbour of $`z`$, fix a direction around $`C`$, and let $`a`$ be the vertex preceding $`c`$ and $`b`$ the vertex preceding $`a`$. Orient the path from $`z`$ into $`c`$ and around $`C`$ ending at $`b`$ as a geodesic. Direct its boundary into $`Y+a`$, ordering $`Y`$ transitively. The vertex $`a`$ misses $`Y`$. Select $`Y,a,z,b`$.

No shortest path into $`Y`$ between selected vertices can have another member of $`Y`$ internally, by their common contacts. The path from $`z`$ to $`a`$ via $`c`$ has length two and avoids $`b`$, and $`b`$ points directly to $`a`$. A shortest path from $`z`$ to $`Y`$ cannot pass through $`b`$, since one of the two contacts with $`Y`$ occurs earlier than $`b`$ on the path. No path enters the leaf $`z`$. This proves general position, and the geodesic gives the matching upper bound $`|Y|+3=t`$.

## The lower endpoint

For any finite simple graph with a leaf, every orientation makes the leaf a source or a sink. Reverse all arcs if necessary and call the resulting source $`z`$. Suppose the score is two. Every triple lies on a shortest directed path. In a triple containing $`z`$, that vertex must come first. Consequently every other vertex is reachable from $`z`$, and the distances from $`z`$ to distinct vertices are distinct. Indeed the distances increase strictly along a shortest path from $`z`$. At order two, reachability follows directly from the leaf edge.

A shortest path from $`z`$ to a farthest vertex contains a vertex at every distance from zero through the maximum. It is therefore a Hamilton path. Conversely a Hamilton path gives score two by directing it forward and its chords backward. The criterion itself needs no assumption on the graph after deleting the leaf.

This distance argument is already present in the repository's [proof for two leaves](https://github.com/1337isnot1337/solved-conjectures/blob/81a37d17ef9e9f3bd99ccaabe666a696cfd7f2fe/results/lower-oriented-general-position-np-hardness/PROOF.md). In particular [LowerOriented.distances](https://github.com/1337isnot1337/solved-conjectures/blob/81a37d17ef9e9f3bd99ccaabe666a696cfd7f2fe/lean/Conjectures/LowerOrientedSource.lean) uses one source with a neighbour. See the [formalization credits](https://github.com/1337isnot1337/solved-conjectures/blob/81a37d17ef9e9f3bd99ccaabe666a696cfd7f2fe/docs/verification/shared-lean-20261218.md#lowerorientedreduction), including the path lemma by [@ichxorya](https://prove2.me/submissions/69df0f32-a1c4-406d-b20a-377a2d2cca60). We use the criterion to identify the lower endpoint of the interval proved here.

## A nontraceable example

Take the cycle $`1,2,3,4,5,6,1`$. Attach a leaf $`0`$ at $`1`$. Join $`7`$ and $`8`$ to one another and to both $`3`$ and $`5`$. After deleting the leaf there is a spanning path $`2,1,6,5,4,3,7,8`$. Deleting $`1,3,5`$ from the original graph leaves five components, whereas a spanning path could leave at most four. Thus the original graph is not traceable.

Orient all incident edges away from $`1,3,5`$ and direct the remaining edge from $`7`$ to $`8`$. This is a transitive orientation on all nine vertices. The spectrum is exactly $`[3,9]\cap\mathbb Z`$.

## Lean verification

[The end clique](GPApexCluster.lean) and [full selection](GPApexFull.lean) lead to the [two cuts](GPApexLeafClose.lean). The [cycle construction](GPApexCycle.lean) supplies the [final geodesic](GPApexGeo.lean). The [source lemma](GPApexLeafTwo.lean) uses the directed walk definitions of this project. The [leaf theorems](GPApexLeaf.lean) give the exact endpoints, and [the example](GPApexGeoSpectrum.lean) checks every score at once.

See [the proof for an arbitrary omitted vertex](ONE-VERTEX.md) for the generalization to more neighbours, and [the verifier](INTERVAL.md#lean-verification) for the replay. Clear1nsight used OpenAI Codex for the proof, formalization and checks.
