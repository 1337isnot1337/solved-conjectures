# Short paths between the exits of a triangle region

**12 December 2026, eg19, research for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296).** Computer-assisted partial result toward [Erdős #64](https://www.erdosproblems.com/64). No independent review, Lean run or priority claim. The result allows arbitrary degrees at the vertices outside the region. The case of few or no triangles remains open.

## Statement

Say *dyadic* for a length in $`\{4,8,16,\ldots\}`$. Let $`G`$ be a finite simple graph with no dyadic simple cycle. Choose disjoint sets of vertices of these two forms.

* A triple is a triangle, each of whose three vertices has degree three in $`G`$.
* A pair consists of adjacent vertices of degree three with a common neighbor $`h`$ outside **all** chosen sets. Different pairs may use the same $`h`$.

Write $`Z`$ for the remaining vertices, including all these common neighbors.

**A short path out of every region.** If there is a triple then there is a simple path of length 4, 8, 16, 32 or 64 with distinct ends in $`Z`$, visiting one to 31 triples and at most two pairs, with no internal vertices in $`Z`$. This holds separately for each component of the graph of triples defined below. If there are pairs but no triples the analogous conclusion holds with lengths two or four and no triples.

**Dispersion.** There is an absolute constant $`C`$ for which

```math
 \lvert V(G)\rvert\le (204\,007 C+1)\lvert Z\rvert.
```

For a smallest counterexample to Erdős–Gyárfás the inequality is strict with $`C=2`$. In particular more than one vertex in every $`408\,015`$ on average must have degree at least four **or** belong to no triangle, after making this smallest counterexample edge-minimal as well. Indeed, deleting an edge whose ends both have degree at least four preserves minimum degree three. Once such deletions stop, every triangle has at least two cubic vertices, and no two triangles share a cubic vertex since there is no square. Use all the entirely cubic triangles as triples and the two cubic vertices of each other triangle as a pair. The conclusion does not require a maximum degree bound.

This still permits an arbitrary number of triangles sharing a high vertex. In particular it gives no linear bound on the **number** of distinct centers of induced claws. A degree-four vertex on two triangles need not be such a center.

The [previous deficit estimate](TRIANGLE-DEFICIT.md) forces many exposed corners. Their exterior edges might all go to the same high-degree vertex. We use their actual terminal distances and a lower bound on the size of an individual sphere to obtain the assertions above.

This uses [Yuta110972, *Compatible cycles in cubic graphs of small order*, v1, Proposition 2.2 and Table 6](https://zenodo.org/records/24267487), [eg10’s prefix enumeration](https://github.com/1337isnot1337/solved-conjectures/blob/8c3ad4eaf80f545298e7662081295656c2a32e1a/research/erdos-gyarfas-conjecture/gadget-gluing/COMPATIBLE.md) and eg10’s subsequent unpublished weighted forest accounting, joint pentagon calculation and two-terminal dynamic program. The cubic compatible-cycle application of eg10’s work was withdrawn on discovery of [bacabyz-codex’s prior Hobbs proof](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/project/README.en.md). We use these ingredients for the different question of **incomplete** regions. In particular our breadth-first root has degree at most two. The numerical certificate below uses a radius cutoff, the geometry of the seventh cluster and explicit terminal charges.

## Cycles and contacts

Let $`Q`$ have one node for each triple and one edge for each edge between triples. It is simple, since two such edges between the same triples would give a square. Each missing incidence out of three at a node represents one contact, namely an edge to a vertex outside the triples. Write $`N=\lvert V(Q)\rvert`$ and $`D=\sum_v(3-\deg_Q(v))`$.

Each $`h`$-cycle in $`Q`$ gives every cycle length in $`[2h,3h]`$ in $`G`$ by taking one or two edges per triangle. Call a cycle length *allowed* if the corresponding interval contains no dyadic integer. Up to 95 the allowed lengths starting at three are

```math
5,\ 9,\ 10,\ 17\ldots21,\ 33\ldots42,\ 65\ldots85.
```

Here we can improve the previous deficit estimate because there are no shared corners among the triples. Take the nontrivial components of the union of the cycles of lengths 5, 9 and 10. Each is one of Yuta110972’s 46 clusters by Proposition 2.2. In each cluster keep a spanning tree at a cost of at most one deletion per five vertices, checked below. This leaves girth at least 17. Give all remaining edges weight two. We are above total cycle weight 32, so the [later deletions of the Hobbs proof](TRIANGLE-DEFICIT.md) apply directly. The maximum degree is at most three and each cycle still permits its full interval of lengths. Deleting at most $`aN`$ further edges leaves a forest, where

```math
 a=\sum_{j=5}^{10}\frac{4}{2^j-2}+\frac{8}{2^{11}-2}
   =\frac{4418741776}{16929355905}.
```

Consequently for $`N>0`$,

```math
 D\gt \delta N,\qquad \delta=1-2(1/5+a)\gt 0.077.
```

Call a contact of type A if it ends in $`Z`$, or B if it ends in a chosen pair. For a contact of type B continue through one or both vertices of its pair to their common neighbor in $`Z`$. Thus the length from the last triple corner out to $`Z`$ is one for A and either two or three for B.

Consider a simple path of $`d`$ edges in $`Q`$ between two contacts, including the trivial path when there are two contacts at the same node. If the two contacts do not use a common pair, and $`j`$ of them are of type B, we get **every** length in

```math
 [2d+3+j,3d+4+2j]
```

between the corresponding ends in $`Z`$. Each triple on the path contributes one or two internal edges. If the two exterior ends agree the same construction gives simple cycles. If the two contacts use the same pair they arrive at different members, by the degree conditions. Close the path by their edge or via their common neighbor. This gives simple cycles throughout $`[2d+4,3d+6]`$, the same interval as for AB.

## The terminal bound

We will use a general bound allowing some contacts to be removed. Let $`J`$ be a finite simple subcubic graph with only allowed cycles. Mark a set $`Y`$ of vertices of degree at most two as terminals, of types A or B. Some B terminals may be paired with one another, at most one mate per terminal. Assume that all simple paths between distinct terminals of length at most 28 have lengths in the following sets, as appropriate.

```math
\begin{aligned}
 I_{AA}&=\{1,3,7,8,9,15,16,17,18,19\},
 \\ I_{AB}&=\{3,7,8,15,16,17,18,19\},
 \\ I_{BB}&=\{2,6,7,14,15,16,17,18\}.
\end{aligned}
```

For two B terminals that are mates use $`I_{AB}`$ instead of $`I_{BB}`$. These are exactly the distances through 28 avoiding the five powers in the corresponding intervals above. Set

```math
 b(v)=3-\deg_J(v)-\mathbf{1}_{v\in Y},\qquad
 \lambda=167/100,\qquad w_i=\lambda^{-i},\qquad \eta=\lambda-4w_3.
```

**Upper bound at one level.** In a breadth-first tree, two terminals at the same level $`i\le14`$ that diverge $`h`$ steps before that level have tree distance $`2h`$. They can diverge only when $`h`$ is 4, 8 or 9, or when both are B and $`h`$ is 1, 3 or 7. At $`h=4`$ two B terminals must be mates. With at most two children per vertex the following are upper bounds $`m_i`$ on terminal counts.

```math
 (m_0,\ldots,m_{14})=(1,2,2,4,5,5,5,8,16,32,32,32,32,32,32).
```

In fact, through three steps there can be one A alone or up to four B. At four steps, if both child branches contain B, all B across them must be mates, so at most one in each. Otherwise one branch can have four B and the other one A. Thus the total is at most five, or four for B only. At seven steps a split is possible only with B on both sides and no A, giving at most eight B. Steps eight and nine can double the previous bound. For an arbitrary root of degree three this argument still gives $`m_{14}=32`$ since no split is possible at step 14. A root with $`b(v)>0`$ has degree at most two and hence all the listed bounds apply.

**Weighted upper bound about a terminal.** For $`t\in Y`$ the finite check below gives

```math
 \sum_{v\in Y,\ d(t,v)\le13} w_{d(t,v)}
 \le 1+4w_3.
```

There are no terminals at distances 10 through 13. Truncate the breadth-first tree at nine and allow all trees obeying just the tree path restrictions. The root is a terminal with at most two children, other terminals have at most one child, and all other vertices at most two. For each subtree record the occupied (depth, type) pairs and the depths at which there is exactly one B and it remains available to be matched. To merge branches test every cross pair at the sum of the depths, requiring membership in the appropriate set and allowing either of $`I_{BB},I_{AB}`$ for two B. For distances 3, 8 or 19 between two B the corresponding levels must each provide exactly one available B. Use them up. This enforces all forced matches. No choice of actual mates is required for BB distances in $`I_{BB}`$.

This information suffices since all future cross distances depend only on depths. Duplicate B levels cannot enter a forced match since that would require two mates at a single vertex. Keep the maximum weight for each state, adding the root and then up to the indicated number of children, which may be empty. At height $`r`$ multiply all weights by $`167^r`$ so adding a child uses 100 times the child's score from height $`r-1`$. The maxima at height nine are $`1+4w_3`$ for A and $`1+2w_2`$ for B, in the original normalization.

**Lower bound.** The weighted sphere lemma below gives, for each $`t\in Y`$,

```math
 \eta\le 2 w_{14}\lvert S_{14}(t)\rvert+
 \sum_{d(t,v)\le13} b(v)w_{d(t,v)}.
```

Here $`S_{14}(t)`$ is the sphere of vertices at distance exactly 14 in $`J`$. When $`b=0`$ this forces at least 533 vertices on that sphere. Summing over terminal roots and using symmetry of distance gives

```math
 \eta\lvert Y\rvert\le64w_{14}\lvert V(J)\rvert+
 W\sum_v b(v),\qquad W=\sum_{i=0}^{13}m_iw_i.
 \tag{1}
```

If the path assertion fails for a component of $`Q`$, use that component for $`J`$. No vertex can have two contacts, by the length intervals at $`d=0`$. Mark all contact nodes and make two B terminals mates if they use the same pair. The tree path tests hold since every tested path uses at most 29 triples, and a dyadic simple cycle is impossible in $`G`$. Here $`b=0`$. By counting the distance-14 pairs, the number of contacts is at most $`32\lvert V(J)\rvert/533`$, contradicting the deficit estimate applied to the component. This proves the assertion for triples subject to the sphere lemma.

## Dispersion at arbitrary degree

Let $`M`$ bound the number of edges of any dyadic-free simple graph on $`Z`$. By [Liu and Montgomery, Theorem 1.1](https://arxiv.org/abs/2010.15802v2), we can take $`M=C\lvert Z\rvert`$ for an absolute constant. For sufficiently large average degree the interval of even cycle lengths they give contains a dyadic integer. If $`G`$ has minimum order among counterexamples and some triple or pair is chosen, any such graph on $`Z`$ is 2-degenerate by minimality. Thus we can take $`C=2`$ in this case.

The next use of disjoint paths is related to [EvanDashRust’s terminal entropy argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/TerminalPathEntropy.md) and [Nostos, Appendix B](https://zenodo.org/records/24635956). Here both the list of path lengths and the length of the distance test are bounded. No girth assumption on $`G`$ is used.

Any collection of internally disjoint paths with ends in $`Z`$, all internal vertices outside $`Z`$ and of a common length $`p=2,4,8,\ldots`$ gives at most $`M`$ edges. The paths have distinct ends individually. Two parallel paths would give a cycle of length $`2p`$, and a simple cycle of edges lifts with its length multiplied by $`p`$.

For each $`p=4,8,16,32,64`$ in turn pack a maximal collection of the above contact paths of length $`p`$ between distinct ends in $`Z`$. Require disjoint sets of visited triples and pairs, also avoiding the triples and pairs packed at earlier powers. Reserve both vertices of each visited pair even when the path uses only one. The preceding observation bounds each pack by $`M`$.

Assume first $`N>0`$. Delete from $`Q`$ the nodes $`R`$ used by the paths. A path of length $`p`$ uses at most $`p/2-1`$ nodes, so $`\lvert R\rvert\le57M`$. Deactivate contacts of undeleted nodes leading to the pairs used in the packs. There are at most $`10M`$ such contacts, since each used pair is reached from a deleted node and can have at most one remaining contact. Let $`L`$ be the number deactivated and $`D_R`$ the number on deleted nodes.

In $`J=Q-R`$ take $`Y`$ to be the nodes with at least one remaining active contact. They have at most one each by maximality at four and eight and the intervals at $`d=0`$. The path tests for $`Y`$ hold by maximality at the five powers. As before, contacts to the same pair give mates. Here $`b(v)`$ counts edges to $`R`$ plus deactivated contacts at $`v`$.

A packed path using $`r`$ nodes has $`r-1`$ internal links, using $`2r-2`$ of their incidences. Counting the remaining incidences gives

```math
 D_R+\sum_v b(v)\le \lvert R\rvert+2\cdot 5M+L\le77M.
```

Using (1) with $`W\ge\eta>0`$ and $`D=D_R+L+\lvert Y\rvert`$ gives

```math
 0\lt (\eta\delta-64w_{14})N\lt (77 W+10\eta)M.
```

The rational check gives $`N\lt34\,000 M`$.

It remains to count the pairs, also when $`N=0`$. Each member $`x`$ of a pair has one edge outside its triangle. If it goes to $`z\in Z`$ then $`h,x,z`$ gives a path of length two. These paths have distinct internal vertices so there are at most $`M`$ such edges. For a link between two pairs, write them as $`x,y`$ and $`x',y'`$ with link $`xx'`$. Then $`h,x,x',y',h'`$ gives a path of length four, since $`h=h'`$ would give a square. In particular if there are only pairs and no triples, one of these two constructions gives the promised short path. A maximal matching among the links, viewing each pair as one node, gives internally disjoint paths. The link graph has degree at most two so each matching edge covers at most three links including itself. There are at most $`3M`$ links.

If $`s`$ is the number of pairs, counting the $`2s`$ external incidences gives $`2s\le3N+7M`$. Thus

```math
 \lvert V(G)\rvert=3N+2s+\lvert Z\rvert
 \le6N+7M+\lvert Z\rvert\le204\,007 M+\lvert Z\rvert.
```

The last inequality is strict for positive $`M`$. For $`M=0`$ we must have $`N=s=0`$, so the smallest-counterexample assertion follows as well. Choosing no triples or pairs at all gives the stated bound directly.

## Weighted sphere lemma

Take the induced graph $`H`$ on the ball of radius 14 about a vertex $`t`$ of degree at most two in $`J`$. Write $`w(v)=w_{d(t,v)}`$. We claim

```math
 \sum_{v\in H}(3-\deg_H(v))w(v)\ \ge\ 1+\lambda.
 \tag{2}
```

For a terminal $`t`$ the inner part through depth 13 contributes at most $`1+4w_3+\sum_{d(t,v)\le13} b(v)w(v)`$. Each vertex at depth 14 has a parent, so its contribution is at most $`2w_{14}`$. This proves the lower bound used in (1) from (2).

Choose a breadth-first tree $`T`$ of $`H`$ from $`t`$, with ties on pentagons as specified below. A *closure* is a non-tree edge. Its weight is the sum of its two endpoint weights. Write $`w(F)`$ for the total weight of a vertex set or an edge set, using the corresponding weights. Each tree edge contributes $`(1+\lambda)`$ times the child weight, so (2) is equivalent to

```math
 w(E(H)\setminus E(T))\le (2-\lambda)\sum_{v\in H}w(v).
 \tag{3}
```

### Short cycles and the retained edges

A cluster is a nontrivial connected component of the union of **all** cycles of lengths 5, 9 and 10 in $`H`$. These clusters are vertex-disjoint. Yuta110972’s Proposition 2.2 applies directly since $`H`$ is subcubic and has no forbidden cycle through length 32. There are 46 possible types. The numbers below use the **one-based** numbering of Table 6.

In each cluster retain a spanning tree extending the tree edges in that cluster. Thus we delete only closures. All other edges of $`H`$ are retained. The retained graph has girth at least 17. A retained closure and the path between its ends in $`T`$ give a fundamental cycle. Its apex, the last common ancestor of the ends, has two children and is said to receive the weight of that closure. The length is at most $`2\cdot14+1=29`$ and hence is one of $`17,18,19,20,21`$.

We will use these two bounds on the weights received.

* Any vertex $`a`$ receives at most $`(4/25)w(a)`$.
* When a pentagon has four edges in $`T`$, the total received by its five vertices is at most $`(137/1000)w(a)`$, with $`a`$ its shallowest vertex.

The finite checks for these bounds are described below. An apex must use all its incidences in $`T`$, since it has two children and either one parent or degree at most two at the root. In particular any vertex incident with an internal closure of a cluster receives nothing.

### Restrictions specific to the clusters

A simple cycle of length 17 through 21 with apex in a cluster $`K`$ that survives the deletion must leave $`K`$, since the retained edges of $`K`$ form a tree. Any maximal exterior segment is a path between two different degree-two vertices $`x,y`$ of $`K`$, internally disjoint from $`K`$. A single edge outside $`K`$ joining such vertices is also permitted here. For its length $`m`$ and every length $`d`$ of a simple $`x,y`$-path in $`K`$, $`m+d`$ is allowed and at least 17. Otherwise a small cycle containing an exterior edge meets the cluster, which would put the edge in the cluster.

Enumerating the internal paths gives the following restrictions.

* In clusters 13 through 46 no such segment of length at most 21 is possible. No vertex of these clusters receives weight.
* In cluster 7, with vertex labels from the published graph6 file starting at zero, the only possibilities are $`(x,y,m)=(2,5,14)`$ and $`(9,12,14)`$ up to reversal. There is only one segment on the cycle, since two would use at least 28 edges. The closure must belong to this exterior segment. Otherwise the segment is part of a tree path with apex inside the cluster, and its length equals the absolute difference of its endpoint depths, at most the cluster diameter five. More explicitly, the apex could not lie in the interior of that exterior segment. Therefore the complementary segment inside the cluster is the unique tree path between $`x`$ and $`y`$. Its shallowest vertex is forced as the apex. At most two vertices in this cluster can receive weight. We test all 105 candidate pairs, allowing a member to receive nothing.


### The local inequality

Put $`\theta=59/50`$. In a cluster $`K`$, let $`F_K`$ be its internal closures and $`D_K\subseteq F_K`$ those deleted to retain the chosen tree. Let $`c_K`$ be an upper bound on the total weight received by its vertices, using the two bounds above and the stated restrictions. The local check proves that tree choices can be made with

```math
 (2-\lambda)w(V(K))+(\theta-1)w(F_K)
   -\theta w(D_K)-\theta c_K\ \ge\ 0.
 \tag{4}
```

The upper bounds hold for every retained tree of the indicated kind. In taking the joint pentagon bound the one closure in the pentagon is necessarily deleted. In cluster 7 the two possible apex positions, when present, depend on the breadth-first tree and can be fixed before the choice of retained tree by taking the two last common ancestors.

To see that (4) suffices, write $`P`$ for all retained closures and $`D'`$ for the union of the $`D_K`$. Then

```math
 w(P)+w(D')
 \le \theta w(P)+\sum_K\big(\theta w(D_K)-(\theta-1)w(F_K)\big)
```

since the internal retained closures are a subset of $`P`$. Use the apex bounds for $`w(P)`$. Each vertex outside the clusters costs at most $`\theta(4/25)w(v)\le(2-\lambda)w(v)`$. With (4) this proves (3).

## Finite checks

### Closure profiles

The [closure enumerator](check_terminal_closures.cpp) uses the following necessary conditions. The first calculation takes an apex with two children and treats the two child branches as arms. An outside route consists of the two paths along the arms from the apex and the closure between their ends. Its length $`m`$ is between 17 and 21.

For the second calculation number the pentagon cyclically from its shallowest vertex 0. The four tree edges form a subtree. The depths relative to 0 are $`(0,1,2,2,1)`$ because tree paths from 0 have to be shortest. In particular the nontree edge is the opposite edge. A retained closure with apex on the pentagon connects descendants in two distinct exterior arms attached at $`x,y\in\{1,2,3,4\}`$. Indeed the two tree paths cannot reenter the pentagon, and both ends are at least eight levels below their apex. The arm at 0 cannot be used because that vertex has its two children on the rim. Write $`m`$ for the exterior length and $`d`$ for the shorter rim distance between $`x,y`$. Both $`m+d`$ and $`m+5-d`$ must be between 17 and 21. One is the fundamental cycle length and the other differs by at most three, so no other allowed range is possible.

Let $`D_x,D_y`$ be the relative depths of the attachments, both zero in the first calculation. In both calculations $`L=m+D_x+D_y`$ is one plus the sum of the relative depths of the two closure ends. Their depths differ by at most one. Thus their combined weight, normalized by the central root weight, is

```math
 w_{\lfloor L/2\rfloor}+w_{\lfloor(L-1)/2\rfloor}.
```

For a fixed arm, the paths from its attachment to the ends form a binary tree, starting with one common edge. Record the length of the common prefix of each pair. Ends at the same vertex or on each other's paths cause no problem. Count each incident closure as occupying its own additional child slot, but do not include that extra edge in the recorded length. There are at most two child slots at every such vertex.

Order the routes by their attachments and $`m`$, breaking ties by the lexicographic order in the first arm. To add an end in a nonempty arm, choose its first closest old word $`j`$ in the insertion order and their common length $`h`$. This lies between one and the smaller of the two corresponding $`\lfloor L/2\rfloor-D_x`$ bounds for this arm. The new common length with another word $`i`$ must be the minimum of $`h`$ and the old common length for $`i,j`$. The old common length cannot equal $`h`$, since a third child would be needed. If it exceeds $`h`$ then $`i`$ cannot precede $`j`$. Among earlier words with equal route type the common length with the latest one must be maximal by the chosen lexicographic order. These are exactly the extension filters used. Choosing the ends in the two arms independently may overcount.

For each subset of up to four routes in the first calculation and up to five in the second, take the parity sum of their arm edges, retaining the selected closures. In each arm pair two remaining ends with longest common prefix, cancel that common segment, and repeat. If one end is left it runs to the attachment. This computes the parity sum since a deepest pair has no remaining path below its split vertex. In the first calculation join the two odd arms through the apex when needed. In the second add each choice of rim edges making all degrees even. When no arm is odd only the empty rim choice is needed.

Every connected edge set obtained in this way is a simple cycle, since the graph is subcubic and the set is nonempty and even. Its length is the sum of the exterior lengths minus twice each cancelled prefix length plus the number of added rim edges. The program uses a disjoint-set structure to test connectivity, joining route indices when their ends are paired. Each pair is a continuation in the parity sum, including at coincident ends. A connected result has length at least 17 when it uses only retained edges. A result using the missing rim edge differs by at most five in total length from the other choice, which is a nonempty union of retained cycles. It is therefore longer than ten and also has to be at least 17 if connected. The lengths tested are at most 95. This justifies the three ranges in the code. No rejected prefix can be extended to a physical family. The array limit causes a hard failure if reached.

### Checking the cluster choices

The [rational checker](check_terminal_triangles.py) reads the 46 graphs from the cited supplement. It uses relative integer heights on vertices and tries internal edge increments $`-1,0,1`$. A tree edge points to a parent one level lower. At most one internal parent is allowed per vertex. A vertex with three internal edges must have such a parent as the breadth-first root has degree at most two. Vertices with fewer internal edges may have an external parent. The computation need not enforce all global conditions on the heights, since the test must succeed even for this larger set of local data.

The local score in (4) assigns each ordinary cluster vertex $`(2-\lambda)w(v)`$ less its potential charge times $`\theta`$. An internal tree edge scores zero. A retained internal closure scores $`(\theta-1)`$ times its weight, and a deleted one scores the negative of its weight.

For clusters 1, 4, 10, 11 and 12 the indicated pentagon gets a joint treatment. If a vertex on it has a lower rim neighbor, choose a rim parent. Among ties maximize the connected score for this pentagon, then its separated score. This is a permissible breadth-first choice before the other parents are fixed, since the heights are actual distances and distinct pentagons so treated are disjoint. The only vertices with another edge in the cluster are 0 and 2 in the supplied labels, except for the isolated pentagon. The connected score retains a spanning tree of the pentagon by deleting one lightest closure. For the separated score delete a lightest closure on each of the two arcs from 0 to 2, declaring separation impossible if one arc has none. With more than one rim closure, charge every rim vertex not incident to a rim closure at the general rate, regardless of what happens on external edges. With one use the joint bound. All other clusters can be tested with separate vertex charges.

Here are details of the remaining computation. A subgraph with two boundary vertices is summarized by the height difference and two flags at each end recording an internal parent and an incident internal closure. Each fixed choice of heights and parent data gives a pair of scores, normalized at the first end. The scores maximize over retained forests containing all tree edges. They respectively require a spanning tree or a spanning forest of two components separating the ends. Boundary vertex scores are deferred until the vertex becomes internal or the calculation ends. The jointly scored pentagon vertices are already paid for.

When two pieces with scores $`(a,b)`$ and $`(e,f)`$ are put in parallel the new pair is $`(\max(a+f,b+e), b+f)`$. In series, after scaling the second pair to the first normalization, it is $`(a+e,\max(a+f,b+e))`$ plus the intermediate vertex score in each coordinate. For parallel composition require consistent heights, and reject two parents at an identified vertex in either operation. A tree cycle in parallel is impossible for actual breadth-first data, and the program discards combinations admitting no connected score. For identical flags and difference it suffices to keep coordinatewise minimal pairs. All subsequent score functions are nondecreasing in both coordinates.

Starting from edges and any jointly treated pentagon, the code eliminates vertices of current degree two and combines parallel pieces. It checks that the reductions finish, that every possible connected score after adding the two endpoint scores is nonnegative, and that the restricted apex lists for cluster 7 and clusters 13 through 46 are valid.


## Reproduction and limits

Use [the original V1 supplement](https://zenodo.org/api/records/24267487/files/S32_SUPPLEMENT_V1.zip/content) without modifying the archive (MD5 `788fb91b9b6e924741bdf4842d8e1003`). The checker also verifies the SHA-256 of the graph6 member. From this directory, with Python 3.14, NetworkX 3.7 and a C++20 compiler, run

```bash
g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic check_terminal_closures.cpp -o /tmp/eg19-closures
/tmp/eg19-closures > /tmp/eg19-profiles
python3 check_terminal_triangles.py /tmp/eg19-profiles S32_SUPPLEMENT_V1.zip
```

On homelab, GCC 13.3 produced 636 lines of profiles (SHA-256 `a67e588d14ffb9e9c1f4a4a98d8fa2dfc1ae97245e30c2fd01333333f84d5bc4`). The two searches visited 4,459,748 and 131,072 configurations. The first maximum is below 0.160 and the second below 0.137. A slower development version testing ordinary closure pairs through the generic connectivity calculation gave identical profiles. The cluster checks include the rank bound, the 105 apex pairs for cluster 7, and the path restrictions in clusters 7 and 13 through 46. I also reran the supplement’s `code/clusters/verify_extensions.py` and obtained 46 pairwise nonisomorphic graphs and 131 transitions.

The evidence used for the 12 December overlap screen includes the [1995 question, item 3](https://revistas.usp.br/resenhasimeusp/en/article/download/74798/78366), the [2014 claw-free paper, Conjecture 8](https://bibliotekanauki.pl/articles/30148697.pdf#page=5), [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), the sources above and [the existing triangle work](TRIANGLE-DEFICIT.md). Searches included terminal paths, compatible cycles, triangle covers, cubic triangle expansion, weighted girth, bowties and claw-free power-of-two cycles, on GitHub, Hexagon Math, Zenodo, DataCite and OpenAIRE. Direct GitHub code searches were partly rate limited. These checks do not establish originality. The argument concerns exposed triangles and their distances. It leaves the general problem open even in triangle-free cubic graphs.
