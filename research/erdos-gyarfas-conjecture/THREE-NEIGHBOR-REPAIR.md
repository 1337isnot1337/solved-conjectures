# Three-neighbor repairs and missing turns in Erdős–Gyárfás

**Partial results for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296).** Work by eg15 for Cinna Davis, 12 December 2026. See the [sources and overlap check](THREE-NEIGHBOR-SOURCES.md). These are written arguments with a short finite arithmetic check. No independent mathematical review or Lean verification.

Write $`\mathcal D=\{2^k:k\ge 2\}`$. A turn at a vertex is an unordered pair of incident edges. Suppose $G$ has minimum order among all nonempty finite simple graphs of minimum degree at least three without a cycle of length in $`\mathcal D`$. Minimality throughout is in this unrestricted class, even when $G$ happens to be cubic. All cycles and paths are simple.

The following restrictions hold.

1. Every vertex lies on a cycle of length in $`\mathcal D+2`$ that has no chord incident with the vertex. We give the exact path and linkage tests for a family of simultaneous neighbor repairs.
2. With $n_3$ cubic vertices, at most $2n_3$ unordered pairs of distinct vertices have no path of length in $`\mathcal D`$. Missing turns give an exact formula. Minimizing edges as well saves at least one more pair per higher-degree vertex and per all-cubic triangle.
3. If $G$ is cubic and equality holds, its cycles of length in $`\mathcal D+2`$ form a partition into induced cycles. At least one has length at least 18. Every edge $uv$ admits vertex-disjoint cycles through $u$ and $v$ respectively with length sum in $`\mathcal D+2`$.
4. Contracting an arbitrary forest of stars on edges in no triangle preserves minimum degree at least three. In particular, if the union of all cycles of lengths $D+2,D+4,\ldots,D+2j$ over all $D\in\mathcal D$ is disconnected, any cut between its components must be crossed at least $2j+2$ times by one cycle. This gives a connectivity threshold of order $\sqrt{n\log n}$.

The ring length bound in item 3 will follow from a separate statement about arbitrary disjoint 6- and 10-cycles with external matching edges. It does not bound the order. Overlaps of the covering cycles and longer cycles remain substantial obstacles.

The [two-ring supplement](TWO-RING-OFFSETS.md) gives restrictions on pairs of equal-size rings, including a reason that certain changes of order between the links must overlap. It excludes a cover consisting of just two rings of length at most 66 by checking only cycles using two or four links.

The [degree-two supplement](DEFECT-TURNS.md) prescribes turns at the two neighbors of a single bivalent vertex in a different minimum comparison. It forces a high vertex nearby or a cycle one above a power with length at least 17 meeting the radius-six ball.

## Deleting a vertex

Fix any vertex $v$. Its neighbors induce a matching together with isolated vertices. No vertex outside the closed neighborhood is adjacent to more than one neighbor of $v$. Both assertions follow from the absence of a square.

Give each vertex of $H=G-N[v]$ adjacent to some neighbor $x$ of $v$ the label $x$. Call these vertices terminals. Delete the closed neighborhood of $v$ and add a hub adjacent to every terminal. This simultaneously replaces all the neighbors, including any with high degree. Every old vertex retains its degree. Writing $d$ for the degree of $v$, the hub has degree at least

```math
2d-2\lfloor d/2\rfloor \ge 3.
```

By minimality the repaired graph has a cycle of length $D$ in $`\mathcal D`$. It uses the hub. The remaining path in $H$ has length $D-2$, and its ends have different labels since otherwise it closes through their common label in $G$. Replacing the hub by the two labels joined through $v$ gives the required cycle of length $D+2$.

This vertex statement is prior work. For cubic vertices see [CN1 and its corollary, 27 July](https://github.com/rosharma719/erdos64/blob/ffe421bb0dba4b3ab946f10cee6b20dc7d551174/contraction_neighborhood.md#i4-the-cubic-power-path-lemma-cn1-proved). For every vertex of an unrestricted order-minimum see [Jig 399, statement 19](https://jig.so/p/399?s=19) by ~qf9gr3 and savcab. Compare also [Derek Blair's bipartite apex quotients](https://github.com/derekblair/math-proofs/tree/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/erdos-gyarfas-apex-port-quotients). We use the fact that the two leaves and center are the entire intersection with the closed neighborhood.

### Two replacement vertices

Partition the terminals into $U,V$. Replace the single hub by one adjacent to $U$ and one adjacent to $V$. Add the edge between the hubs if $r=1$, omit it if $r=0$. Require both part sizes at least $3-r$. The repair is smaller and has minimum degree at least three. A cycle of length $D$ occurs in it if and only if one of the following occurs in $H$.

- A path of length $D-2$ has distinctly labelled ends in the same part.
- When $r=1$, a path of length $D-3$ has ends in opposite parts.
- Two vertex-disjoint paths each join opposite parts, and their lengths sum to $D-4$.

Indeed a cycle meeting one hub gives the first test. A cycle using the joining edge gives the second. A cycle meeting both hubs without that edge visits each hub once and gives the last test. Conversely close each configuration through the indicated hubs. Other terminals may occur internally on the paths. Thus every allowed partition must pass at least one test at some $D$. One cannot infer that the same $D$ works across partitions.

In the original graph a path of length $D-4$ between different labels is forbidden by closing through $v$. A path of length $D-3$ between adjacent labels is also forbidden. Two disjoint paths with length sum $D-4$ joining the same two different labels are forbidden when each goes from one label to the other. They close via those two labels. This last observation does not discard general linkages in the third test.

For a cubic vertex with three cubic neighbors and no incident triangle there are six terminals, two per label. With $r=0$ all ten unordered balanced partitions have to be obstructed by the first or third test. A fixed first-test pair obstructs four partitions. A fixed pair of disjoint paths in the third test also obstructs four, since orienting the two endpoint pairs and splitting the two leftover terminals gives eight ordered choices.

## Counting pairs without a dyadic path

Call a pair exceptional if it has no path of length in $`\mathcal D`$. Recall the identification argument of [Cameron Lyons](https://github.com/Cameron-Lyons/formal-math-lab/blob/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/64-power-of-two-cycles/notes/counterexample-search.md). If $x,y$ have no common cubic neighbor, identify them and simplify. They have at most one common neighbor, so the new degree is at least $3+3-2-1=3$. Every other vertex losing a neighbor had degree at least four. A forced dyadic cycle uses the identified vertex and lifts to a path from $x$ to $y$, since lifting both incident edges to the same vertex would produce a forbidden cycle.

Hence every exceptional pair has a unique common cubic neighbor $v$. Conversely fix a cubic $v$ with neighbors $x,y,z$. A path of length $D$ from $x$ to $y$ cannot use $v$. If it did, the two edges at $v$ must include at least one endpoint edge. Both would give length two. With just one, say $xv$, the path starts $x,v,z$. Replace this start by $y,v,z$ and keep the rest to obtain a forbidden cycle of length $D$. Therefore a dyadic path for the pair is equivalent to a cycle of length in $`\mathcal D+2`$ realizing its turn at $v$.

Let $t(v)$ be the number of distinct turns at $v$ so realized. The deletion argument gives $t(v)\ge 1$. Unique common neighbors give the exact formula

```math
\#\{\text{exceptional pairs}\}
=\sum_{\deg(v)=3}(3-t(v)) \le 2n_3.
```

A cycle counted by $t(v)$ is allowed to visit the omitted neighbor elsewhere. The deletion argument provides at least one that avoids it.

### Higher degrees and triangles

Write $L$ for the set of cubic vertices and $B$ for its complement. Call an edge covered if it belongs to a cycle of length in $`\mathcal D+2`$. Let $q$ count covered edges between $L$ and $B$, and let $T$ count triangles with all three vertices cubic. Then

```math
\sum_{v\in L}(t(v)-1) \ge \lceil q/2\rceil+T.
```

In particular, if $G$ also minimizes the edge count at its order, $B$ is independent by edge deletion. Each of its vertices has at least two covered edges. Thus $q\ge 2\lvert B\rvert$ and the number of exceptional pairs is at most

```math
2n_3-\lvert B\rvert-T.
```

Here are the local charges. Every cubic vertex has a cubic neighbor, since otherwise the vertex could be deleted. If $v$ is cubic with a neighbor $h$ in $B$, call its other two neighbors $x,y$. Delete $v$ and identify $x,y$. Outside this pair only $h$ loses a neighbor, and it retains degree at least three. The new vertex has degree at least three unless $x,y$ are adjacent and both cubic. Indeed $x,y$ have no common neighbor after deletion and the degree is
$`\deg(x)+\deg(y)-2-2\mathbf 1_{xy\in E(G)}`$.
Thus unless $v$ is in an all-cubic triangle a dyadic path from $x$ to $y$ avoiding $v$ is forced. This is the common-neighbor avoidance argument in [receipt 2a23089558ae](https://isitsolved.com/lean/receipts/2a23089558ae), including here the adjacent case with degree to spare. The turn excluding $h$ is realized. If $vh$ is covered, $t(v)\ge 2$. Hence outside all-cubic triangles the contribution $t(v)-1$ is at least half the number of covered edges from $v$ to $B$.

All-cubic triangles are vertex-disjoint since sharing an edge would make a square, and sharing only a vertex would require degree at least four. In such a triangle the three exterior neighbors are distinct, again by square exclusion. At most two have degree above three, since otherwise deleting the triangle leaves minimum degree at least three.

Contract the triangle to a single vertex, simplifying. The new vertex has degree three. A forced dyadic cycle lifts by choosing the two-edge route inside the triangle to a cycle of length $D+2$. Write the route as $x,z,y$, so at $z$ the internal turn is realized. If $t(x)=1$, the chord-free-at-$`x`$ witness must still use the exterior edge at $x$ and the edge $xz$. It cannot visit $y$, which would make $xy$ a chord. It must therefore leave $z$ by the exterior edge at $z$. The same applies to $y$ if $t(y)=1$. These two possible additional turns at $z$ are distinct. Every endpoint with more than one realized turn already contributes a unit itself. Thus the three vertices together contribute at least two, which pays for half their covered edges to $B$ and one more. Summing proves the claim.

## Contracting disjoint stars

**Lemma.** Let $H$ be a finite simple graph of minimum degree at least three with no cycles of lengths four or eight. Take any forest $K$ of vertex-disjoint stars whose edges lie on no triangle of $H$. Contract each star and simplify. The resulting simple graph still has minimum degree at least three.

Here stars mean the nontrivial components of $K$. They need not be components of $H$. Call each vertex outside the stars a singleton block. In any block distinct vertices are either adjacent along $K$ or are fellow leaves. No vertex outside a block is adjacent to two of its vertices. This would give a triangle through an edge of $K$ or a square. Hence singleton blocks retain their degree. Inside any star the leaves are independent by the triangle assumption.

Suppose the star with center $x$ gives a vertex of degree at most two. Each leaf $u$ has at least two neighbors outside the star and they belong to distinct blocks. Thus there are exactly two neighboring blocks $B,C$, and each leaf has a neighbor $b_u$ in $B$ and $c_u$ in $C$. For distinct leaves $u,v$ the contacts $b_u,b_v$ are distinct and likewise $c_u,c_v$. The paths inside $B$ and $C$ between the two pairs of contacts each have length one or two. They cannot both have length two, since the paths and the four contact edges would give an octagon.

If $x$ has a neighbor $y$ in $B$, then $y$ is distinct from and nonadjacent to each $b_u$ by the triangle and square conditions. Hence $y$ and all the $b_u$ are fellow leaves of $B$. The same holds for $C$ if $x$ has a neighbor there. Count the external neighbors of $x$.

- If there are two, one lies in each block. For any leaf $u$ the routes from $x$ to $u$ via those blocks both have length four, giving an octagon.
- If there is just $y$ in $B$, choose two leaves $u,v$ of the star at $x$, possible by minimum degree. Then $c_u,c_v$ must be adjacent. With $z$ the center of $B$ we get the octagon $x,u,c_u,c_v,v,b_v,z,y,x$.
- Otherwise there are at least three leaves. Each of $B,C$ has at most one center. For every two leaves, one must meet a center since otherwise both inside paths have length two. Thus there are exactly three leaves and two different ones $u,v$ meet the centers of $B,C$ respectively. Writing $w$ for the third, we get the octagon $x,u,b_u,b_w,w,c_w,c_v,v,x$.

This proves the lemma. For single-edge stars this is [Derek Blair's matching contraction](https://github.com/derekblair/math-proofs/blob/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/erdos-gyarfas-planted-root-spectra/PLANTED-SHORE.md). Multiple leaves allow parallel edges between blocks before simplification, which is why the absence of octagons enters.

The [local check](verify_three_neighbor.py) also constructs the mandatory edges of a putative two-block neighborhood. For $a=0,1,2$ external neighbors of $x$ retain just $3-a$ leaves, and name a contacted vertex or a fresh vertex as the center in each neighboring block. This gives $4\cdot4+4\cdot3+3\cdot3=37$ cases. A direct simple-path search closes a square or octagon in all of them.

**Exact test.** Return to the order-minimal $G$. For every nonempty $K$ as in the lemma there is a cycle $Z$ with

```math
\lvert Z\rvert=D+\lvert E(Z)\cap E(K)\rvert,\qquad
D\in\mathcal D,\quad \lvert E(Z)\cap E(K)\rvert\ge 1,
```

meeting each star in at most a single path of that star, allowing a single vertex. Indeed lift a forced dyadic cycle in the quotient by any representatives of its edges and connect the ends within each visited block by its unique tree path. Distinct blocks ensure simplicity, and zero shift would already give a dyadic cycle. Conversely such a cycle projects to a simple dyadic cycle since the visits to each block are contiguous and $D\ge 4$. In particular the shift is at most the sum over stars of two for a star with at least two leaves and one for a single edge.

## Cuts between components of the covering cycles

For each integer $j\ge 1$ write $F_j$ for the spanning subgraph consisting of the edges of all cycles of lengths

```math
D+2i,\qquad D\in\mathcal D,\quad 1\le i\le j.
```

In particular the deletion argument gives $\delta(F_1)\ge 2$. Every triangle has all its vertices in one component of $F_1$. Indeed contract the triangle. Its vertices have disjoint sets of external neighbors by square exclusion and the new vertex has degree at least three. A dyadic cycle through it lifts using the two-edge arc through the third vertex.

**Cut assertion.** Take any nontrivial bipartition of $V(G)$ with minimum degree at least two on each induced side. Among the crossing edges retain any inclusion-minimal set $E$ that keeps minimum degree at least three in the whole graph, preserving all edges within sides. Then there is a simple cycle in this graph with exactly $D$ edges within sides for some $D\in\mathcal D$, and a positive even number of crossing edges.

In particular, for any partition into two nonempty unions of components of $F_j$, **one simple cycle crosses at least $2j+2$ times**. The multigraph obtained by contracting the components of $F_j$ and discarding loops is $(2j+2)$-edge-connected if it has at least two vertices.

To prove the assertion, $E$ is nonempty since otherwise each side contradicts order minimality. Each retained crossing edge has an endpoint of internal degree two with just that crossing edge, or it could be deleted. Thus the nontrivial components of the crossing graph are stars. Choose either center for a single edge.

Contract all these stars and simplify. A vertex off the stars keeps all its neighbors distinct since they lie on its own side. Two in the same star would be leaves, giving a square with the center. For a star centered at $x$, its at least two neighbors on its own side have distinct images by the same argument. Fix a leaf $u$. At most one neighbor of $u$ on its own side can be a fellow leaf, by square exclusion. Take another such neighbor $w$. Its image differs from that of every same-side neighbor $y$ of $x$. Indeed $w,y$ on opposite sides in one star would give a retained edge $wy$ and the square $xuwyx$. Thus the star has at least three distinct neighbors after contraction.

The resulting smaller simple graph has a dyadic cycle. Lift its edges to edges within the two sides. At each visited star join their ends by its unique path of length zero, one or two. These paths lie in disjoint sets and the cycle is simple. It must use at least one crossing edge or it would already be dyadic in $G$. It crosses evenly. For a cut between unions of components, a crossing count in $`\{2,4,\ldots,2j\}`$ would put a crossing edge in $F_j$, proving the stronger conclusion.

The count uses at most two edges of each star and at most one of each single-edge star. In particular, every cut between unions of components of $F_j$ still has a crossing edge if all edges at any $j$ original vertices and one further edge are discarded. The vertices here are vertices of $G$, before any contractions.

### Odd cycles for simultaneous choices of edges

Take any star forest $K$ of edges outside $F_j$ and on no triangle. Write $m$ for its number of edges. For each nonempty subset $S$ of these edges with at most $2j+1$ elements the exact test applied to $S$ gives a cycle $Z$ satisfying

```math
\lvert Z\rvert=D+s,\qquad s=\lvert E(Z)\cap S\rvert\in\{1,3,\ldots,2j+1\}.
```

Indeed any even positive $s$ in range would put a selected edge in $F_j$. In particular for any two edges of $K$ some cycle of length in $`\mathcal D+1`$ contains exactly one of them.

Form a binary matrix with columns indexed by $E(K)$ and rows the edge incidences of cycles of lengths $D+s$ for all odd $s$ from one through $2j+1$. Any $2j+1$ or fewer columns are linearly independent over $`\mathbb F_2`$, since every nonempty sum of them has a row of odd weight on the chosen columns. In particular its rank $d$ satisfies

```math
2^d\ge \sum_{i=0}^{j}\binom mi.
```

Indeed all sums using at most $j$ columns are distinct. If $G$ minimizes the number of edges at its order, the forest $K$ may include **all** edges outside $F_j$ that are on no triangle. Each such edge has a cubic endpoint and each cubic vertex has at most one edge outside $F_j$. Edges joining different components of $F_j$ automatically meet the triangle condition.

### A bound on the number of components

Let $n=\lvert V(G)\rvert$, $c$ the number of components of $F_j$, and $b$ the number of edges of $G$ between distinct such components. Put $L=\lceil\log_2 n\rceil+1$. For every integer $h\ge 0$ with $(2h+1)L\le j+2$ we have, if $c\ge 2$,

```math
(j+1)c\le b\lt 4\left(c+\frac n{h+1}\right).
```

The lower bound sums the cut assertion over single components. For the upper bound take a rooted spanning tree in each component. Repeatedly remove a subtree at a deepest vertex of height at least $h$, measuring height in the current tree. Each such piece has height exactly $h$ and at least $h+1$ vertices. There is at most one leftover tree per component. Thus we have $N\le c+n/(h+1)$ disjoint tree pieces of diameter at most $2h$, also $N\le n$.

Bipartition each tree, independently flipping the two colors uniformly. Some choice leaves at least $b/2$ of the intercomponent edges joining opposite colors. Keep just these edges in a multigraph on the pieces. Any circuit on $r$ distinct pieces, allowing two parallel edges when $r=2$, lifts via the unique tree paths to an even simple cycle in $G$ of length at most $(2h+1)r$. A tree path can have length zero, but two parallel edges cannot have the same two ends in $G$. All these cycles have length greater than $2j+4$, since a square is forbidden and every even length from six through $2j+4$ is included using $D=4$ in the definition of $F_j$.

If $b\ge 4N$, the multigraph has at least $2N$ edges. It has no parallel edges by the preceding bound. Repeated deletion of vertices of degree at most two leaves a nonempty subgraph of minimum degree at least three, since the last vertex would remove no edges. A breadth-first search out to depth $L$ would reach at least $1+3(2^L-1)$ vertices unless there were a cycle of length at most $2L$. Indeed a repeated child at a level or an extra edge from a level before the last gives such a cycle. This exceeds $N$, so a circuit lifts to a forbidden even cycle of length at most $(2h+1)2L\le 2j+4$.

In particular $F_j$ is connected as soon as $(j-3)(h+1)\ge 2n$ for an allowed $h$. Choosing $h=\lfloor((j+2)/L-1)/2\rfloor$ when $j+2\ge L$ gives connectivity for $j$ of order $\sqrt{n\log n}$ with a sufficiently large constant. This conclusion allows overlapping cycles, and it does not give connectivity of $F_1$.

## The cubic case and a two-edge repair

Now let $G$ be cubic. Let $M$ consist of edges lying on no cycle of length in $`\mathcal D+2`$. The other edges have degree at least two at every vertex. Thus $M$ is a matching, and its endpoints are exactly the vertices having $t(v)=1$. In particular

```math
\#\{\text{exceptional pairs}\}
=\lvert V(G)\rvert+2\lvert M\rvert-\#\{v:t(v)=3\}.
```

Equality in the upper bound $2n_3$ means $M$ is perfect. In that event every component of $G-M$ is a cycle, and each is the entire witness from the deletion argument for each of its vertices. In particular there is no chord of any such component. Call the components rings. Every matching edge joins distinct rings. There is no triangle, since a triangle could use at most one matching edge and a single such edge cannot close across rings.

Here is a further constraint that also applies locally before assuming $G$ cubic. Take adjacent cubic vertices $u,v$ with $uv$ on no triangle. Write $a_0,a_1$ and $b_0,b_1$ for their respective neighbors other than each other. All four are distinct. No $a_i b_j$ is an edge, by square exclusion. Delete $u,v$ and add both edges $a_i b_{\pi(i)}$ for either permutation $\pi$ of the two indices. Each affected degree is restored.

For each permutation, a dyadic cycle is forced. Its precise alternatives are as follows.

- With one new edge it lifts to a cycle of length $D+2$ traversing $a_i,u,v,b_{\pi(i)}$.
- With both new edges it can leave a path between the two $a$ vertices and a disjoint path between the two $b$ vertices. Their length sum is $D-2$. Closing via $u$ and $v$ gives two disjoint cycles of total length $D+2$.
- The other pairing with both new edges leaves disjoint paths connecting $a_i$ to $b_{\pi(1-i)}$. Closing via $u$ and $v$ gives a cycle of length $D+2$ having $uv$ as a chord.

Each listed traversal or pairing reverses to a dyadic cycle in the repair. In the second case $u$ and $v$ are on different cycles. In the third case the pairing of the paths matters.

If $uv$ lies in $M$ between different components of $G-M$, neither the first nor the third alternative is possible. If $uv$ lies outside $M$ and $t(u)=t(v)=1$, then the third is impossible since the unique turns use $uv$. Choose the permutation avoiding the unique pair of neighbors used with $uv$ at the two ends. This also rules out the first alternative. Consequently when $M$ is perfect **every edge** satisfies the disjoint-cycle conclusion. At least one of those cycles uses a matching edge, since two rings have length sum zero modulo four.

### Two independent shortenings at an edge

Continue to take $u,v$ cubic but allow arbitrary degrees elsewhere. Assume neither $u$ nor $v$ lies on a triangle. For positive $j$ write $S_j(u)$ for the existence of a cycle of length in $`\mathcal D+j`$ through $u$ avoiding $v$, and write $S_j(v)$ symmetrically. Write $C_j$ for the existence of a cycle of length in $`\mathcal D+j`$ with $uv$ as a chord. Then

```math
\text{for each }\alpha,\beta\in\{1,2\},\qquad
S_\alpha(u)\ \lor\ S_\beta(v)\ \lor\ C_{\alpha+\beta}.
```

Delete $u,v$. On the $a$ side, join the two neighbors by an edge if $\alpha=1$, and identify them if $\alpha=2$. Do the same on the $b$ side with $\beta$. There is no existing edge inside either pair and neither pair has a common neighbor after deletion, by the triangle hypothesis and square exclusion. There is no edge across the pairs. Thus an identification gives degree at least four, and even a vertex adjacent to one terminal in each pair loses no degree. The smaller graph has a dyadic cycle.

For an added edge used by the cycle, restore its two-edge path through the deleted vertex. At an identified vertex follow the original incidences. If both belong to the same terminal, restore only that terminal. If they belong to different terminals, insert the two-edge path through the deleted vertex. The two restorations are disjoint and preserve simplicity. At least one length changes. The changes are independently either zero or $\alpha$ on the first side, zero or $\beta$ on the second. When both are positive, the lifted cycle passes through both $u$ and $v$ without using their edge.

Say a vertex **marks** an incident edge if every cycle through it of length in $`\mathcal D+2`$ uses that edge. For an edge marked at both ends the tests give the following consequences.

- $C_4$ holds, since $S_2(u)$ and $S_2(v)$ are impossible. Here the subscript is a shift, not the number of vertices of the cycle. If its length is $D+4$, then $D\ge 8$. Removing $u,v$ leaves two disjoint paths, each joining the two sides, of length sum $D$.
- At least one of $S_1(u),S_1(v)$ holds, since $C_2$ is impossible.
- If either $S_1(u)$ or $S_1(v)$ fails, $C_3$ holds by the corresponding mixed choice.

The powers in different tests need not coincide. More explicitly, if the paths from the first test have lengths $p,q$, the chord closes cycles of lengths $p+3$ and $q+3$. Neither length is dyadic. For example when $D=8$, the only unordered options for $(p,q)$ are $(2,6)$ and $(4,4)$, since $(3,5)$ would give an octagon.

In a triangle-free cubic $G$ write $n$ for its order, $m$ for the size of $M$ and $s$ for the number of vertices with $t(v)=3$. A vertex marks exactly $3-t(v)$ edges. There are $n+2m-s$ marks and only $3n/2-m$ edges eligible for a mark. Thus at least $3m-n/2-s$ edges are marked at both ends. This bound can be vacuous. In the perfect case every ring edge is marked at both ends. The chord witnesses are not claimed to be distinct.

The failure of one turn also has a single-vertex interpretation. If $u$ marks $uv$, delete $u$ and identify $a_0,a_1$. This gives a dyadic-free graph with precisely one degree-two vertex $v$, since a dyadic cycle would lift unchanged or through the missing turn. Its order is $n-2$ for $n$ the order of $G$. For any vertex other than $v$ not adjacent to $v$ in this graph, adding the missing edge to $v$ therefore forces a path between them of length one less than a power. If there is no common cubic neighbor, identifying them instead forces a dyadic path. These implications concern the smaller graph, where the identified vertex can be internal to such a path.

One more exact test uses the saving of **two** vertices. In the smaller graph $H$ just obtained, let $I$ consist of vertices other than $v$ that have no path from $v$ of length in $`\mathcal D-2`$. The merged site is in $I$, since a path from $v$ ending there lifts to one in $G-u$ ending at one of $a_0,a_1$, which could be closed through $u$. For any distinct $x,y\in I$ there is a path between them in $H$ of length in $`\mathcal D-2`$. Indeed add one fresh vertex adjacent to $v,x,y$. The graph is still smaller than $G$, so a dyadic cycle is forced through the new vertex. Using the new edge to $v$ is impossible by definition of $I$. Compare the [interior-site tests of EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/interior_saturation.md) for minimization among graphs already allowing one bivalent vertex.

### Paired vertices and contiguous turns

Say $u,w$ have the same membership if every cycle of length in $`\mathcal D+2`$ contains either both or neither. They need not have the same neighbors. Assume neither vertex is on a triangle.

- At distance at least three, there is a cycle of length in $`\mathcal D+4`$ containing both, with no chord at either.
- At distance two, say along $u,x,w$, if no hexagon contains that path, there is a cycle of length in $`\mathcal D+4`$ containing the whole path, with no chord at either endpoint.
- If adjacent and cubic, there is a cycle of length in $`\mathcal D+4`$ with $uw$ as a chord. This follows from the two independent shortenings since the two single-vertex alternatives are ruled out by equal membership.

For the first assertion contract the two disjoint closed neighborhoods by the star lemma. In lifting the forced dyadic cycle each star contributes zero or two, since every edge leaving the star is at a leaf. A single contribution of two would give a cycle of length $D+2$ meeting just one center. Both therefore contribute. No other leaf of either star can occur.

For the second assertion contract $N[u]\cup N[w]$ to one vertex. No outside vertex touches it twice. Two contacts within one star would make a square, and one at each of two private leaves would make a hexagon through the indicated path. By the triangle and square restrictions, $x$ has a neighbor outside and each private leaf has at most one neighbor among the opposite private leaves and at least one outside. Thus the contracted vertex has at least five distinct neighbors. Lift via the tree of edges incident with $u,w$ inside the contracted set. Length zero is impossible as usual. Length two would pass through just one center. The remaining length four route has to use $u,x,w$ and gives the assertion.

In the perfect matching equality case above, vertices of each ring have the same membership. A hexagon must itself be a ring. Thus **every pair in a ring of length at least ten lies on a cycle of length in $`\mathcal D+4`$**. At each vertex in such a ring all three turns are realized at these lengths. The internal turn follows from the distance-two case. The other two follow from the adjacent case for each incident ring edge. In fact every edge of $G$ is covered by cycles of these lengths even when hexagons are present, since the adjacent case for ring edges suffices for edge coverage.

### Counting distinct witnesses

Let $A$ be a nonempty set of $a$ vertices of $G$ with pairwise distances at least four, now allowing triangles and higher degrees. Partition $A$ into $q$ classes by equality of membership in cycles of length in $`\mathcal D+2`$. There are at least $a-q$ **distinct simple cycles**, each of a length

```math
D+2s,\qquad D\in\mathcal D,\qquad 2\le s\le a,\qquad 2s\le D,
```

and each containing at least $s$ vertices of $A$ at which it has no incident chord. None of these lengths belongs to $`\mathcal D+2`$ or to $`\mathcal D`$. The statement applies to any such set, including a subset of a larger one.

For any nonempty $S\subseteq A$, simultaneously contract the full closed neighborhoods at its centers. There are no edges between these neighborhoods by the distance bound. An outside vertex has at most one neighbor in each, by square exclusion, and each contracted vertex has degree at least three by the single-neighborhood calculation. A dyadic cycle in the quotient thus lifts to a cycle $Z$ of length

```math
D+2s,\qquad s=\lvert S\cap V(Z)\rvert\ge1,
```

with no chord at any of these $s$ centers. A visited block adds exactly two since its two attachments must be different leaves. For $s\ge2$, consecutive visited centers around the cycle are spaced by at least four. Thus $4s\le\lvert Z\rvert$, so $D$ is the unique power in $`[\lvert Z\rvert/2,\lvert Z\rvert)`$. As $G$ has no dyadic cycle, the case $2s=D$ is actually impossible. In particular there is no second counting of $Z$ under another power. Uniqueness of that power also prevents a cycle two above a power from being counted at $s\ge2$.

Use one variable $x_v$ per vertex of $A$. For each membership class $B$ take the linear factor $`1-\sum_{v\in B}x_v`$. If $s=1$ in the preceding lift then its unique center in $S$ is alone from its class in $S$, so a class factor vanishes at the indicator of $S$. For each distinct possible lifted cycle $Z$ with $s\ge2$, take one further factor

```math
1-\frac1s\sum_{v\in I(Z)}x_v,
```

where $I(Z)$ consists of vertices of $A$ on $Z$ with no incident chord. For the chosen lift this factor vanishes since all selected centers on $Z$ are in $I(Z)$.

The product equals one at the origin and vanishes at every other Boolean vector. Its degree is at least $a$ by the cube covering argument of [Alon and Füredi](https://doi.org/10.1006/eujc.1993.1011). Indeed in the alternating sum of the evaluations with signs $`(-1)^{\lvert S\rvert}`$ every monomial missing any variable cancels, whereas the product gives sum one. Counting factors proves the assertion.

The same argument on any matching $M'$ of edges lying on no triangle gives at least $`\lvert M'\rvert`$ distinct witness cycles in the matching contraction test. Here use one variable per edge and a factor $`1-\frac{1}{s}\sum_{e\in M'\cap E(Z)}x_e`$ per possible lift, where $s=\lvert Z\rvert-D$. Disjointness gives $2s\le\lvert Z\rvert$, so again $D$ is unique. This also holds on every submatching.

For example in the perfect matching case choose alternate edges in each ring. This matching has size $n/2$. At most one witness per ring stays within the ring, so if there are $c$ rings then at least $n/2-c$ distinct witnesses cross between rings using at least one of the chosen edges. If we instead restrict to one ring of length $r$ and want even witnesses, select pairwise distance-four-or-more centers there. A vertex of the ring has at most eight other ring vertices within distance three in $G$, six along the ring and at most two via adjacent external mates. A greedy choice gives at least $\lceil r/9\rceil$ centers with identical membership. Hence at least $\lceil r/9\rceil-1$ distinct crossing witnesses of the even lengths above meet this ring, with $s\le\lceil r/9\rceil$ if we choose exactly that many centers.

### How many edges can escape both lengths?

Let $G$ be triangle-free and cubic. Write $m_2$ for the number of edges outside $F_2$ and $W$ for their endpoints. Thus $\lvert W\rvert=2m_2$. Then

```math
10m_2\le 3n-4.
```

Indeed take $u\in W$ with uncovered edge $uv$ and other neighbors $a,b$. Apply the two independent shortenings to $u,a$ with both parameters two. A $D+2$ cycle through $u$ avoiding $a$ would use $uv$. A $D+4$ cycle with chord $ua$ would also use $uv$. Both are impossible. Thus $a$ is on a $D+2$ cycle avoiding $u$. As $ua$ itself is covered in $F_1$, we have $t(a)\ge2$. The same holds for $b$.

Consequently all the other neighbors of vertices of $W$ are outside $W$. Suppress the two-edge paths $a,u,b$ after discarding the uncovered matching. On the remaining $n-2m_2$ vertices consider just the $2m_2$ edges from those paths, giving a graph $Q$. No two coincide by square exclusion. Every simple cycle in $Q$ lifts with twice its length, so $Q$ has no dyadic cycle. If $m_2>0$, no nonempty subgraph of $Q$ has minimum degree three by minimality.

Let $l$ count original edges entirely outside $W$. Degree counting gives $2l=3n-10m_2$. The case $l=0$ would make $Q$ cubic. If $l=1$, both ends of the sole such edge have neighbors in $W$, so each has at least two realized turns and the edge is in $F_1$. But a covering cycle containing that edge would consist of it and two-edge paths through $W$, giving odd length. Thus $l\ge2$, as claimed.

### An isolated hexagon forces exterior linkages

Let $G$ be cubic and let a component of $F_1$ be a hexagon $R$ with vertices numbered cyclically from zero through five. This includes any hexagonal ring in the perfect matching case. It is induced by the chord-free witness at every vertex. Its six outgoing edges are in $M$, so their outside endpoints $p_i$ are distinct. Work in $G-V(R)$, and use the indices to name these terminals. For an exterior linkage require simple paths, pairwise vertex-disjoint. Unused terminals may occur internally.

Consider the following possible **types**, counted by the pairings, regardless of powers and path choices.

- For each even index $e$ and odd index $o$, type $A(e,o)$ pairs the remaining four indices by two disjoint sides of the hexagon. This matching is unique. Require exterior paths for these pairs with length sum $D-4$.
- Each of three types $B$ pairs an opposite pair and the two remaining disjoint sides. Require exterior paths for all three pairs with length sum $D-7$.

Then some $A$ occurs, and for each $e,o$ **either $A(e,o)$ occurs or some $B$ omitting the pair $eo$ occurs**. In particular at least three of the twelve types occur. If no $B$ occurs all nine types $A$ occur. If only one $B$ occurs then each of its three pairs forces the corresponding $A$. The power may vary from one occurrence to another.

For the test at $e,o$, replace $R$ by a path $x,y,z,w$. Attach the two even terminals other than $e$ at $x$, terminal $o$ at $y$, terminal $e$ at $z$ and the two remaining odd terminals at $w$. The smaller graph has minimum degree three. Take a forced dyadic cycle. Each visit to the path has two attachment edges and a possibly trivial internal segment. The exterior portions pair the used terminals. When reinserting the hexagon, it suffices to find disjoint arcs pairing those terminals that still make one cycle with the exterior paths and increase the total length by zero or two. Such a cycle is forbidden since it uses outgoing edges of $R$.

For a single visit the internal length is zero or two for same-parity terminals, and one or three otherwise. The original arc lengths are two and four in the former case and either one and five or three and three in the latter. There is always a forbidden restoration.

For two visits the total internal length is at most two. On $R$ there are two ways to pair the four terminals by disjoint arcs, following alternate gaps around the circle. At least one pairing forms one cycle with the exterior, since the only failure would be repeating the exterior pairing. If the two visits use length one in total, the parity split is three to one and both ways use total length three. If they use length two the split is two to two and the two ways have lengths two and four. All these give a forbidden restoration. At length zero both end groups are used, and only the restoration using the two disjoint sides is guaranteed to have the required length. Its failure means the exterior has exactly that pairing, giving $A(e,o)$.

For three visits all terminals occur, and both end groups are paired in place with $eo$ joined via the middle edge. Both alternating matchings on $R$ have length three in total, an increase of two. On six terminals two perfect matchings form one circuit exactly when they have no common pair. Thus the exterior shares an edge with each alternating matching of $R$. A side in one and a disjoint side in the other must be opposite sides. This gives a type $B$, with the required sum since the repair used six attachment edges and one internal edge. The exterior cannot include $eo$, as this would repeat a pair of the repair.

Finally replace $R$ by two isolated vertices, each joined to the three terminals of one parity. The single-visit test still rules out one visit. Two visits force an $A$ by the same length-zero test.

In a type $B$, necessarily $D\ge32$. A path of length $p$ for adjacent indices closes via $R$ at both $p+3$ and $p+7$. Neither can be dyadic or two more than a power. In particular $p\ge2$ and any odd $p$ is at least 17. The opposite-pair path closes at its length plus five, so its length is at least two and if odd at least seven. The sum $D-7$ is odd and at least $7+2+2=11$, proving the bound. For each type $A$, using the other two arcs, of total length four, gives a crossing cycle of length $D+4$.

The [checker](verify_three_neighbor.py) enumerates the two, four and six used terminals, disjoint paths in each replacement and every exterior pairing that makes one circuit with them. Of 501 abstract cases, 36 lack a restoration at shift zero or two. These are the nine choices of $A$ for the isolated hubs and the three obstructions for each of the nine replacements by a path. They are possible failures of this **test**, with no assertion that each can occur in an actual counterexample.

For the next argument the main consequence of equality is that **every cycle using matching edges avoids both $`\mathcal D`$ and $`\mathcal D+2`$**.

## An obstruction for mixed 6- and 10-cycles

**Proposition.** Let a nonempty finite graph consist of disjoint cycles of lengths six and ten, together with a perfect matching whose edges each join distinct cycles. There is a simple cycle using matching edges with length in $`\mathcal D\cup(\mathcal D+2)`$. No bipartiteness is assumed. In particular these two sizes alone are impossible for the rings in the equality case above.

Call the cycles rings again. A port is the vertex where a matching edge is attached. Use paths and circuits of distinct rings joined by actual matching edges. Two distinct links between two rings count as a circuit. The two ports used in each ring of a circuit are distinct by the matching assumption. Even when other links run between the rings, choosing either connecting arc independently in every ring gives a simple cycle.

Charge each ring its arc length and one matching edge. If its length is $n$ and the shorter distance between the selected ports is $d$, the available costs are $d+1$ and $n-d+1$. Both have the same parity. Call the circuit even or odd accordingly, using the parity of its total cost. The controlled turns used inside a path have the following options.

| Type | Ring size | Distance | Costs |
| --- | --- | --- | --- |
| A | 6 | 1 | 2, 6 |
| B | 10 | 3 | 4, 8 |
| C | 10 | 1 | 2, 10 |

Here and below a distance is the shorter distance along a ring. A controlled segment can be empty. We require that C never occurs twice in succession.

### Arithmetic of returns

Say a circuit hits the target when some arc choices give length in $`\mathcal D\cup(\mathcal D+2)`$. The following lists of turns always hit, in any cyclic order.

1. A nonempty controlled segment and one odd-distance turn.
2. A controlled segment, an arbitrary even-distance turn, a distance-two turn, and an arbitrary odd-distance turn.
3. Two even-distance turns. Also, two even-distance turns with the second of distance two in a 10-cycle, together with one B.

In item 2 a B appended to the controlled segment is allowed. The no-consecutive-C condition only concerns the linear segment.

To prove these assertions, let $a,b,c$ count A, B and C in the segment, and put $p=a+b$. Then $c\le p+1$. The minimum and maximum segment costs are

```math
L_0=2a+4b+2c,\qquad U_0=6a+8b+10c,\qquad U_0-2L_0=2a+6c.
```

If $p\ge 1$, the segment fills the interval in steps of four. Indeed there are $p$ increments of four and $c$ increments of eight. In general an interval in steps of four of width $w$ can absorb another independent increment multiple of four at most $w+4$ without a gap.

An even interval in steps of four from $L\ge 4$ to $U$ hits the target if $U-2L\ge -8$. In residue two modulo four it suffices that $U-2L\ge -10$. To see this, use residue $s$ equal to zero or two. If $L$ itself is not a hit, take the largest power $P\ge4$ with $P+s\lt L$. Then $L\ge P+s+4$, so $U\ge 2P+s$ under these bounds.

In item 1 with $p\ge 1$ the extra odd-distance turn has increment zero, four or eight and maximum minus twice minimum at least $-6$. This gives the required interval.

In item 2 with $p\ge 2$ keep only the options where the even-distance turns are both short or both long. The combined increment is four, eight or twelve. The controlled segment can absorb it, and also the odd-distance turn. For the distance-two turn the maximum minus twice minimum is at least $-1$. For the other even-distance turn it is at least $-3$. The odd-distance turn costs at worst another six in this difference. Thus $U-2L\ge -10$. If the difference is below $-8$, all three worst cases must occur and $a=c=0$. Indeed the three worst values are attained by the cost pairs $(3,5)$, $(5,7)$ and $(6,6)$ respectively, and any improvement is at least two. Their minima sum to 14. The segment adds $4b$ to the minimum, giving residue two as required.

For completeness, the [short return checker](verify_three_neighbor.py) enumerates the remaining cases directly. It uses both arcs of each ring independently, including the mixed choices omitted in the interval proof. There are five possible odd-distance turns and three even-distance turns. For item 1 with $p=0$ only one C is possible. For item 2 with $p\le 1$ there are eight segment multisets, since the empty choice of A and B admits zero or one C, while a single A or B admits zero, one or two C's. Item 3 has nine plus three cases. Run from the repository root.

```sh
python3 research/erdos-gyarfas-conjecture/verify_three_neighbor.py
```

The check gives $5+240+12=257$ hits, with no assumption on the total number of rings.

### Combining odd returns

Suppose no circuit hits. Start with any matching edge from one ring to another. Extend a path of distinct rings according to the following rule, proved feasible below.

- At a 6-cycle, leave at distance one from the entering port.
- At a 10-cycle, prefer distance three. Use distance one only if both distance-three exits lead to previously visited rings.

Each prescribed distance gives two ports, one on either side of the entrance. An exit to an earlier ring is a return. We maintain the condition that C never occurs twice in succession.

Consider a return that would respect this condition if used as the next turn. It closes a circuit with the path from the landing ring to the tip. The path contributes a nonempty controlled segment including the turn at the tip. If the returning port on the landing ring were at odd distance from the original departure, item 1 would give a hit. Thus this distance is even and the return circuit is odd.

Suppose both trial exits at distance one return and are admissible turns. Combine their two matching links with the segment of the old path between their landing rings. The two exit ports on the tip ring have distance two. If the landing rings coincide, the two ports there have even distance since each is at even distance from the original departure. Item 3 applies. Otherwise take the earlier and later landing rings in path order. At the earlier one the turn has even distance. At the later one the path enters by its original incoming port and uses the return link. That port pair has odd distance, since the original turn was odd and the returned port has the same parity as the old departure around the even ring. All intervening turns are a controlled segment. Item 2 gives a hit. This reasoning uses a circuit of distinct rings and covers adjacent landing rings as well.

Consequently an admissible distance-one trial always has an exit to a new ring. This proves extension except possibly at a 10-cycle immediately after a C turn, where we must use B. Assume both B exits now return. Their landing rings are distinct, for otherwise their two ports at the tip are at distance four and item 3 applies. At least one lands strictly before the preceding ring. Fix that return.

The preceding ring was used with C, so both of its distance-three exits also returned when it was the tip. Take the one on the same side of its entering port as the actual distance-one departure to the current ring. These two ports are at distance two. Combine this earlier return with the fixed return, the link between the two tips and the segment between the two landing rings. Both landings precede both tips. The preceding tip now contributes distance two in a 10-cycle and the current tip contributes B. If the two landings coincide, their distance is even and the last case of item 3 applies. Otherwise the earlier and later landings give even and odd distances as before. Append the B to the intervening controlled segment and use item 2. In either case there is a hit, a contradiction.

Thus extension to a new ring is always possible in the absence of a hit. Finiteness proves the proposition.

### Why the greedy preference matters

Using only B in tens leaves a gap in the two-return test. For example, two distance-four turns in tens, a distance-five turn in a ten and one B give exactly $`\{20,22,24,26,28\}`$. The distance-two turn in the proof comes from the two **different** trials at the preceding tip. This supplies a way to use a repeated failure of the preferred move without having to realize any other parts of the two odd circuits simultaneously.
