# Matching cycles and cube diagonals at a Conway root

**Working results for [#1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** Existence of a strongly regular graph with parameters $`(99,14,1,2)`$ remains open in this investigation. The arguments use neither symmetry nor a lattice minimum. No independent review or Lean verification.

Write $C$ for the number of induced copies of the three-dimensional cube, counted as vertex sets. For each unordered nonedge count how many of its square's two pairs of opposite sides have adjacent triangle tips. Write $N_i$ for the number of nonedges with count $i$, so $`N=N_0+N_1+N_2=4158`$. Let $U$ count the unmarked eight-cycle components described below, over unordered nonedges. Then

```math
\begin{aligned}
16C &\le 11N-3N_2-\lvert N_0-N_1\rvert,
\\ 16C+4U &\le 11N+N_2-\lvert N_0-N_1\rvert.
\end{aligned}
```

Thus $`C\le 2858`$, sharpening to $`C\le2598`$ in a prism-free graph. In the second inequality one can replace $4U$ by $42a$, where $a$ counts the oriented norm-fourteen fields in [Davis's cube-shell argument](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/cube_shells.md). That argument assigns the 21 ordered opposite-sign nonedges of each field injectively to eight-cycle components on ordered nonedges.

A separate [row reconstruction theorem](ROWS.md) proves that any 74 full rows uniquely determine a labeled solution, if one exists. With 73 rows the only possible ambiguity is a transposition. This gives a uniqueness test for any 58 outer rows together with the closed root neighborhood.

The [joint completion proof](BRIDGE.md) gives existence from 86 compatible adjacency rows or 86 signed rows with distinct zero positions and pairwise products divisible by 49. It uses the [twelve-position argument](TWELVE.md) with its [finite check](twelve.py), followed by the [modular obstruction](THIRTEEN.md) and [integer replay](thirteen.py). With a closed star fixed, 71 compatible outer rows suffice. From 74 rows, [a forced next row](NEXT.md) gives a test without branching. The [simultaneous eigenspace bounds](SPECTRUM.md) reduce the local row search to at most one vertex. Finding or ruling out the input remains open.

## The fourteen fibers

Fix a vertex $x$. Each vertex $a$ of its neighborhood has a unique mate $A$ there. Use upper case also for other mates. The 84 nonneighbors of $x$ have distinct labels $ab$, the unordered pairs of nonmates from the fourteen neighbors. The row $ab$ is the other common neighbor of $a,b$ besides $x$. Its two neighbors in the first layer are precisely $a,b$.

In each fiber $`F_a=\{ab:b\ne a,A\}`$ the edges form a perfect matching. This follows by deleting the edge $xA$ from the neighborhood of $a$. Between $F_a$ and $F_A$ there is another perfect matching. Indeed $ab$ and $A$ have exactly two common neighbors, $a$ and one member of $F_A$. The same count works in reverse. An edge of the first matching is a **flip** when it joins $ab$ to $aB$.

Let $y=ab$. The bipartite graph between copies of $N(x)$ and $N(y)$ under equality or adjacency has degree two on both sides, by the common-neighbor counts. Each right vertex supplies an edge on the left. The shared vertices $a,b$ supply the marked edges $aA,bB$. The other twelve supply the twelve different outer labels adjacent to $y$. These edges form a simple two-factor $G_y$ on the fourteen sites.

A triangle component of $G_y$ avoiding both marks corresponds exactly to an induced cube with $x,y$ as antipodes. In the bipartite graph it gives an unmarked six-cycle. No two of its three sites on a side can be adjacent in the original graph, since they already share the root on that side and their joint contact on the other. This proves inducedness, and the six sites of any such cube give an entire component by degree two. In particular if $c$ counts these components at the nonedge then $`\sum c=4C`$. Write $u$ for the number of unmarked eight-cycle components in the bipartite graph, equivalently unmarked four-cycles of $G_y$.

The four sites $a,A,b,B$ are unavailable for these components, so $`3c+4u\le10`$. The number of flips incident to $y$ equals the number $h$ of the two opposite pairs of tips that are adjacent on the square with diagonals $xy,ab$ (here $ab$ in the diagonal name means the pair of anchors). Indeed the tip on $ya$ is the match of $y$ in $F_a$, adjacent to $B$ precisely when this match is $aB$. Consequently $h$ is the same for both diagonals of the square. If $`3c+4u=10`$, the two marked edges must form part of a four-cycle on the remaining sites. The edge with label $ab$ is absent because $y$ has no loop. Thus both flips occur. In this case $h=2$. Conversely at $h=2$ the four marked sites are isolated from the other ten, which cannot split into three triangles and a singleton. So $`c\le2`$ there.

## The two ways to have three cubes

Call the diagonal high when $c=3$ and low otherwise. For a high diagonal the remaining five vertices form a cycle through $a,A,b,B$ and one ordinary point $w$. Since $ab$ cannot be an edge, there are just two possibilities up to exchanging $a,b$. The following triples list the additional edges beside $aA,bB$.

* In type D the edges are $`aw,bw,AB`$. Here $h=0$.
* In type T the edges are $`aB,bw,Aw`$. Here $h=1$.

In type D, the tips on the two edges at $x$ have the common neighbor with label $AB$ adjacent to $y$. The tips at $y$ have $w$ as common neighbor adjacent to $x$. Thus $x,y$ are both marked corners in [Zhang's square-profile argument](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-profiles.md#a-square-cannot-have-a-marked-two-step-path-at-every-corner). That argument excludes four marked corners. Hence the other diagonal is low. This map from D to low diagonals with $h=0$ is injective.

For type T keep $x$ fixed and pass to the row $r=Aw$. Its unique neighbor in $F_a$ is $y=ab$. Thus $r$ cannot be type D, which would have this neighbor at $aW$. If $r$ were type T, a flip at $w$ would require the neighbor $aw$ in $F_a$. The only other possibility is a flip at $A$, in which case the list for type T forces $r$ to meet $bw$. But $r$ and $bw$ already share the two neighbors $w,y$. This proves that $r$ is low. The argument uses all occurrences with a chosen root, so each high diagonal of type T maps twice, once per endpoint.

At any low row the two matchings across the two mate pairs can receive at most one preimage each. Every flip at that row uses up one of these slots, since the preimage described above has disjoint labels from $r$. Thus the capacity per rooted low row is $2-h$.

Let $D,T,H=D+T$ count the indicated high **unordered** diagonals. The two bounds give

```math
D\le N_0-D,\qquad
T\le 2(N_0-D)+N_1-T.
```

For the latter we divided both sides by two for orientations. Together with $`T\le N_1`$ these imply

```math
4H\le 4\min(N_0/2+N_1,N_0+N_1/2)
=3(N-N_2)-\lvert N_0-N_1\rvert.
```

Every low diagonal has $`c\le2`$. It also has $`c+u\le2`$ unless $h=2$, by the ten-site inequality, and always has $`c+u\le3`$. Summing gives $`4C\le 2N+H`$ and $`4C+U\le2N+H+N_2`$, as claimed.

## A simultaneous obstruction in the within-fiber matchings

The union of the fourteen within-fiber matchings is a two-factor on the 84 rows. Each type D row has at least one **low** neighbor in this two-factor. Here is a direct argument.

Suppose $y=ab$ has type D, with its two matched neighbors $z=bw$ and $s=aw$ both high. They already have the two common neighbors $w,y$ and so cannot meet. They cannot be type D either. For example $z$ has matched neighbor $ab$ at $b$, so type D would require its other match to be $wa$. Hence $z$ has a flip at $w$ and its fifth ordinary point is $a$. Similarly $s$ has a flip at $w$ and its fifth point is $b$.

Delete the six sites $a,A,b,B,w,W$. On the eight remaining sites each of $G_y,G_z,G_s$ leaves two triples and a pair from its three triangle components. No edge can occur twice. Indeed $y,z$ already share $b$, $y,s$ already share $a$, and $z,s$ share $w,y$. Consequently the three partitions are pairwise orthogonal, in the sense that any two blocks from different partitions meet in at most one point. None of their blocks contains a mate pair.

Adjoin a ninth site to the short block of each partition. The partitions remain pairwise orthogonal, since the intersection table of each pair was a three-by-three array of ones with a single zero at the short-block intersection. Now take the first two as rows and columns. The third is a Latin square of order three, equivalent by relabeling to addition modulo three (the second row is a derangement of the first and forces the third). Pairs missed by all three partitions are exactly the pairs on the three lines of constant row minus column. After removing the added point the unused pairs induce two triangles and an edge. They cannot contain the four required mate pairs on the eight sites. This is the contradiction.

[The small checker](check.py) replays the five-site alternatives, the eight-site obstruction and the integer consequences. It does not test completions of the 84 rows. [Sources and scope](SOURCES.md).
