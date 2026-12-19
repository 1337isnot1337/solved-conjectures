# The exact large-degree bound and the extremizers at girth at least six

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Stability theorem](STABILITY-THREE.md) · [Regular case at every degree](GIRTH-SIX.md) · [Source screen](SOURCES.md) · [Checks](check_split_planes.py)

## Statement

Write $`w=d^2-d+1`$. A **split** of a vertex replaces it by two adjacent vertices and partitions its incident edges into two nonempty sets, one assigned to each new vertex.

**Theorem.** For all sufficiently large integers $`d`$, a finite simple graph $`G`$ of maximum degree at most $`d`$, girth at least six and line graph diameter at most three satisfies

```math
|E(G)|\le dw+1 .
```

Equality holds precisely when deleting isolated vertices leaves the incidence graph of a projective plane of order $`d-1`$ with one vertex split.

The threshold forcing distant edges in this class is therefore at most $`d^3-d^2+d+2`$, with equality if and only if a plane of order $`d-1`$ exists. In particular it is sharp for $`d-1`$ a prime power. This gives the proposed value of [Cambie et al., Conjecture 1](https://arxiv.org/pdf/2103.11898v2#page=2) under the girth and large-degree restrictions, with a characterization of extremizers. Their subdivision example splits off a single edge. Their multigraph observation on the same page also uses a partition at one vertex. The original unrestricted conjecture is false by [Kumar, Mohar and Pragada](https://arxiv.org/pdf/2607.02698v1#page=9). Even within this girth range the odd graph $`O_4`$ shows that a degree restriction is needed. The theorem does not decide [their Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4).

**Examples.** A split in a plane as above preserves the degree bound, adds one edge and creates no cycle of length less than six. Contracting the new edge in a cycle that uses it gives an old cycle. A cycle avoiding that edge projects to a closed trail in the old graph. For line diameter, suppose the split vertex is a point $`p`$, using duality if necessary. Any two edges away from the new pair have point ends with a common line. For an incidence assigned to one of the new vertices and any other incidence, the line ends either coincide, meet at an unchanged point, or both originally contained $`p`$. In the last case the new vertex on the first edge is within two steps of the second line. Finally for the new edge itself and an incidence at an unchanged point, the old line joining that point to $`p`$ gives a two-step connection. This verifies the construction.

## Two-step sets

Suppose the theorem fails along a sequence $`d\to\infty`$. Discard isolates and take graphs with $`e=|E(G)|\ge dw+1`$ which are not the stated splits. The edge condition gives connectedness and diameter at most four. For each vertex $`x`$ write $`N(x)`$ for its neighbors and $`S_x`$ for the set reached from $`x`$ by a walk of length two, including $`x`$.

Every $`S_x`$ is independent by the absence of 3- and 5-cycles. If $`xy`$ is an edge, $`S_x,S_y`$ are disjoint and their union meets every edge. Indeed some pair of endpoints of any two edges is within distance two. For a one-step connection switch the first endpoint and first traverse its edge. For a zero-step connection use a return walk.

The ends of a simple path of length three do not belong to each other's two-step sets, since otherwise there is an odd closed walk of length five.

There are no 4-cycles, so distinct vertices have at most one common neighbor. In particular

```math
|S_x|=1+\sum_{u\in N(x)}(\deg u-1)\le w .
\tag{1}
```

Also $`|N(y)\cap S_x|\le\deg x`$ if $`y\notin N(x)`$ and $`y\ne x`$, by intersecting $`N(y)`$ with the neighborhoods of the neighbors of $`x`$.

If $`x,y`$ are at distance four then

```math
\deg u\ge\deg y+1\quad(u\in N(x)).
\tag{2}
```

Each $`v\in N(y)`$ must be within two steps of $`u`$ by the edge condition on $`xu,yv`$. Their common neighbors are distinct as $`v`$ varies, by the exclusion of 4-cycles, and different from $`x`$.

In a bipartite graph a vertex of maximum degree reaches its entire side in two steps by (2), giving $`e\le dw`$. We may thus assume nonbipartiteness.

## Locating two large sides

All estimates with $`o(\cdot)`$ below are uniform over the vertices or edges described. Equivalently one can pass to subsequences and choose any sequence of witnesses to a failed estimate.

By the [stability theorem](STABILITY-THREE.md), applicable since there are no 4-cycles and $`e\ge (1-o(1))d^3`$, we have $`e=(1+o(1))d^3`$. There are disjoint sets $`A_0,B_0`$ of sizes $`(1+o(1))d^2`$ with all but $`o(d^3)`$ edges between them and crossing degrees $`(1-o(1))d`$ throughout. In particular $`S_x`$ contains all but $`o(d^2)`$ of its own side for each vertex on these sides, by (1) applied just to crossing edges.

There are no two subsets of the two respective sides, both of sizes bounded below by a positive multiple of $`d^2`$, with no crossing edge between them. Indeed, for $`U\subseteq A_0`$ write $`r_y=|N(y)\cap U|`$ on $`B_0`$. Then

```math
\sum r_y\ge(1-o(1))d|U|,\qquad
\sum r_y^2\le d|U|+|U|^2
```

by the common-neighbor bound. If $`|U|`$ is at least a fixed positive multiple of $`d^2`$, Cauchy–Schwarz now gives $`(1-o(1))d^2`$ nonzero terms.

Even for vertices outside these two sets we have

```math
|S_x\setminus(A_0\cup B_0)|=o(d^2).
\tag{3}
```

To see this, fix $`0\lt\delta\lt1/2`$. Any vertex $`y`$ with a neighbor $`v`$ of degree below $`\delta d`$ satisfies

```math
d(|S_y|+|S_v|)\ge e,\qquad |S_y|\ge(1-\delta-o(1))d^2 .
```

Hence $`y`$ has at most $`(\delta+o(1))d/(1-\delta)`$ such neighbors by (1). This bound holds for every $`y`$. The number of vertices of degree at least $`\delta d`$ outside the two sides is $`o(d^2)`$ by the edge estimate. Counting lower-degree vertices in $`S_x`$ via each neighbor of $`x`$ and then letting $`\delta`$ decrease proves (3).

Label each vertex $`A`$ or $`B`$ according to which of $`A_0,B_0`$ meets $`S_x`$ in more vertices, breaking ties arbitrarily. This gives the original labels on the two large sets. By independence, the crossing estimate and (3), all but $`o(d^2)`$ vertices of $`S_x`$ are in the original set of its label. Write

```math
s_x=|S_x|/d^2,\qquad t_x=\deg x/d.
```

For any edge $`xy`$ we have $`s_x+s_y\ge1-o(1)`$. For equal labels disjointness gives $`s_x+s_y=1+o(1)`$. For different labels the complement of $`S_x\cup S_y`$ is independent, so $`\max(s_x,s_y)=1+o(1)`$ by the crossing estimate.

We claim that

```math
s_x=t_x+o(1),\qquad
|\{y\in N(x):y\text{ has the label of }x\}|=o(d).
\tag{4}
```

For the second assertion, fix $`\delta>0`$. From (1), $`s_v\le t_v+o(1)`$, so all neighbors $`v`$ of $`y`$ have $`t_v\ge1-s_y-o(1)`$. Applying (1) at $`y`$ gives $`s_y\ge t_y(1-s_y)-o(1)`$. Thus $`t_y\ge\delta`$ implies $`s_y`$ bounded away from zero. Such a $`y`$ has no neighbor in the original set of its own label, by disjointness of two-step sets. For these neighbors $`y`$ of $`x`$ of the same label, the sets $`N(y)\setminus\{x\}`$ are disjoint, each of size at least $`\delta d-1`$, and lie in the $`o(d^2)`$ exceptions in $`S_x`$. The remaining low-degree neighbors are bounded as in (3), proving the second assertion. For the first, if $`s_x`$ stays bounded away from one then all but $`o(d)`$ neighbors have the other label and hence have $`s_y=1+o(1)`$. Use (1). If $`s_x\to1`$ the assertion follows from $`s_x\le t_x+o(1)\le1+o(1)`$.

We will repeatedly use the consequence that a vertex of degree $`(1-o(1))d`$ has all but $`o(d)`$ neighbors of degree $`(1-o(1))d`$, by (1) and (4). More precisely one may choose an error tending to zero slowly enough for both bounds.

## Edges of a single label

We first show that **at most one** edge of equal labels can have both normalized degrees bounded away from zero along a subsequence. More precisely, there cannot be two distinct sequences of such edges along the same subsequence, distinct in each graph.

Consider one such edge $`ab`$ with label $`A`$. Pass to a subsequence with $`t_a\to\alpha`$ and $`t_b\to1-\alpha`$, where $`0\lt\alpha\lt1`$. At either end all neighbors of label $`B`$ have normalized degrees tending uniformly to one. Those of label $`A`$ have normalized degrees tending to the complementary fraction, by (4). In particular a vertex of label $`B`$ with normalized degree bounded away from zero can lie in $`S_a`$ only via an $`A`$-neighbor of $`a`$. A middle vertex of label $`B`$ would have normalized degree tending to one and could not be adjacent to it. The same applies at $`b`$.

Every vertex $`x`$ of label $`A`$ with normalized degree bounded away from zero belongs to $`S_a\cup S_b`$. Otherwise all its neighbors lie in that union. By the low-degree bound used in (3) and by (4), at least a positive multiple of $`d`$ of them have label $`B`$ and normalized degree bounded away from zero. They would have to be neighbors of one of the $`o(d)`$ neighbors of $`a,b`$ of label $`A`$. Each supplies at most one since it is different from $`x`$, a contradiction.

There cannot be an edge with both labels $`B`$ and both normalized degrees bounded away from zero. A common neighbor of an end of this edge and an end of $`ab`$ would have to have normalized degree tending to one by one adjacency and bounded away from one by the other. This would violate the line diameter condition.

Nor can two such edges $`ab,ac`$ share an end. On vertices of label $`A`$ of normalized degree bounded away from zero, $`S_b`$ and $`S_c`$ coincide, since both are complementary to $`S_a`$ there. Choose a neighbor $`p`$ of $`c`$ of label $`B`$ which is not a neighbor of $`b`$, possible by (4) and the absence of 4-cycles. Almost all of its $`(1-o(1))d`$ neighbors have label $`A`$ and normalized degree tending to one. These belong to $`S_c`$, hence to $`S_b`$, contradicting $`|N(p)\cap S_b|\le\deg b`$.

Finally let $`ab,cf`$ be disjoint edges of this kind with label $`A`$. We may suppose $`c\in S_a`$. A common neighbor $`p`$ of $`c,a`$ has label $`B`$ by the shared-end case. For each neighbor $`q`$ of $`b`$ of label $`B`$, the path $`pabq`$ has length three, so $`q\notin S_p`$. We can choose $`q`$ with

```math
q\notin N(c)\cup S_c,\qquad |N(q)\cap S_p|=o(d).
\tag{5}
```

Indeed there are $`((1-\alpha)+o(1))d`$ choices initially. At most one lies in $`N(c)`$. Any in $`S_c`$ must be adjacent to $`f`$ by the shared-end case and the label rule for a middle vertex, excluding at most one more. The sets $`N(q)\setminus\{b\}`$ are disjoint subsets of $`S_b`$, and $`|S_b\cap S_p|=o(d^2)`$ since the labels differ. This proves (5) by averaging.

Now the edges $`pc`$ and $`qr`$ for every $`r\in N(q)`$ require $`N(q)\subseteq S_p\cup S_c`$. But $`\deg q=(1-o(1))d`$ and $`|N(q)\cap S_c|\le\deg c`$, which is bounded away from $`d`$ by a fixed fraction. This is impossible, proving the assertion.

## Removing the vertices of small degree temporarily

Pass to a subsequence on which either there is one edge $`ab`$ as above, or the smaller normalized degree on every equal-label edge tends uniformly to zero. In the former case this uniform statement holds for all the other equal-label edges by what we just proved. To make the selection explicit, maximize the smaller normalized degree over equal-label edges, taking zero for an empty collection, and pass to a convergent subsequence.

Choose a cutoff $`\eta\to0`$ larger than the maximum of the smaller normalized degrees on the remaining equal-label edges. Vertices of degree at most $`\eta d`$ have only neighbors of degree $`(1-o(1))d`$ by (4), and so are independent. If all neighbors of one such vertex have the same label, assign it the opposite label. Otherwise put it in a set $`Z`$, temporarily removed. The resulting graph $`H=G-Z`$ has parts $`A,B`$ given by the labels and only crossing edges, except possibly $`ab`$ inside $`A`$. Write $`N_H`$ for neighborhoods there. For $`z\in Z`$ write

```math
A_z=N(z)\cap A,\qquad B_z=N(z)\cap B .
```

These are nonempty sets of size $`o(d)`$ consisting of vertices of degree $`(1-o(1))d`$. The original sets $`A_0,B_0`$ remain on their respective sides.

### If the edge $`ab`$ exists

No vertex of $`Z`$ is adjacent to $`a`$ or $`b`$. Suppose $`z\in Z`$. Comparing $`ab`$ with an edge from $`z`$ to $`B_z`$ shows that some $`p\in B_z`$ is adjacent to $`a`$ or $`b`$. Indeed a common neighbor of $`z`$ and $`a`$ or $`b`$ must be such a $`p`$. A vertex of $`B_z`$ in $`S_a`$ or $`S_b`$ must itself be adjacent to the other end of $`ab`$. Interchange $`a,b`$ if needed so that $`p\sim a`$.

As in (5), choose $`q\in N_H(b)\cap B`$ with $`q\notin S_z`$ and $`|N(q)\cap S_p|=o(d)`$. To exclude $`S_z`$ we need remove only $`o(d)`$ candidates, since each would have to be adjacent to a member of $`A_z`$, each sharing at most one neighbor with $`b`$. Again $`q\notin S_p`$ by the three-edge path, so the edges $`pz`$ and $`qr`$ for $`r\in N(q)`$ require $`N(q)\subseteq S_p\cup S_z`$. We have $`|N(q)\cap S_z|=o(d)`$ as well, since $`|N(q)\cap S_z|\le\deg z`$ when $`q\notin N(z)`$, and we can also exclude the $`o(d)`$ members of $`N(z)`$ when choosing $`q`$. This contradicts $`\deg q=(1-o(1))d`$. Therefore $`Z`$ is empty.

Let $`D`$ be the number of vertices of $`B`$ adjacent to $`a`$ or $`b`$. Every other vertex of $`A`$ is adjacent to exactly one of these $`D`$ vertices. Uniqueness follows from girth. A vertex missing them all would be outside $`S_a\cup S_b`$, forcing all its neighbors into this union, whose intersection with $`B`$ consists of precisely those $`D`$ vertices.

Take $`q\in B_0`$ outside these $`D`$ vertices. It shares a neighbor with each of the $`D`$ vertices. Otherwise the distance to one of them is four, since a three-edge path between vertices of $`B`$ would require both to be incident to the split pair. This contradicts (2), as one of $`a,b`$ would then have degree greater than $`\deg q`$. These common neighbors are distinct by the preceding paragraph, proving $`D\le d`$. Thus

```math
|A|-2\le D(d-1),\qquad e\le d(|A|-2)+D+1\le dw+1 .
```

Equality is necessary. In particular $`D=d`$, $`|A|=w+1`$ and all points of $`A\setminus\{a,b\}`$ have degree $`d`$. Every two of those points share a neighbor. A three-edge path would have to use $`ab`$ at an end, and distance four is excluded by (2). Contract $`ab`$ to one point. The result has $`w`$ points of degree $`d`$, each pair on a common line, where the vertices of $`B`$ are the lines. At each point the $`d`$ lines cover $`w-1=d(d-1)`$ other points, so all have size $`d`$ and there are no repetitions. Counting incidences gives $`w`$ lines, and the same count through the points of one line shows it meets every other line exactly once. This is a projective plane, contradicting the choice of graphs.

## When all edges of $`H`$ cross

Now assume $`ab`$ is absent. The set $`Z`$ is nonempty by nonbipartiteness. Call the vertices in $`H`$ adjacent to $`Z`$ special and the others ordinary. For $`a\in A`$ put $`V_a=S_a\cap B`$. This set consists exactly of the vertices sharing a neighbor in $`Z`$ with $`a`$.

### A special vertex belongs to only one group

For any $`z\in Z`$ and $`a\in A_z`$ we claim

```math
V_a=B_z .
\tag{6}
```

Suppose $`p\in V_a\setminus B_z`$. Every $`u\in N_H(p)`$ lies outside $`S_a`$ by a three-edge path through a common neighbor of $`p,a`$ in $`Z`$. At most $`|B_z|`$ such $`u`$ are adjacent to a member of $`B_z`$, by the common-neighbor bound. All remaining $`u`$ also lie outside $`S_z`$. The edge $`az`$ then forces

```math
N_H(u)\subseteq V_a\cup N_H(A_z),
\tag{7}
```

where a set argument denotes the union of the neighborhoods. At most $`|A_z|`$ members of $`N_H(u)`$ can lie in $`N_H(A_z)`$ since $`u\notin A_z`$. The vertex $`p`$ has degree $`(1-o(1))d`$ and all but $`o(d)`$ of its neighbors have degree $`(1-o(1))d`$. Each loses only $`o(d)`$ neighbors on removing $`Z`$ by the low-degree bound in (3). The sets $`N_H(u)\setminus\{p\}`$ are disjoint as $`u`$ ranges over its neighbors in $`H`$. Thus (7) would put $`(1-o(1))d^2`$ vertices into $`V_a`$. Yet $`a`$ has only $`o(d)`$ neighbors in $`Z`$, each of degree $`o(d)`$. This proves (6), as well as its counterpart with the sides exchanged.

If two distinct vertices of $`Z`$ shared a neighbor $`a\in A`$, they would therefore also share a neighbor in $`B`$, a forbidden 4-cycle. The same holds starting in $`B`$. Thus all special vertices have exactly one neighbor in $`Z`$.

We record a consequence. For $`a\in A_z`$ and any $`u\in A`$ outside $`S_a\cup N_H(B_z)`$, we have (7) again, now with $`V_a=B_z`$ disjoint from $`N_H(u)`$. Therefore

```math
\deg_H u\le |A_z|=o(d).
\tag{8}
```

In particular such a vertex cannot be special.

### At most two vertices were removed

Take distinct $`z,t\in Z`$. There is an edge of $`H`$ between $`A_z`$ and $`B_t`$. Indeed compare edges $`za,tb`$ with $`a\in A_z,b\in B_t`$. Neither $`z,t`$ nor $`a,b`$ share a neighbor by the disjointness and (6). One of the other two cross pairs must share a neighbor, giving the desired edge.

Fix such an edge $`ac`$ with $`a\in A_z,c\in B_t`$. Every $`u\in A_t`$ lies outside $`S_a`$ by the path $`actu`$. So (8) forces every member of $`A_t`$ to have a neighbor in $`B_z`$. By exchanging sides and interchanging $`z,t`$, every member of $`B_z`$ has a neighbor in $`A_t`$. No vertex can have two neighbors in one of these groups by the 4-cycle exclusion. This gives a perfect matching between $`A_t`$ and $`B_z`$, and likewise between $`A_z`$ and $`B_t`$. A third removed vertex $`r`$ is impossible, since any member of $`B_r`$ would supply a common neighbor of a vertex of $`A_z`$ and a vertex of $`A_t`$. The same path argument for each $`a\in A_z`$, using its matched vertex in $`B_t`$, excludes this.

### Recovering the plane by counting deficits

Put $`a_z=|A_z|`$, $`b_z=|B_z|`$ and $`a_*=\sum_{z\in Z}a_z`$, $`b_*=\sum_{z\in Z}b_z`$. Since $`|Z|\le2`$, these totals are $`o(d)`$. We have

```math
e=\sum_{x\in A}\deg x+b_*=\sum_{y\in B}\deg y+a_* .
\tag{9}
```

First, some ordinary vertex has degree $`d`$. Choose an ordinary vertex $`x`$ of largest degree $`D`$ among ordinary vertices of **both** sides, say $`x\in A`$. Such vertices exist by the sizes of $`A_0,B_0`$. If another ordinary vertex $`y\in A`$ lies outside $`S_x`$ then it has distance four from $`x`$. Indeed a three-edge path between vertices of the same side must have a member of $`Z`$ adjacent to one of its ends. By (2), all neighbors of $`y`$ have degree greater than $`D`$ and hence are special. Counting the degrees in $`A`$ using (9), we get

```math
e\le d(1+D(d-1))+d(a_*+b_*)+b_*.
```

Here the first term covers $`S_x`$ by (1), the second covers special vertices in $`A`$ and edges from other missed vertices to special vertices of $`B`$. If $`D\le d-1`$ the right side is at most $`dw-d(d-1)+o(d^2)`$, impossible.

For this degree-$`d`$ vertex all ordinary vertices of $`A`$ lie in $`S_x`$, so $`|A|\le w+a_*`$. By (9) the total deficit $`\sum_{v\in A}(d-\deg v)`$ is $`o(d^2)`$. Consequently all but $`o(d^2)`$ vertices in $`A`$ have degree $`d`$. Choose an ordinary one of degree $`d`$ with no special neighbor, possible since the special vertices have only $`o(d^2)`$ incident edges. It has no three-edge path to another vertex of $`A`$ even if the latter is special, and no vertex is at distance four from it. Its two-step set thus contains all of $`A`$. We conclude $`|A|=w`$ using (1) and (9), since $`b_*=o(d)`$. Moreover all its neighbors have degree $`d`$ by equality in (1). They are ordinary, so repeating the argument with a full-degree ordinary vertex of $`B`$ gives $`|B|=w`$.

Now by (9) the total deficit in each side is $`o(d)`$. Every ordinary vertex has degree $`d`$. Otherwise by (1) it misses at least $`d-1`$ vertices of its own side in two steps, whereas it reaches every ordinary vertex of degree $`d`$ there by (2) and the path argument. There are only $`o(d)`$ exceptions to being ordinary of degree $`d`$.

Finally for $`a\in A_z`$ the sets $`S_a\cap A`$ and $`N_H(B_z)`$ are disjoint by the three-edge paths through $`z`$, and together cover $`A`$ by (8). With $`\delta_v=d-\deg v`$, their sizes give

```math
w=a_z+(d-1)(d-1-\delta_a+b_z)
-\sum_{v\in N_H(a)\cup B_z}\delta_v .
```

Indeed the first set contains $`A_z`$ and the other points on lines through $`a`$ in $`H`$. The second counts all points on the lines in $`B_z`$. These lines are pairwise disjoint in $`H`$ by girth. Thus

```math
(d-1)(b_z-1-\delta_a)
=1-a_z+\sum_{v\in N_H(a)\cup B_z}\delta_v=o(d).
```

Integrality gives $`\delta_a=b_z-1`$. Likewise $`\delta_b=a_z-1`$ for $`b\in B_z`$.

Fill in all pairs $`A_z\times B_z`$ as incidences of $`H`$ for each $`z\in Z`$. These pairs are absent by girth and the groups are disjoint. We now have a $`d`$-regular bipartite graph on two sets of size $`w`$. Any two ordinary points already shared a line. For a point $`a\in A_z`$, its two-step set in the new graph covers $`S_a\cap A`$ and $`N_H(B_z)`$, hence all points. This is a projective plane by the same count as before. Two removed vertices would give a 4-cycle using two oppositely directed group matchings and two filled incidences. More explicitly take edges $`ac`$ from $`A_z`$ to $`B_t`$ and $`ub`$ from $`A_t`$ to $`B_z`$ and use the added $`ab,uc`$. So there is only one $`z`$. Since the filled rectangle has no 4-cycle, one of $`A_z,B_z`$ is a singleton. Undoing the filling splits the vertex of that singleton. This last contradiction proves the theorem.

## Scope and verification

The proof is asymptotic and gives no explicit starting degree. It uses the written [stability theorem](STABILITY-THREE.md). The [finite checks](check_split_planes.py) exercise the construction, hypotheses and reconstruction counts, independently of the asymptotic argument. The [bounded source screen](SOURCES.md) was extended on 12 December 2026 with searches for subdivisions and splits of incidence graphs, the exact girth-six bound, line diameter three and the two papers cited above. The examples and original bound are credited above. No previous proof of this restricted large-degree classification surfaced. This is a written partial result by OpenAI Codex for Cinna Davis's collection, without independent mathematical review or Lean verification.
