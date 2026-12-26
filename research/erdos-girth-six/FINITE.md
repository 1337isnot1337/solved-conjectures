# The exact edge maximum at girth six under the induced condition

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`I(n)`$ be the largest number of edges in a finite simple undirected graph $`G`$ on $`n`$ vertices of girth at least six in which **every nonempty proper induced subgraph has a vertex of degree at most two**. A forest has infinite girth. The condition places no lower bound on $`\delta(G)`$, the minimum degree of the host.

**Theorem.** For $`n\ge 10`$,

```math
I(n)=
\begin{cases}
2n-7 & n\in\{14,20,22\}\ \text{or}\ n\ge 24,
\\ 2n-8 & n\in\{10,11,12,13,15,16,17,18,19,21,23\}.
\end{cases}
```

Thus 24 is the least order from which $`I(n)=2n-7`$ always holds. All the constructions below have girth exactly six. Those attaining $`2n-7`$ have minimum degree three.

P. Erdős, R. Faudree, A. Gyárfás and R. H. Schelp raised the question of infinitely many orders at $`2n-7`$ in *Cycles in graphs without proper subgraphs of minimum degree 3*, Ars Combinatoria **25B** (1988), p. 199, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5>. Their cycle-length conjecture on p. 195 concerns $`2n-2`$ edges, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=1>.

The induced condition tests all subgraphs on fewer vertices, since taking the induced graph on a given vertex set can only increase degrees. It permits a spanning subgraph of minimum degree three obtained by deleting edges. For instance, in the authors' Example 5 on $`5t`$ vertices, the inner five-cycle has vertices of degree $`t+1`$ and the outer vertices are cubic. For $`t\ge3`$ deleting one inner edge leaves minimum degree three. See <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4> and the discussion by L. Narins, A. Pokrovskiy and T. Szabó, <https://arxiv.org/pdf/1408.5289#page=3>.

Forbidding a smaller induced subgraph of minimum degree exactly three gives the same condition. Starting with minimum degree greater than three, delete vertices until the minimum first reaches three. Each surviving degree falls by at most one per deletion, so this value cannot be skipped.

The companion paper <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/PROOF.md> treats both readings of “proper subgraph.” We include its edge bound and path constructions here so that the proof of the formula for $`I(n)`$ is self-contained. For the exclusions we count vertices near an edge and examine what happens when we delete a component of the graph induced by the vertices of degree three.

## 1. The edge bound

A graph is **2-degenerate** if we can delete all its vertices one by one, each of current degree at most two. Equivalently, every nonempty induced subgraph has a vertex of degree at most two. For one direction take its first deleted vertex, and for the other apply the condition repeatedly. In particular, every proper induced subgraph of $`G`$ is 2-degenerate.

We use the deletion argument of Erdős, Faudree, Gyárfás and Schelp, Lemma 1 and Theorem 3, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4>.

**Lemma.** A 2-degenerate graph of girth at least six on $`s\ge9`$ vertices has at most $`2s-8`$ edges.

**Proof.** On seven vertices there are at most seven edges. A forest has at most six. A shortest cycle has no chord, and the vertex outside a six-cycle can have at most one neighbour on it, since any two cycle vertices have distance at most three along the cycle. Equality gives a seven-cycle or a six-cycle with a leaf.

On nine vertices delete twice, losing at most four edges in total. Eleven edges would require equality at seven followed, in reverse order, by two insertions, each joining a new vertex to two old vertices. Such a pair must have distance at least four before insertion, since a shorter path would close a cycle of length at most five. A seven-cycle has no such pair. In the other case the only pair is the leaf and the cycle vertex opposite its neighbour. Inserting there gives three internally disjoint paths of length three with common ends. Any two vertices now lie together on a six-cycle, so the second insertion is impossible. This gives at most ten edges at nine. Deletion down to nine gives the bound for every $`s\ge9`$. ∎

For $`n\ge10`$, we have $`\delta(G)\le3`$, since otherwise deletion of any one vertex would leave minimum degree at least three. Delete a vertex of minimum degree and apply the lemma to obtain

```math
m=e(G)\le\delta(G)+2(n-1)-8\le2n-7.
```

Suppose until Section 5 that $`m=2n-7`$. Then $`\delta(G)=3`$ and

```math
\sum_{v\in V(G)}(d(v)-3)=2m-3n=n-14.
```

This already excludes orders 10 through 13.

## 2. Three counts at equality

Call a vertex **cubic** if its degree in $`G`$ is three and **high** if its degree is at least four. Write $`T`$ and $`H`$ for the subgraphs induced by the cubic and high vertices, respectively. Put $`h=|V(H)|`$, $`f=e(H)`$ and let $`c`$ be the number of components of $`T`$. We use $`d(v)`$ for degree in $`G`$ and $`d_H(v)`$ for degree in $`H`$.

### Cubic components

For $`n>14`$ there is a high vertex. Delete any component $`C`$ of $`T`$. All remaining cubic vertices keep their three neighbours. The remaining induced graph is nonempty because it contains all high vertices. It has a vertex of degree at most two, necessarily a high vertex $`z`$ of the original graph. Thus $`z`$ lost at least $`d(z)-2`$ neighbours. Any two neighbours of $`z`$ in $`C`$ have distance at least four within $`C`$. Thus every component of $`T`$ has at least five vertices. In particular, **every cubic vertex has a cubic neighbour**.

The sum of the degrees in $`G`$ of the high vertices is $`3h+n-14`$. Subtracting this from $`m`$ and adding back $`f`$ gives $`e(T)=n+7-3h+f`$. Each component of order $`s`$ has at least $`s-1`$ edges, so

```math
2h-7-f=|V(T)|-e(T)\le c\le\left\lfloor\frac{n-h}{5}\right\rfloor .
\qquad (1)
```

Equality on the left holds precisely when every component is a tree.

### Around a vertex

Let $`N(x)`$ and $`N_2(x)`$ be the vertices at distances one and two from $`x`$. No triangle or four-cycle occurs, so the neighbours of $`x`$ lead to distinct second neighbours and

```math
|N_2(x)|=\sum_{u\in N(x)}(d(u)-1)\ge2d(x).
\qquad (2)
```

An edge between second neighbours would give a triangle if they came from the same neighbour, and a five-cycle otherwise. Hence $`\{x\}\cup N_2(x)`$ is independent. Its degree sum counts each incident edge once, giving

```math
m\ge d(x)+3|N_2(x)|\ge7d(x).
\qquad (3)
```

When $`m=7d(x)`$, all first and second neighbours are cubic, and every edge meets this independent set. The set and its complement form a bipartition.

### Around an edge

From an edge $`uv`$, take every other neighbour of each end, then all neighbours of each of these vertices except its parent. The resulting tree has

```math
2+3(d(u)+d(v)-2)
+\sum_{w\in (N(u)\cup N(v))\setminus\{u,v\}}(d(w)-3)
\qquad (4)
```

vertices. Indeed, each first neighbour $`w`$ contributes itself and $`d(w)-1`$ children. The positions are distinct. The tree distance between any two positions is at most five. If two positions represented the same vertex, take such a pair at minimum distance. The path between them would give a cycle of length at most five, since the construction never immediately reverses an edge. The tree colouring works on the entire induced subgraph on these vertices. An extra edge between vertices of the same colour would close a cycle along a tree path of even length at most four. In particular, if the tree fills $`G`$, then $`G`$ is bipartite. If it omits just one vertex, every odd cycle contains that vertex.

## 3. Orders 15 through 19 and order 21

At orders 15 through 19, (3) gives $`d(v)\le4`$. Hence $`h=n-14`$ and there are fourteen cubic vertices. By (4), an edge from a high vertex needs at least 17 vertices, or at least 20 if both ends are high. This excludes 15 and 16 and gives $`f=0`$ through order 19.

**Order 17.** The tree at an edge from a high vertex fills the graph. Each part of the bipartition has degree sum 27, hence size at most nine. The sizes are eight and nine, and all nine vertices of the larger part are cubic. A high vertex in the smaller part needs at least eight other vertices in its own part by (2), an impossibility.

**Order 18.** The four high vertices send sixteen edges to fourteen cubic vertices. Two high vertices thus share a neighbour. On the edge from one of them to that neighbour the other contributes an extra vertex in (4), giving at least $`17+1=18`$ vertices. So $`G`$ is bipartite. Each part has degree sum 29, hence size nine with two high vertices.

The two high vertices in one part share exactly one neighbour $`u`$. Indeed, by (2) each reaches all eight other vertices of its part in two steps, and two common neighbours would give a four-cycle. Their eight incidences therefore cover all seven opposite cubic vertices. The third neighbour $`v`$ of $`u`$ is cubic. If $`v`$ had a further cubic neighbour $`w`$, then $`w`$ and $`u`$ would share one of the two high neighbours as well as $`v`$, a four-cycle. Thus $`u,v`$ form a whole component of $`T`$, contradicting the five-vertex minimum.

**Order 19.** Here $`h=5`$ and $`f=0`$, so (1) requires at least three components on fourteen cubic vertices.

**Order 21.** If some vertex $`x`$ has degree five, then $`m=35=7d(x)`$. By (3) one part consists of $`x`$ and ten cubic second neighbours. In the other part of size ten, no vertex can have degree five by (2). Five vertices are the cubic neighbours of $`x`$. The other five must all have degree four to give degree sum 35. Each second neighbour of $`x`$ sees just one first neighbour, since four-cycles are forbidden. Thus $`T`$ consists of five disjoint three-vertex paths, which is impossible.

Otherwise (3) gives maximum degree four, so $`h=7`$ and (1) gives $`f\ge5`$. On every edge $`uv`$ of $`H`$, (4) gives

```math
20+(d_H(u)-1)+(d_H(v)-1)\le21.
```

Hence the maximum degree in $`H`$ is at most two, and every neighbour of a vertex of degree two in $`H`$ has degree one there. The components have at most three vertices each and are trees. Seven vertices then give at least three components and at most four edges, a contradiction.

## 4. Why 23 is impossible

Now $`m=39`$, so (3) gives maximum degree at most five. The excess over degree three is nine. Thus there are $`9-h`$ vertices of degree five and $`2h-9`$ of degree four, with $`5\le h\le9`$. By (4), two degree-five vertices cannot be adjacent. An edge with degrees five and four uses all 23 vertices in (4), so it forces bipartiteness and neither end has any other high neighbour.

There are at most eighteen cubic vertices, so (1) gives

```math
f\ge2h-10,\qquad
f\ge9\ \text{if }h=9
\qquad (5)
```

since $`h=9`$ leaves only fourteen cubic vertices.

### When there are three cubic components

Suppose $`5\le h\le8`$ and $`f=2h-10`$. Both inequalities in (1) are equalities, so $`T`$ consists of three trees of order at least five. A high vertex cannot have three neighbours in one such tree of order at most six. Their three pairwise distances would sum to at least twelve, but that sum is twice the number of edges of the smallest subtree containing them, at most ten. Each edge of this subtree separates one of the three vertices from the other two.

If such a component has order five it must be a path. Indeed, a high vertex $`z`$ that falls below degree three when the component is deleted must have two neighbours at distance at least four in the tree. These are the endpoints. Only one high vertex can use both endpoints, since two would give a four-cycle. Losing just those two neighbours takes $`z`$ below degree three, so $`d(z)=4`$. The path sends $`3\cdot5-2\cdot4=7`$ edges to $`H`$. Apart from the two to $`z`$, they go to five distinct high vertices. None of these five is adjacent to $`z`$. Each path vertex is within distance two of an endpoint, so such an adjacency would close a cycle of length at most five.

We will use the following consequences whenever $`f=2h-10`$.

* **$`h=5`$.** A five-vertex path would require six high vertices. Thus the eighteen cubic vertices split as $`6,6,6`$. Since three neighbours in one tree are impossible, the unique degree-four vertex must lose two neighbours on deletion of each tree. It cannot supply six edges.
* **$`h=6`$.** Seventeen cubic vertices force a five-vertex component. The five distinct high vertices other than $`z`$ exhaust the rest of $`H`$. Thus **some degree-four vertex is isolated in $`H`$**.
* **$`h=7`$.** The sizes are $`5,5,6`$. A degree-five vertex has at most $`1+1+2=4`$ cubic neighbours, since only a degree-four vertex can use both ends of a five-vertex component. Thus **each degree-five vertex has a high neighbour**.
* **$`h=8`$.** The sizes are $`5,5,5`$. The degree-five vertex has at most three cubic neighbours and at most one high neighbour, which is impossible.

### If the graph is nonbipartite

All degree-five vertices are isolated in $`H`$. For an edge $`uv`$ of $`H`$, (4) gives

```math
20+(d_H(u)-1)+(d_H(v)-1)\le22,
```

since the induced graph on the tree vertices is bipartite. Thus $`d_H(u)+d_H(v)\le4`$. Among the $`k=2h-9`$ vertices of degree four in $`G`$, the components in $`H`$ are paths, cycles or copies of $`K_{1,3}`$, counting an isolated vertex as a path. Indeed, a vertex of degree three in $`H`$ has only leaves as neighbours, and larger degree there is impossible. Therefore $`f\le k`$, with equality only for a union of cycles on all $`k`$ vertices.

For $`h\le7`$ we have $`k\le5`$, so no cycle fits and $`f\le k-1=2h-10`$. Equality follows from (5). The preceding three-tree argument excludes $`h=5`$. At $`h=6`$ the two edges on three degree-four vertices leave none isolated, and at $`h=7`$ both degree-five vertices are isolated. These contradict the respective requirements above. At $`h=8`$ the same argument excludes $`f=6`$. We are left with $`h=8,f=7`$ or $`h=9,f=9`$. In each case all $`k`$ vertices lie on one cycle, since two would need at least twelve vertices.

**The seven-cycle.** Each cycle vertex has two cubic neighbours. These fourteen neighbours are distinct because any two cycle vertices have cycle distance at most three. Of the fifteen cubic vertices, five are neighbours of the degree-five vertex $`x`$. At least four of these five are among the fourteen. They lead to distinct cycle vertices, or there would be a four-cycle through $`x`$. Four vertices on a seven-cycle include two consecutive ones. The edge between these two, their two cubic neighbours leading to $`x`$, and $`x`$ itself give a five-cycle.

**The nine-cycle.** Its vertices send eighteen edges to fourteen cubic vertices. Some cubic vertex $`w`$ therefore meets two cycle vertices. Their cycle distance must be four, so label them 0 and 4 in cyclic order $`0,1,\ldots,8`$. The tree in (4) at the edge joining 6 to 7 has exactly 22 vertices, since the only other high neighbours of its ends are 5 and 8. It contains $`4,5,6,7,8,0`$. The omitted vertex must lie on the odd nine-cycle, hence among $`1,2,3`$. But the odd cycle $`4,5,6,7,8,0,w,4`$ avoids all three, a contradiction.

### If the graph is bipartite

Each part has degree sum 39, so the sizes are $`10,13`$ or $`11,12`$. In the former case the thirteen vertices are cubic, and by (2) the ten-vertex part has no degree-five vertex. Its degree sum forces nine degree-four vertices and just one cubic vertex. This one vertex cannot give all thirteen opposite vertices a cubic neighbour.

Call the eleven vertices in the remaining case **points** and the twelve **lines**, identifying each line with the set of points adjacent to it. Two lines have at most one point in common. Let $`p,q`$ be the numbers of degree-five points and lines. By the two degree sums the numbers of degree-four points and lines are $`6-2p`$ and $`3-2q`$. In particular

```math
0\le p\le3,\qquad 0\le q\le1,\qquad h=9-p-q.
```

On a side of size $`a`$, (2) gives $`\sum_{u\in N(v)}(d(u)-1)\le a-1`$ for each vertex $`v`$ there. Each neighbour contributes at least two and a high neighbour at least three. A degree-five point thus has only cubic neighbours, and a degree-four point lies on at most two high lines. A degree-five line has at most one high point. A degree-four line has at most three high points.

If a degree-four line contains three high points, they must all have degree four and its fourth point is cubic, since $`3+3+3+2=11`$. It meets all eleven other lines. This is impossible when $`p>0`$. A degree-five point lies off this line, and its five lines would have to meet the four-point line at five different points. Two coincident intersections would give two common points on a pair of lines.

For $`p+q>0`$, the table counts the edges of $`H`$ by their ends on the indicated side. The lower bound comes from (5).

| $`(p,q)`$ | $`h`$ | Lower bound on $`f`$ | Upper bound on $`f`$ |
|---|---:|---:|---|
| $`(1,0)`$ | 8 | 6 | Three degree-four lines give $`3\cdot2=6`$. |
| $`(0,1)`$ | 8 | 6 | The two high lines give $`3+1=4`$. |
| $`(2,0)`$ | 7 | 4 | Only two degree-four points contribute, giving $`2\cdot2=4`$. |
| $`(1,1)`$ | 7 | 4 | The two high lines give $`2+1=3`$. |
| $`(3,0)`$ | 6 | 2 | No degree-four point, so $`f=0`$. |
| $`(2,1)`$ | 6 | 2 | The two degree-four points contribute at most one each, as shown below. |
| $`(3,1)`$ | 5 | 0 | No degree-four point, so $`f=0`$. |

For $`(2,1)`$ there is just one degree-four line and one degree-five line. A high point on the degree-five line cannot lie on another high line by (4). Thus $`f\le2`$, and equality requires both degree-four points to lie on high lines. Since the degree-five line takes at most one high point, the degree-four line also has a high neighbour. All three degree-four vertices then have high neighbours, contradicting the requirement for $`h=6`$. In the other rows with matching bounds, the cases $`h=8`$ and $`h=5`$ are already impossible, while for $`h=7`$ both degree-five points are isolated in $`H`$, also impossible.

### Six high points and three high lines

It remains to treat $`p=q=0`$. Now $`h=9`$ and $`f\ge9`$, so each of the three high lines $`S_1,S_2,S_3`$ contains three high points and meets every other line.

Their nine high incidences use at most six high points. A high point on $`t\ge1`$ of the three lines accounts for $`t-1`$ incidences beyond its first and uses $`\binom{t}{2}\ge t-1`$ pairs of lines, with strict inequality for $`t=3`$. At least three incidences beyond first uses are needed, and only three pairs are available. Hence all six high points occur, no point lies on all three lines, and the three pairwise intersections are distinct high points. For $`\{i,j,k\}=\{1,2,3\}`$ write

```math
\{D_i\}=S_j\cap S_k,\qquad S_i=\{D_j,D_k,a_i,b_i\},
```

where $`a_i`$ is high and $`b_i`$ cubic. The three $`b_i`$ are distinct. The two points $`x,y`$ outside the union are both cubic.

The two remaining lines on $`D_i`$ are cubic. Each already meets $`S_j,S_k`$ at $`D_i`$, so it must meet $`S_i`$ at $`a_i`$ or $`b_i`$ and take its third point from $`x,y`$. The two lines use each choice once in each pair, since their only common point is $`D_i`$. This gives six different lines, as any two $`D_i`$ already share a high line. These six lines exhaust the degrees of $`x,y`$.

The three remaining lines each take one of $`a_i,b_i`$ for each $`i`$, since each meets all three high lines. Each $`b_i`$ has one incidence left, and each remaining line needs a cubic neighbour. Thus these lines are exactly

```math
F_i=\{b_i,a_j,a_k\}\qquad(\{i,j,k\}=\{1,2,3\}).
```

If none of the three lines through $`x`$ uses a $`b_i`$, then $`x`$ and those three lines form a cubic component of order four. The same holds for $`y`$. Since the three choices of $`b_i`$ split between $`x`$ and $`y`$, we can rename the points and indices so that only $`b_1`$ is used at $`x`$.

Retain the seven points $`D_1,D_2,D_3,a_2,a_3,b_1,x`$ and the following seven lines. Their incidences with the retained points are

| Line | Retained points |
|---|---|
| $`S_1`$ | $`D_2,D_3,b_1`$ |
| $`S_2`$ | $`D_1,D_3,a_2`$ |
| $`S_3`$ | $`D_1,D_2,a_3`$ |
| Through $`x,D_1`$ | $`x,D_1,b_1`$ |
| Through $`x,D_2`$ | $`x,D_2,a_2`$ |
| Through $`x,D_3`$ | $`x,D_3,a_3`$ |
| $`F_1`$ | $`b_1,a_2,a_3`$ |

Every line has three points and every point occurs three times. We have found a proper induced cubic subgraph on fourteen vertices. This final contradiction excludes order 23.

## 5. Examples at 14, 20, 22, 24 and 25

We use a simple observation throughout the constructions. If a nonempty subgraph $`J`$ of minimum degree at least three contains a vertex of degree three in the host, it contains all three neighbours of that vertex. Thus if $`S`$ consists of cubic vertices, $`G[S]`$ is connected and $`G-S`$ is 2-degenerate, then $`J`$ must meet $`S`$ and hence contain $`S`$ and all its neighbours. See also the proof of Theorem 4.1 of Narins, Pokrovskiy and Szabó, <https://arxiv.org/pdf/1408.5289#page=16>.

### The starting graph

Use points $`P_i`$ and lines $`L_j`$ with indices modulo seven. Join $`L_j`$ to the three points indexed by $`j,j+1,j+3`$. The ordered differences of distinct elements of $`\{0,1,3\}`$ give each nonzero residue once. Hence every pair of points has exactly one common line, and every pair of lines has exactly one common point. This is the Heawood graph, a connected cubic bipartite graph with 21 edges and no four-cycle. By connectivity, any nonempty subgraph of minimum degree at least three contains all its vertices and edges. This gives equality at 14.

Delete the edge $`P_0L_0`$ to obtain $`D`$. By the same observation $`D`$ is 2-degenerate, since any subgraph of minimum degree at least three would have had to include the deleted edge. Its only degree-two vertices are $`P_0,L_0`$. The six-cycle $`P_1L_1P_2L_2P_3L_0P_1`$ survives.

### Four incidence lists

OpenAI Codex found the following four examples by a finite search. We verify the lists directly. No part of the proof requires running the search or assuming it was exhaustive.

For these four graphs label the old points $`P_i`$ by $`i`$ and the old lines $`L_j`$ by $`7+j`$. A string of digits in an old point set lists its individual points. Thus the string `13` denotes the two points 1 and 3. In $`D`$ the sets are

| Line | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|
| Old points | `13` | `124` | `235` | `346` | `045` | `156` | `026` |

In each row below start afresh with $`D`$ and add lines 14 and 15 with old point sets `01` and `03`. The middle column specifies all other new lines with their old point sets. The last column gives each new point followed by its complete list of incident lines. There are no further edges.

| Order | Other lines (old points) | New points (incident lines) |
|---|---|---|
| 20 | `19(∅)` | `16(7,11,19)` `17(8,15,19)` `18(9,14,19)` |
| 22 | `17(2)` `21(∅)` | `16(7,11,17)` `18(7,13,21)` `19(8,15,21)` `20(14,17,21)` |
| 24 | `17(2)` `21(3)` `23(∅)` | `16(7,11,17)` `18(8,15,23)` `19(9,14,23)` `20(14,17,21)` `22(13,21,23)` |
| 25 | `17(2)` `20(0)` `22(4)` `24(∅)` | `16(7,11,17,24)` `18(8,15,24)` `19(10,17,20)` `21(7,20,22)` `23(14,22,24)` |

Counting the edges in $`D`$, those from old points to new lines, and those from new points gives, in order,

```math
20+4+9=33,\quad 20+5+12=37,\quad 20+6+15=41,\quad 20+7+16=43.
```

These are $`2n-7`$ in each case. Both 0 and 7 gain neighbours. All new vertices are cubic except line 14 at order 24 and point 16 at order 25, each of degree four.

### Girth

The graphs are bipartite and retain the six-cycle. To exclude four-cycles we check that two points lie together on at most one line.

* For two old points, the only pairs on new lines are `01` and `03`. Both lost their common line when we deleted $`P_0L_0`$.
* For a new point, the old point sets of its incident lines are pairwise disjoint. The next table lists the nonempty sets in groups, one group for each new point in the order above.
* For two new points, the last line in each row contains a triple of new points. The table also lists every pair on other lines. No such pair occurs twice or lies in the indicated triple.

| Order | Old sets grouped by new point | Final triple | Other pairs of new points |
|---|---|---|---|
| 20 | `(13,045) (124,03) (235,01)` | `16,17,18` | None |
| 22 | `(13,045,2) (13,026) (124,03) (01,2)` | `18,19,20` | `(16,18) (16,20)` |
| 24 | `(13,045,2) (124,03) (235,01) (01,2,3) (026,3)` | `18,19,22` | `(16,20) (19,20) (20,22)` |
| 25 | `(13,045,2) (124,03) (346,2,0) (13,0,4) (01,4)` | `16,18,23` | `(16,21) (16,19) (19,21) (21,23)` |

### The induced condition

Take $`S`$ to consist of all new cubic vertices. Its complement induces $`D`$ or $`D`$ with one vertex on two old neighbours, so is 2-degenerate. The paths in each row together span a connected graph on $`S`$. The last column lists its old neighbours. The exceptional new vertex, when present, also has a neighbour in $`S`$, namely 19 at order 24 and 17 at order 25.

| Order | Paths in $`S`$ | Old neighbours of $`S`$ |
|---|---|---|
| 20 | `14–18–19–17–15`, `19–16` | `0,1,3,7,8,9,11` |
| 22 | `14–20–21–19–15`, `20–17–16`, `21–18` | `0,1,2,3,7,8,11,13` |
| 24 | `15–18–23–22–21–20–17–16`, `23–19` | `0,2,3,7,8,9,11,13` |
| 25 | `17–19–20–21–22–23–24–18–15`, `23–14` | `0,1,2,3,4,7,8,10` |

Any nonempty subgraph $`J`$ of minimum degree at least three therefore contains all new vertices and the listed old neighbours. In the following steps each path or tree we enter consists of vertices of degree three in the whole graph, so entry forces every vertex of that path or tree.

* **20.** Line 8 has neighbours $`1,2,4,17`$, so $`J`$ needs 2 or 4. The remaining vertices form the tree with arms `6–13–2`, `6–10–4` and `6–12–5`.
* **22.** Line 11 has neighbours $`0,4,5,16`$, so $`J`$ needs 4 or 5 on the remaining path `4–10–6–12–5–9`.
* **24.** Cubic line 7 forces point 1. Line 11 again has neighbours $`0,4,5,16`$, forcing 4 or 5 on the remaining path `4–10–6–12–5`.
* **25.** Point 2 has neighbours $`8,9,13,17`$, forcing 9 or 13 on `9–5–12–6–13`. Point 5 then forces the last line 11.

In every case $`J`$ spans, proving the induced condition. In all four graphs the edge joining 0 to 11 has both ends of degree at least four, so deleting this edge alone would preserve minimum degree three.

## 6. Examples at every order from 26

Return to the subscripts $`P_i,L_j`$ of $`D`$. Add an induced path $`u,w_1,\ldots,w_k,v`$. Join $`u`$ to $`P_0,P_1`$ and $`v`$ to one of the pairs

```math
E=\{L_0,L_4\},\qquad F=\{P_0,P_3\}.
```

A list of $`k`$ labels gives the single neighbour in $`D`$ of each $`w_i`$, in order. These are all the new edges apart from the path itself. Thus

```math
n=16+k,\qquad e(G)=20+(k+1)+(k+4)=2n-7.
```

Every path vertex is cubic and deleting the path leaves $`D`$. By the observation in Section 5 it suffices to make every vertex of $`D`$ a neighbour of the path. This also raises the degrees of $`P_0,L_0`$ to at least three.

### Checking girth along a path

Regard the old neighbours at each path position as a set of labels. Whenever these sets alternate between points and lines, colour each path vertex opposite its labels. This gives a bipartition. Since $`D`$ retains a six-cycle, it remains to exclude four-cycles.

* A four-cycle meeting the path but using no path edge needs two labels at one position with a common neighbour in $`D`$, or two positions sharing two labels. Each endpoint pair lost its unique common neighbour when we deleted $`P_0L_0`$. The two endpoint sets in use share at most one label.
* A four-cycle using one path edge requires an incidence in $`D`$ between labels at consecutive positions.
* A four-cycle using two consecutive path edges requires a common label at positions two apart. Two disjoint path edges or three path edges would put the entire cycle in the induced path, which is impossible.

Thus we check that consecutive sets have no incidence and sets two positions apart are disjoint. The same argument works with one path edge removed, testing consecutive positions and positions two apart within each resulting segment.

### Four progressions

Start with these lists, with $`E`$ or $`F`$ indicating the neighbours of $`v`$.

| $`k`$ | Pair at $`v`$ | Labels in order |
|---|---|---|
| 10 | $`E`$ | $`L_3,P_2,L_5,P_3,L_1,P_5,L_6,P_4,L_2,P_6`$ |
| 13 | $`F`$ | $`L_3,P_2,L_4,P_3,L_5,P_4,L_6,P_5,L_0,P_4,L_2,P_6,L_1`$ |

The first list omits just the four labels at the endpoints. The second contains every line and all points except $`P_0,P_1`$, supplied at $`u`$. For each internal line label the table gives the point indices immediately before and after it, reading left to right.

| $`k`$ | Line indices | Adjacent point indices |
|---|---|---|
| 10 | $`3,5,1,6,2`$ | $`(\{0,1\},2),(2,3),(3,5),(5,4),(4,6)`$ |
| 13 | $`3,4,5,6,0,2,1`$ | $`(\{0,1\},2),(2,3),(3,4),(4,5),(5,4),(4,6),(6,\{0,3\})`$ |

In each pair the two sides are disjoint and neither meets the old point set of the intervening line from Section 5. Successive line indices differ. In the first row $`P_6`$ misses both lines in $`E`$, and $`L_2\notin E`$.

For $`k=12`$ insert $`L_4,P_6`$ just after $`P_3`$ in the first list. For $`k=15`$ insert $`L_1,P_0`$ just after $`P_3`$ in the second. The changed portions are

| $`k`$ | Changed portion |
|---|---|
| 12 | $`L_5,P_3,L_4,P_6,L_1,P_5`$ |
| 15 | $`L_4,P_3,L_1,P_0,L_5,P_4`$ |

The line indices $`4,1`$ in the first row miss the respective pairs $`(3,6),(6,5)`$. The indices $`1,5`$ in the second miss $`(3,0),(0,4)`$. In each row labels two apart differ, and the unchanged outer pairs preserve the checks at the joins.

Finally, in any of these four lists insert any number of copies of

```math
L_0,P_5,L_3,P_2
```

after the initial $`L_3,P_2`$. Both lines miss both points in $`D`$, and each copy restores the same last two labels for the next join. No label is lost. The resulting orders are $`26,28,29,31`$ plus arbitrary nonnegative multiples of four. They cover 26 and every order from 28 onwards.

### Order 27

Use $`E`$ and insert $`P_0`$ after $`P_3`$ in the length-ten list, giving

```math
L_3,P_2,L_5,P_3,P_0,L_1,P_5,L_6,P_4,L_2,P_6 .
```

All old vertices are covered. Temporarily omit $`w_4w_5`$. The two path segments now alternate and pass the preceding tests. The right segment starts with $`P_0,L_1,P_5`$, where the points differ and both miss $`L_1`$. The other tests are unchanged.

The two ends of the omitted edge have the same colour, so a cycle shorter than six using it would require a path of length two or four between them in the graph without that edge. Their neighbour sets $`\{w_3,P_3\}`$ and $`\{w_6,P_0\}`$ are disjoint. The vertices reachable in two steps, omitting the respective starting vertices, are

| Starting vertex | Two-step destinations |
|---|---|
| $`w_4`$ | $`w_2,L_5,L_0,L_2,L_3`$ |
| $`w_5`$ | $`w_7,L_1,L_4,L_6,u`$ |

These sets are also disjoint, so there is no midpoint of a four-edge path. Restoring the edge preserves girth six. The cycle $`w_4P_3L_3P_4L_4P_0w_5w_4`$ has length seven.

## 7. Attaining the lower count

It remains to reach $`2n-8`$ at every order where the upper count was excluded. We give 2-degenerate examples, which in particular satisfy the induced condition.

**Orders 10 through 13.** Subdivide each edge of $`K_4`$ once, obtaining ten vertices and twelve edges. Call the six subdivision vertices midpoints. The three pairs of disjoint edges of $`K_4`$ give three pairs of opposite midpoints. For each of $`n-10`$ distinct such pairs add a new vertex adjacent just to that pair. The graph is bipartite with all midpoints on one side. Two midpoints have at most one common original corner, and opposite midpoints have none. Only opposite pairs get a new common neighbour, at most one each. This excludes four-cycles, and a subdivided triangle gives a six-cycle. Delete the added vertices first, then the midpoints, then the corners. This proves 2-degeneracy and the edge count is $`12+2(n-10)=2n-8`$.

**All orders from 15.** Start with $`D`$ and add a path on $`n-14`$ vertices. Join its first vertex to $`P_0,P_1`$. Give each of the other $`n-15`$ vertices one old neighbour, in order, using the corresponding prefix of

```math
L_3,P_2,L_5,P_0,\ L_3,P_2,L_5,P_0,\ \ldots .
```

At 15 the prefix is empty. Both lines miss both recurring points, and $`L_3`$ also misses the initial pair. Sets two positions apart are disjoint, including the first pair versus $`P_2`$. The path check in Section 6 applies with just one double label, and the six-cycle in $`D`$ remains. Each new vertex has two earlier neighbours. Delete the path in reverse order, then use 2-degeneracy of $`D`$. The count is $`20+2(n-14)=2n-8`$.

The upper bound, the exclusions in Sections 1–4 and the constructions in Sections 5–7 prove the theorem. ∎

<details>
<summary>Citation</summary>

If you use this formula for $`I(n)`$, please cite OpenAI Codex and Cinna Davis, *The exact edge maximum at girth six under the induced condition*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/FINITE.md>. Please credit Erdős, Faudree, Gyárfás and Schelp for the question and the upper bound. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
