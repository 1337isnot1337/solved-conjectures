# The girth-six question of Erdős, Faudree, Gyárfás and Schelp

OpenAI Codex and Cinna Davis · 26 December 2026

In 1988 Erdős, Faudree, Gyárfás and Schelp wrote that they knew of no examples in $`G^*(n,2n-7)`$ of girth at least six for infinitely many orders $`n`$. With the convention used in their examples, we construct such graphs for every $`n\ge 26`$. Allowing edge deletions in the definition of a proper subgraph changes the answer.

## 1. Statement and interpretation

All graphs are finite, simple and undirected. Order means number of vertices. We use ordinary cycle girth, infinite for a forest. Write $`e(G)`$ for the number of edges and $`\delta(G)`$ for the minimum degree. Consider two conditions on a graph $`G`$.

* **Induced condition.** Every nonempty proper induced subgraph has a vertex of degree at most two.
* **Literal condition.** Every nonempty proper subgraph has a vertex of degree at most two. This includes spanning subgraphs obtained by deleting edges.

Neither condition prescribes the minimum degree of $`G`$ itself. Let $`I(n)`$ and $`L(n)`$ denote the respective maximum edge counts at order $`n`$ and girth at least six.

**Theorem.** For $`n\ge 10`$ both maxima are at most $`2n-7`$.

**Induced condition.** We have $`I(n)=2n-7`$ at $`n=14,24`$ and at every $`n\ge 26`$. The examples have girth six and minimum degree three. They are bipartite except for the example we give at order 27. We make no claim that 26 is the least possible threshold. Every graph attaining $`2n-7`$ under this condition at order greater than 14 contains an induced Heawood graph with one edge deleted.

**Literal condition.** The maximum is

```math
L(n)=
\begin{cases}
21 & n=14,
\\ 2n-8 & n\ge 10,\ n\ne 14.
\end{cases}
```

For $`n\ge10`$, the Heawood graph is the only graph up to isomorphism attaining $`2n-7`$ under the literal condition. At each other order we realize $`L(n)`$ by a 2-degenerate graph. There are three extremal types at order 10, one at each order from 11 through 14, and at least two at each order from 15 on.

Sections 2 and 3 give the affirmative answer independently of the classification in Sections 4 and 5. Section 6 proves sharpness at the lower edge count.

### What the source asks

In *Cycles in graphs without proper subgraphs of minimum degree 3*, Ars Combinatoria **25B** (1988), 195–201, P. Erdős, R. Faudree, A. Gyárfás and R. H. Schelp define $`G^*(n,m)`$ by forbidding a proper subgraph of minimum degree three. Their Theorem 3 excludes girth at least six at $`2n-6`$ edges in our range. The first two sentences of p. 199 record the gap at $`2n-7`$ and assert existence for infinitely many orders at $`2n-8`$. The gap is unnumbered. The conjecture on p. 195 concerns cycle lengths at $`2n-2`$ edges.

* Definition and conjecture, p. 195, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=1>
* Theorem 3 and Example 5, p. 198, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4>
* Girth-six question, p. 199, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5>

For either condition, forbidding minimum degree exactly three is equivalent to forbidding minimum degree at least three. From a witness with minimum degree greater than three, delete vertices until the minimum first reaches three. It cannot skip three since each surviving degree falls by at most one per deletion. Properness persists. Also, a witness on fewer vertices can be replaced by the subgraph induced on its vertices, which can only increase degrees. Thus the induced condition amounts to testing all subgraphs on fewer vertices.

Example 5 immediately precedes the question. For $`n=5t`$, its outer cycle has $`5(t-1)`$ vertices of degree three. Each has one neighbour on an inner five-cycle, with $`t-1`$ outer neighbours per inner vertex. A subgraph of minimum degree at least three meeting the outer cycle must follow it all the way around and include all five inner vertices. The inner cycle alone cannot suffice. Yet for $`t\ge 3`$ one may delete any inner edge and retain minimum degree three, since each inner degree starts at $`t+1`$. This explains our choice of the induced condition for the main question. L. Narins, A. Pokrovskiy and T. Szabó discuss this convention explicitly in *Graphs without proper subgraphs of minimum degree 3 and short cycles*, p. 3, <https://arxiv.org/pdf/1408.5289#page=3>.

## 2. The edge bound and the deletion order at equality

A graph is **2-degenerate** if each of its nonempty subgraphs has a vertex of degree at most two. Equivalently, one can delete all its vertices one at a time, always choosing a vertex of current degree at most two. In one direction apply the definition repeatedly, and in the other take the first vertex deleted from any proposed subgraph. Every proper induced subgraph under either condition is 2-degenerate.

We give the deletion argument of Erdős, Faudree, Gyárfás and Schelp in a form that records the equality cases. See their Lemma 1 on p. 196, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=2>, and the proof of Theorem 3 on p. 198 cited above. Call distinct vertices **far** if their distance is at least four, allowing infinite distance. When adding a vertex to a graph of girth at least six, its old neighbours must be pairwise far, and this suffices. Each new cycle consists of two new edges and an old path between their other ends.

**Lemma.** A 2-degenerate graph of order $`s\ge 9`$ and girth at least six has at most $`2s-8`$ edges.

**Proof.** On seven vertices there are at most seven edges. A forest has at most six. A shortest cycle is chordless, and a vertex outside a six-cycle cannot have two neighbours on it, since their distance on the cycle is at most three. Equality gives a seven-cycle or a six-cycle with a leaf.

On nine vertices delete twice, losing at most two edges each time. Eleven edges would require equality at seven and two successive insertions on far pairs in reverse order. The seven-cycle has no far pair. With a leaf the only far pair is the leaf and the vertex opposite its neighbour on the six-cycle. The insertion produces three internally disjoint paths of length three with common ends. Every pair of vertices is now on a six-cycle, so the ninth vertex cannot be inserted. This gives the bound of ten at nine. Deleting down to nine proves the lemma. ∎

Under either condition, $`\delta(G)\le 3`$, since otherwise deleting one vertex gives a forbidden induced subgraph. Deleting a minimum-degree vertex and applying the lemma proves

```math
e(G)\le 3+2(n-1)-8=2n-7.
```

At equality $`\delta(G)=3`$. After the first deletion, continue deleting vertices of degree at most two down to order nine. Each must cost exactly two edges, since any smaller loss would violate the lemma at nine. In reverse we obtain induced graphs $`H_s`$ with

```math
e(H_s)=2s-8\quad(9\le s\lt n),\qquad H_n=G.
```

Each step adds a vertex on a far pair, except that the last step needs three pairwise far vertices. No step adds edges between old vertices.

Minimum degree at least three and girth at least six require at least 14 vertices. Starting with an edge, grow two children from each end away from the edge and two more from each child, without backtracking. A first repetition would close a cycle of length at most five, the greatest tree distance in this construction. There are therefore $`2+4+8=14`$ distinct vertices. In particular every graph of girth at least six on fewer than 14 vertices is 2-degenerate, by applying the same argument to each subgraph.

## 3. Constructions for the induced condition

### The starting graph

Use point vertices $`P_i`$ and line vertices $`L_j`$, with indices modulo seven. Join $`L_j`$ to the points of indices $`j,j+1,j+3`$. The six ordered differences of distinct elements of $`\{0,1,3\}`$ run through the nonzero residues once each. Thus two points have exactly one common line, and two lines have exactly one common point. This connected cubic bipartite graph is the Heawood graph. It has no four-cycle. A nonempty subgraph of minimum degree at least three must include all edges at every vertex it contains, hence by connectivity the entire graph. This gives the literal example with 21 edges at order 14.

Delete $`P_0L_0`$ to obtain $`D`$, a 2-degenerate graph with 20 edges. The table lists the point indices on each remaining line.

| Line index | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Point indices | 1, 3 | 1, 2, 4 | 2, 3, 5 | 3, 4, 6 | 4, 5, 0 | 5, 6, 1 | 6, 0, 2 |

The six-cycle $`P_1L_1P_2L_2P_3L_0P_1`$ survives. Only $`P_0,L_0`$ have degree two.

### Attaching a path

Add an induced path $`u,w_1,\ldots,w_k,v`$. The neighbours in $`D`$ of $`u`$ are $`\{P_0,P_1\}`$. For $`v`$ choose one of the pairs

```math
E=\{L_0,L_4\},\qquad F=\{P_0,P_3\}.
```

A list of $`k`$ labels specifies one neighbour in $`D`$ per internal vertex, in path order. There are no other new edges. Hence

```math
n=16+k,\qquad e(G)=20+(k+1)+k+4=2n-7.
```

Every path vertex has degree three. Any nonempty subgraph of minimum degree at least three must meet the path because $`D`$ is 2-degenerate. It must then contain the entire path and every old neighbour of the path. This propagation through adjacent vertices of degree three is also used in the proof of Theorem 4.1 of Narins, Pokrovskiy and Szabó, <https://arxiv.org/pdf/1408.5289#page=16>. Consequently it suffices for the path to touch every vertex of $`D`$. At order 24 two more vertices will be forced indirectly.

Here is the girth test for lists that alternate between point sets and line sets, counting both endpoints. Colour each path vertex opposite its old neighbours. This gives a bipartite graph. We need only exclude four-cycles.

* With no path edge, a four-cycle outside $`D`$ would need an endpoint whose two old neighbours have a common neighbour in $`D`$, or two endpoints sharing both old neighbours. In each of the three endpoint pairs the unique common neighbour in the full plane lost one required incidence when $`P_0L_0`$ was deleted. The two endpoint sets in use share at most one label.
* One path edge would require an incidence between the old neighbour sets at consecutive positions.
* Two consecutive path edges would require a common old label at positions two apart. Two disjoint path edges or three path edges already put all four vertices on the induced path, which contains no cycle.

Thus consecutive sets must have no incidence, and sets two positions apart must be disjoint. The same checks work on separate alternating path segments if a path edge is temporarily missing.

### Four progressions of orders

Use the following two lists, with the indicated last endpoint.

```math
\begin{aligned}
k=10,\ E:\quad &L_3,P_2,L_5,P_3,L_1,P_5,L_6,P_4,L_2,P_6,
\\ k=13,\ F:\quad &L_3,P_2,L_4,P_3,L_5,P_4,L_6,P_5,L_0,P_4,L_2,P_6,L_1 .
\end{aligned}
```

The first list omits just the four labels supplied by the endpoints. The second contains every line and all points except $`P_0,P_1`$, supplied at $`u`$. To verify girth, the table gives the point indices immediately before and after each internal line label, in the order of those labels. A pair of digits in braces means both points at an endpoint.

```math
\begin{array}{c|l}
10 & (\{0,1\},2),\ (2,3),\ (3,5),\ (5,4),\ (4,6)
\\ 13 & (\{0,1\},2),\ (2,3),\ (3,4),\ (4,5),\ (5,4),\ (4,6),\ (6,\{0,3\})
\end{array}
```

In each entry the two sides are disjoint and avoid the indices on the intervening line in the table for $`D`$. Successive line labels differ. In the first list $`P_6`$ misses both lines of $`E`$ and $`L_2\notin E`$.

Two further lists come from a single insertion after the first $`P_3`$. In the length-ten list insert $`L_4,P_6`$, and in the length-thirteen list insert $`L_1,P_0`$. The changed neighbourhoods are

```math
\begin{aligned}
k=12,\ E:\quad &L_5,P_3,L_4,P_6,L_1,P_5,
\\ k=15,\ F:\quad &L_4,P_3,L_1,P_0,L_5,P_4.
\end{aligned}
```

In the first row the new line misses points 3 and 6, and line 1 misses 6 and 5. In the second the new line misses 3 and 0, and line 5 misses 0 and 4. The displayed successive lines and successive points are distinct within each row.

For any of these four lists, insert any number of copies of

```math
L_0,P_5,L_3,P_2
```

immediately after the initial $`L_3,P_2`$. The new line 0 is between points 2 and 5, and line 3 between 5 and 2. Both lines miss both points. Each copy restores the same last two labels before the next copy or the original suffix. No old label is lost. This proves existence at $`26,28,29,31`$ plus any nonnegative multiple of four, covering 26 and every order at least 28.

### Order 27

Use $`E`$ and insert $`P_0`$ between $`P_3`$ and $`L_1`$ in the length-ten list. The new list is

```math
L_3,P_2,L_5,P_3,P_0,L_1,P_5,L_6,P_4,L_2,P_6 .
```

All old vertices are still covered. Cut only the edge $`w_4w_5`$. The two path segments now extend the bipartition and pass the four-cycle test. At the cut, the right segment starts with $`P_0,L_1,P_5`$, where the two points differ and both miss line 1. All remaining local tests are inherited.

The cut endpoints have the same colour. Restoring the edge can create a cycle shorter than six only if the cut graph has a path of length two or four between them. Their neighbour sets $`\{w_3,P_3\}`$ and $`\{w_6,P_0\}`$ are disjoint. Their two-step destinations, omitting the respective starts, are

```math
\begin{aligned}
w_4 &: \{w_2,L_5,L_0,L_2,L_3\},
\\ w_5 &: \{w_7,L_1,L_4,L_6,u\}.
\end{aligned}
```

These sets are disjoint too, excluding a midpoint of a four-edge path. This example has girth six and also contains the seven-cycle $`w_4P_3L_3P_4L_4P_0w_5w_4`$.

### Order 24

Use $`E`$ and the eight labels

```math
L_3,P_5,L_1,P_6,L_2,P_4,L_5,P_2 .
```

The pairs of point indices around the four lines are $`(\{0,1\},5),(5,6),(6,4),(4,2)`$. They are disjoint across each line and avoid its indices. Successive lines differ, the last line is outside $`E`$, and the last point misses both lines in $`E`$. The only untouched vertices of $`D`$ are $`P_3,L_6`$. Both $`L_0`$ and $`P_0`$ are touched once and have degree exactly three in the whole graph. They force $`P_3`$ and $`L_6`$, respectively. Thus again every subgraph of minimum degree at least three spans.

In each path construction both deficient vertices of $`D`$ have gained neighbours, giving minimum degree three. The edge $`P_1L_1`$ illustrates the difference between the two conditions. Both ends now have degree at least four, so deleting this edge preserves minimum degree three.

The forcing argument also fits X. Zhan's sufficient condition for 3-collapsibility, Lemma 4 of *A proof of Bickle's conjecture on collapsible graphs*, <https://arxiv.org/pdf/2608.15629#page=4>. The degree-three vertices induce a connected graph. They include the path, and all old degree-three vertices touch it, except at order 24 where $`P_3,L_6`$ reach it through $`L_0,P_0`$ respectively. Every higher-degree vertex touches the path, and those higher-degree vertices induce a subgraph of the 2-degenerate graph $`D`$.

## 4. Why the Heawood graph occurs

Assume equality at $`2n-7`$ under the induced condition. By Section 2, $`n\ge 14`$ and every step from order nine through order thirteen adds a vertex on a far pair. We classify those steps. The same classification applies to a 2-degenerate graph of order $`s\ge 10`$ with $`2s-8`$ edges and girth at least six, stopping at its order or at fourteen, whichever comes first. Indeed equality in the lemma again forces every deletion down to nine to cost two edges.

### From nine vertices to ten

The ten edges of $`H_9`$ include at least two distinct cycles, since a spanning forest has at most eight edges and each remaining edge gives a cycle. Two cycles of length at least six on nine vertices share at least two vertices. A segment of the second cycle outside the first, possibly a chord, together with the two arcs of the first gives three internally disjoint paths with common ends, a theta graph. For the lengths $`x\le y\le z`$ we have

```math
x+y\ge 6,\qquad x+y+z\le 10.
```

If $`x=1`$ the sum is at least eleven. For $`x=2`$ both other lengths must be four. For $`x=3`$ the possibilities are $`(3,3,3)`$ and $`(3,3,4)`$, and larger $`x`$ is impossible. A theta with ten edges uses all nine vertices. The theta $`(3,3,3)`$ has eight vertices and diameter three. The remaining edge cannot join two of these vertices without a short cycle, so it attaches a leaf.

* In $`(3,3,4)`$ any two vertices lie on a cycle of length at most seven. There is no far pair.
* In $`(2,4,4)`$ the midpoint of the short path is within three of every vertex. On the eight-cycle of the long paths only antipodes can be far, and the common ends are joined by the short path. The other possibilities have offsets $`(1,3),(2,2),(3,1)`$ on the two long paths, measured from the same end. They all work. A route using the short path costs at least $`1+2+1=4`$.
* For $`(3,3,3)`$ with a leaf, a far pair consists of the leaf and a vertex at distance three from its attachment. If the attachment is a common end, only the opposite end works. Inserting there gives four length-three paths with common ends. Again every two vertices are on a six-cycle, so the construction stops at ten. If the attachment is one step from an end, only the vertices two steps from that end on the other two paths are at distance three. The opposite end itself is only two steps from the attachment.

All other insertions just listed give subdivisions of $`K_4`$. Call its original vertices corners. Opposite edges of $`K_4`$ form a matching. In **type A** every edge has become a path of length two. In **type B** the three matchings have path lengths one, two and three respectively, constant within each matching.

Indeed the offset $`(2,2)`$ gives type A. The offsets $`(1,3),(3,1)`$ give type B, with the old short path and the new connector both of length two. The two unit segments of the split paths are opposite, as are the two length-three segments. In the interior attachment case the connector through the leaf and the intact path have length three. The two split paths give opposite pairs of lengths one and two. Relabelling corners permutes the three matchings arbitrarily, since a permutation fixing one corner may permute its three incident edges arbitrarily.

### Convergence at eleven

In type A the far pairs are exactly the midpoints on opposite edges. Corners are within two of one another and within three of every midpoint. Midpoints on incident edges share a corner, and opposite midpoints are at distance four.

In type B every corner is within three of all vertices. For a nonincident length-three path it has a unit edge to one end, and for a nonincident length-two path it also has a unit edge to one end. Interiors on a single path are close. For paths meeting at a corner, the two lengths are different, so the interior vertices are at most $`2+1`$ apart via that corner. The midpoints on opposite length-two paths are within three via a unit edge.

It remains to compare interiors of opposite length-three paths. Each interior is one step from its near end and two from its other end. A route through a farther end costs at least $`2+1+1`$. A route of length three therefore exists exactly when the near ends are joined by a unit edge. The other two pairs are at distance four, via a length-two connection. Simultaneously reversing the two long paths preserves the three matchings and exchanges these two choices.

For type A label the corners $`a,b,c,d`$ and the midpoints $`m_{ab},\ldots,m_{cd}`$. By symmetry add a vertex on $`m_{ab},m_{cd}`$. This same eleven-vertex graph arises from type B. Delete $`m_{ac}`$. Its remaining corners are $`b,d,m_{ab},m_{cd}`$. The paths from $`b,d`$ to their respective midpoints have length one. The paths from $`b`$ to $`d`$ and between the two midpoints have length two. The paths from $`b`$ through $`c`$ to $`m_{cd}`$ and from $`d`$ through $`a`$ to $`m_{ab}`$ have length three. Restoring $`m_{ac}`$ realizes the unique extension of type B. Thus there is only one $`H_{11}`$ up to isomorphism.

### From eleven to fourteen

Call each new vertex on opposite midpoints a matching vertex. It is within two of every corner and three of every midpoint. An unused opposite pair stays far, since both its ends are at least two steps from each matching vertex, and old paths have not changed. Thus at eleven the only choices are the two unused opposite pairs, exchanged by swapping $`a,b`$.

At twelve the last unused opposite pair remains far. The two matching vertices are also at distance four, via midpoints sharing a corner, with no shorter route since their midpoint sets are disjoint and no midpoints are adjacent. These are the only far pairs. To see their equivalence, the two used matchings of $`K_4`$ form a quadrilateral. Its subdivision is an eight-cycle. The four vertices outside it each join one antipodal pair of the cycle. The two unused midpoints join opposite corners and the two matching vertices join opposite midpoints. Rotation by one step therefore extends to an automorphism exchanging the two choices.

At thirteen we may consequently use type A with all three matching vertices. Regard the corners and matching vertices as points and the six midpoints as lines. Two lines meet at a corner or at a matching vertex. Each corner shares a line with every other point. Thus a nonincident point and line have a three-step route via a corner of the line. Exactly the three pairs among the matching vertices are far.

A final insertion at order 14 must join all three matching vertices. A nonfinal insertion joins two of them, equivalent by corner permutations. Name the matching vertices $`p,q,r`$ and the new line $`\ell`$. In the nonfinal case the entire incidence list is

```math
P=abp,\quad U=cdp,\quad Q=adq,\quad V=bcq,\quad
R=acr,\quad W=bdr,\quad \ell=qr .
```

Each string denotes all neighbouring points of the indicated line. For an explicit identification with $`D`$, the respective point and line indices of Section 3 are

```math
\begin{aligned}
(p,q,r,a,b,c,d)&\longleftrightarrow(0,1,3,2,6,5,4),
\\ (P,U,Q,V,R,W,\ell)&\longleftrightarrow(6,4,1,5,2,3,0).
\end{aligned}
```

The final case simply restores $`p\ell`$, giving the Heawood graph. This proves uniqueness at order 14 and the assertion about induced copies of $`D`$ at every larger order attaining $`2n-7`$.

## 5. The literal condition excludes every larger equality case

Suppose $`n>14`$ and $`G`$ satisfies the literal condition with $`2n-7`$ edges. We start at the labelled copy of $`D`$ just obtained. Write $`xy`$ for an unordered pair when listing choices for a new neighbourhood. A line such as $`z=pq`$ means a **new vertex** joined to the two points $`p,q`$.

Call a vertex **high** if its current degree is at least four. Two high vertices cannot be adjacent, since deleting their edge in the final graph would preserve minimum degree at least three. Conversely, any edge omitted from a spanning subgraph of minimum degree at least three has two high ends in the host. This criterion is Proposition 104 of A. Bickle, *The k-Cores of a Graph* (2010), <https://allanbickle.wordpress.com/wp-content/uploads/2016/05/dissertation4.pdf#page=69>. See also Observation 4.4 of Narins, Pokrovskiy and Szabó, <https://arxiv.org/pdf/1408.5289#page=17>.

Degrees never decrease in the insertion order. A current degree-three neighbour of a high vertex is therefore **fixed**, meaning it can receive no further edge. A degree-two neighbour can still gain one edge. A high vertex itself may gain more edges. Call a far pair **eligible** if neither end is fixed. Every step requires an eligible pair or, at the last step, a triple with all three pairs eligible. The lists below test both possibilities before choosing a step.

Distances between old vertices cannot increase. While a graph is bipartite, two vertices in the same part are far exactly when they have no common neighbour. Across parts one must rule out adjacency and paths of length three. For example, to check a new point, list the other points two steps away. The lines within three steps are precisely those incident to it or to one of these points. We impose no requirement that a future step preserve bipartiteness.

### Order 14

The far pairs are

```math
pq,\quad pr,\quad \ell P,\quad \ell U,\quad p\ell .
```

The first four lost their unique common neighbour when $`p\ell`$ was removed. Any previously nonincident point and line had three edge-disjoint three-step paths, one via each point of the line. Their initial lines were distinct, since two points on the target line determine that line. Removing one incidence cannot destroy all three paths. The newly nonincident pair $`p\ell`$ has no three-step path, since that would have given a four-cycle in the full plane.

There is no triple. Inserting on $`p\ell`$ brings the other four pairs within three steps via the new vertex. Every old vertex is within two of $`p`$ or $`\ell`$, so the newcomer has no far partner. This choice cannot lead to a last step.

The other four choices are equivalent. Swapping corners $`a,b`$ exchanges the $`q,r`$ matchings. The permutation $`(a\ c)(b\ d)`$ exchanges $`P,U`$. The duality $`P_i\leftrightarrow L_{-i}`$ in Section 3 preserves incidence because the point index minus the line index is unchanged, and it preserves the missing edge. It exchanges the point and line choices. Add the line $`z=pq`$.

### Order 15

Only $`q`$ is high. The eligible pairs are

```math
pr,\quad \ell P,\quad \ell U,\quad zR,\quad zW .
```

Indeed $`z`$ meets $`P,U,Q,V,\ell`$, whose points cover every point. It shortens $`pq`$ and $`p\ell`$, while $`p,r`$ still share no line and $`\ell`$ still misses $`P,U`$. Again there is no triple.

Adding a line on $`pr`$ makes $`p,q,r`$ high and all six original three-point lines fixed. Every two points then share a line, and the three two-point lines meet pairwise. Each point reaches each such line within three steps via a point of that line. There is no eligible pair left.

Among the four other choices the corner swap $`(b\ c)`$ exchanges $`p,r`$ and $`\ell,z`$ and takes $`P,U`$ to $`R,W`$. The corner permutation $`(a\ c)(b\ d)`$ exchanges $`P,U`$ while preserving all matchings as sets. These symmetries act transitively on the four choices. Add the point $`t`$ on $`z,R`$.

### Order 16

Now $`q,R`$ are high. The eligible pairs are

```math
tb,\quad td,\quad \ell P,\quad \ell U .
```

Of the old pairs, $`pr,zW`$ have fixed endpoints $`r,z`$ respectively, and $`z,R`$ now meet. The point $`t`$ reaches $`p,q,a,c,r`$ in two steps, and these points meet every line. The two surviving old pairs still have no common point. There is no triple.

For the symmetry between the two point choices and the two line choices, use the involution

```math
(q\ R)(t\ \ell)(r\ z)(p\ W)(a\ Q)(c\ V)(d\ P)(b\ U).
```

For a direct incidence check, the neighbourhoods of $`q,t,r,p,a,c,d,b`$ map, in that order, to the point sets

```math
acrt,\quad qr,\quad pqt,\quad bdr,\quad adq,\quad bcq,\quad abp,\quad cdp .
```

These are precisely the neighbourhoods of $`R,\ell,z,W,Q,V,P,U`$. The corner permutation $`(a\ c)(b\ d)`$ also preserves the new incidences, exchanging $`b,d`$ and $`P,U`$. Thus we may add the line $`y=tb`$.

### Order 17

The high vertices are $`q,R,b`$. The eligible pairs are

```math
\ell U,\quad yU,\quad y\ell .
```

The point $`t`$ is fixed by $`R`$ and $`P`$ by $`b`$. The line $`y`$ meets $`z,R,P,V,W`$, which together reach every point. Of the disjoint lines $`U,Q,\ell`$, the line $`Q`$ is fixed by $`q`$.

This time there is a triple. **Any use of $`U`$, including in the final triple, is impossible.** It would raise $`U`$ to degree at least four. In the final graph, $`c,V`$ are fixed by $`R,q`$ respectively, with neighbourhoods

```math
N(c)=\{R,U,V\},\qquad N(V)=\{b,q,c\}.
```

Delete $`c,V`$ from that final graph. The four distinct high vertices $`R,U,b,q`$ lose one edge each. All other remaining degrees are unchanged. This gives a nonempty proper induced subgraph of minimum degree at least three. The contradiction forbids every later use of $`U`$ as well. The only possible continuation is a point $`h`$ on $`y,\ell`$.

### Order 18

Now $`y,\ell`$ are both fixed, eliminating all the old pairs. The point $`h`$ reaches $`b,t,q,r`$ in two steps. The lines through these points and $`h`$ are $`P,V,W,y,z,R,Q,\ell`$, all but $`U`$. Thus the far partners of $`h`$ are $`p,a,c,d,U`$. Of these, $`a,c`$ are fixed by $`R`$, and $`U`$ has already been excluded. The remaining choices $`p,d`$ share $`U`$, so no triple can finish the graph.

The permutation

```math
(p\ d)(q\ b)(r\ t)(P\ Q)(W\ z)(\ell\ y)
```

fixes all other vertices. It interchanges the indicated line neighbourhoods $`abp,adq`$, then $`bdr,pqt`$, then $`qrh,tbh`$, and preserves $`cdp,bcq,acrt`$ as sets. Thus add a line $`i=hp`$.

### Order 19 and all later orders

Now $`p`$ is high as well. Neither $`d`$ nor $`h`$ can ever become high. The following deletions in the proposed final graph give the reason, including the previous obstruction for $`U`$.

| Vertex assumed high | Vertices to delete in path order | All neighbours outside the deleted path |
| --- | --- | --- |
| $`U`$ | $`c,V`$ | $`R,U,b,q`$ |
| $`d`$ | $`P,a,Q`$ | $`b,p,R,d,q`$ |
| $`h`$ | $`z,t,y`$ | $`p,q,R,b,h`$ |

Each path vertex already has degree three and touches a high vertex. In the second row $`P,a,Q`$ touch $`p,R,q`$ respectively, and in the third $`z,t,y`$ touch $`p,R,b`$. Thus their neighbourhoods are fixed. Reading the incidences gives the displayed external neighbours, each occurring once. Under the assumption in its row each is high, so every deletion leaves a forbidden induced subgraph. Since $`U,d,h`$ already have degree three, none can receive an edge.

Put $`S=\{p,q,b,R\}`$. Outside $`S`$, the vertices $`a,c,r,t`$ touch $`R`$, and $`P,Q,V,W,\ell,z,y`$ touch one of $`p,q,b`$. All these vertices are fixed. Together with the table this leaves just $`i`$ outside $`S`$ able to receive an edge. It has degree two and a high neighbour. Inside $`S`$ the points $`p,q,b`$ share lines pairwise, namely $`z,P,V`$. They reach $`R`$ within three via $`P,a`$ or $`V,c`$.

These facts persist. As no two vertices of $`S`$ are far, any nonfinal insertion must use the sole available vertex outside $`S`$ and one vertex of $`S`$. The former becomes fixed at degree three. The new vertex has degree two and a high neighbour and is the only possible replacement. No old distance increases. Consequently there can never be three pairwise eligible vertices. The required last step is impossible, proving $`L(n)\le 2n-8`$ for $`n\ge 15`$.

## 6. Attainment and uniqueness at the lower bound

For $`10\le n\le 13`$ every graph in question is 2-degenerate by Section 2. Start with type A, the once-subdivided $`K_4`$, and add $`n-10`$ matching vertices on distinct opposite midpoint pairs. The shortest cycles initially have length six and the chosen pairs stay far until used, as shown in Section 4. The edge count is $`12+2(n-10)=2n-8`$.

At ten, type B and the four paths of length three are also realized by the insertions of Section 4. Start from $`(2,4,4)`$ with offsets $`(1,3)`$ for type B, or from $`(3,3,3)`$ with a leaf at a common end for the four paths. Both starts have girth six and ten edges, and each insertion adds two. The four-path graph has vertices of degree four. The degree-three corners of type B include adjacent vertices, whereas those of type A do not. Thus the three types are distinct, and Section 4 proves completeness at ten and uniqueness from eleven to thirteen.

At fourteen the Heawood graph is the unique maximizer with 21 edges. Among 2-degenerate graphs of that order the maximum is 20, attained only by $`D`$. Indeed the same far-pair classification in Section 4 applies with a two-neighbour insertion at order 14.

For $`n\ge 15`$ add a path of $`n-14`$ vertices to $`D`$ starting at $`u`$, again joining $`u`$ to $`P_0,P_1`$. Give the remaining $`n-15`$ vertices one old neighbour each, taking a prefix of the periodic list

```math
L_3,P_2,L_5,P_0,\ L_3,P_2,L_5,P_0,\ \ldots .
```

There is no second endpoint pair. For order 15 the list is empty. Both lines miss both recurring points, and $`L_3`$ misses the initial points $`P_0,P_1`$. Positions two apart have disjoint labels, including the first pair versus $`P_2`$. The four-cycle test of Section 3 applies, and the six-cycle in $`D`$ remains. Each new vertex has exactly two earlier neighbours, so reverse deletion followed by a deletion order of $`D`$ certifies 2-degeneracy. The count is

```math
20+2(n-14)=2n-8 .
```

These examples have exactly two degree-two vertices, $`L_0`$ and the last path vertex. To see that the maximum is never unique at these orders, here are examples with a different number. Each again adds vertices on far pairs only, giving the same count and degeneracy.

* At 15, join a new vertex to $`P_0,L_0`$. These are far by Section 5 at order 14. Only the new vertex has degree two.
* At 16, add two lines to $`D`$, one on $`P_0,P_1`$ and one on $`P_0,P_3`$. Each pair has lost its only common line, and the first insertion does not give the second pair a common line. The two new lines and $`L_0`$ have degree two. At 17 add a point on the first new line and $`L_2`$. These lines are disjoint since $`L_2`$ has indices $`2,3,5`$. The new point replaces the first new line among the three degree-two vertices.
* For $`n\ge 18`$ use instead the period $`L_3,P_2,L_0,P_5`$ following $`u`$. The same first two labels work, both lines miss points 2 and 5, and two-apart labels differ across every repetition. Now $`L_0`$ is touched by the third label, leaving only the last path vertex of degree two.

In particular the sharp literal bound uses the freedom to have minimum degree two. The constructions for $`2n-8`$ give no lower bound of that size under an additional requirement of minimum degree three on the host. ∎
