# How many independent pairs of quintic divergence signs can extend?

In a modulo-three orientation an ordinary vertex of degree five has signed outdegree minus indegree $`+3`$ or $`-3`$. Consider $`r\ge1`$ disjoint pairs of such vertices in a simple graph. In each pair one vertex is to have divergence $`+3`$ and the other $`-3`$. We count which of the $`2^r`$ choices extend. All vertices outside these pairs may adapt their modes, and the conclusion also holds if further directions are prescribed there or at ports. The argument uses only cuts and degrees of the selected vertices.

Write $`U`$ for the union of the pairs, $`d=|\delta(U)|`$ for its boundary, counting external port incidences, and $`q`$ for the number of pairs whose vertices are nonadjacent. Let $`s`$ be the number of vertices of $`U`$ that lie on no triangle of $`G[U]`$. Then the fraction of extendible choices is at most

```math
 \exp\left(-\frac{(s+q-4d)_+^2}{12800r}\right), \qquad x_+=\max(x,0).
 \tag{PS1}
```

In particular, if the pairs cover a triangle-free quintic graph, this fraction is at most $`\exp(-r/3200)`$ for **every** pairing. Section 3 gives arbitrarily large nonbipartite nine-port examples with a feasible root prescription, edge connectivity five and every cut with at least two vertices on each side of width at least eight.

## 1. A cut condition and the isolated vertices it must pay for

Choose uniformly and independently one member of each pair. Let $`X`$ be these $`r`$ vertices and prescribe divergence $`+3`$ there. Each such vertex has exactly one incoming edge, so each component of $`G[X]`$ has at most as many edges as vertices. With $`I(X)`$ the number of isolates and $`e(X)=|E(G[X])|`$, every feasible choice therefore satisfies

```math
                         e(X)+I(X)\le r.                                \tag{PS2}
```

This uses the same indegree condition as the [pseudoforest bisection test](MONOCHROMATIC-COMPONENT-MATCHING.md). Here the rest of the graph may have any structure.

The induced graph on $`U`$ has $`5r-d/2`$ edges. A physical pair edge cannot belong to $`G[X]`$. Each other induced edge belongs with probability $`1/4`$, hence

```math
                     \mathbb E e(X)=r+\frac q4-\frac d8 .
```

Among the $`s`$ vertices on no triangle, discard the at most $`2q`$ endpoints of nonedge pairs. At a remaining vertex $`v`$ the mate of $`v`$ is a neighbor. If two other neighbors form one of the chosen pairs, their pair must be a nonedge, since otherwise they form a triangle with $`v`$. Each vertex discarded for this reason uses at least two incidences at endpoints of nonedge pairs. There are at most $`10q`$ such incidences in total. At least $`s-7q`$ vertices remain. Each has at most four other neighbors in $`U`$, all in distinct pairs different from its own. It is selected and isolated with probability at least $`1/32`$. This proves

```math
                  \mathbb E(e(X)+I(X))-r\ \ge\ (s+q-4d)/32.             \tag{PS3}
```

Adding one vertex to an induced set increases $`e+I`$ by one if it has no neighbor there. If it has $`j\ge1`$ neighbors there, the increase is $`j`$ minus the number of those neighbors previously isolated. Thus every increase lies in $`[0,5]`$. Replacing the selected endpoint of one pair first removes a vertex and then adds one, changing $`e+I`$ by at most five in absolute value. The lower-tail bounded-differences inequality with $`r`$ independent choices and $`r`$ bounds of five, applied to (PS2) and (PS3), gives (PS1). [McDiarmid, *On the method of bounded differences*](https://doi.org/10.1017/CBO9781107359949.008).

## 2. An exact condition when the pairs cover the graph

Let the graph be closed and quintic and let the pairs cover its vertices. Write $`b(S)`$ for the number of pairs with one endpoint in $`S`$. The following are equivalent.

1. Every choice of opposite signs on the pairs extends.
2. For every vertex set $`S`$, the cut satisfies $`|\delta(S)|\ge3b(S)`$.
3. For every set $`X`$ choosing one vertex per pair, every component of $`G[X]`$ is unicyclic.

For the first equivalence, fix a choice of signs. Given prescribed integer divergences $`D(v)=\pm3`$ with total zero, an orientation exists exactly when $`|D(S)|\le|\delta(S)|`$ for all $`S`$. Indeed the target outdegrees $`(5+D(v))/2`$ are integers of sum $`|E|`$; assigning one tail to each edge by bipartite matching gives this cut test. For fixed $`S`$ the largest possible $`|D(S)|`$ is $`3b(S)`$.

If every choice extends, (PS2) gives $`e(X)\le r`$ always. At $`d=0`$ the expectation calculation forces $`q=0`$ and $`e(X)=r`$ for every choice. Every component is then unicyclic, because each has at most as many edges as vertices. Conversely, the complement of a transversal is another transversal. Orient each positive unicyclic component with indegree one at every vertex, and each negative component with outdegree one there. Direct all edges between them from positive to negative. This gives the prescribed divergences.

The full response also forces a local structure on the physical perfect matching. For any two of its pairs label their endpoints $`0,1`$ and write $`a_{ij}`$ for the adjacency indicators between them. The alternating second difference of $`e(X)=r`$ under the two endpoint choices gives $`a_{00}+a_{11}=a_{01}+a_{10}`$. A nonempty such block consists of two edges sharing an endpoint, or all four edges. Each nonmatching edge consequently lies on a triangle containing one of the pair edges. The graph $`K_6`$ realizes the full response for every pairing, since each transversal induces a triangle.

## 3. Nine ports in a nonbipartite graph with the five- and eight-cut bounds

For odd $`L\ge5`$ take $`G=C_L\square Q_3`$, the Cartesian product of an odd cycle and the three-dimensional cube. Direct the cycle copies consistently and each cube layer from its even vertices to its odd vertices. This is a modulo-three orientation. The graph is simple, quintic and triangle-free.

For a shore write $`S_i`$ for its subset of the $`i`$th cube layer. Its width is

```math
       \sum_i|\delta_{Q_3}(S_i)|+\sum_i|S_i\mathbin\triangle S_{i+1}|.
```

Each nonempty proper cube subset has boundary at least three. Three or more mixed layers cost at least nine. Two mixed layers cost at least six plus at least two from variation on the cycle. A full layer and an empty layer cost at least sixteen in variation. If just one layer is mixed and all others are empty, its width is $`|\delta_{Q_3}(S_i)|+2|S_i|`$. This is five for a singleton and at least eight otherwise, because two vertices in the simple cube have boundary at least four. Complementation covers the case where the other layers are full. With no mixed layers, a proper nonempty shore has both a full and an empty layer. Thus all cuts have width at least five, and both shores having at least two vertices forces width at least eight.

Take $`z=(0,000)`$ for the root. Replace one cube edge in layer two and one in layer $`L-2`$ by two-edge paths through $`z`$. The old directions extend along these paths. All nine neighbors of $`z`$ are distinct. For any shore excluding $`z`$ the replacement preserves its boundary when it contains at most one end of the old edge and increases it by two otherwise. Both cut bounds survive. Deleting $`z`$ gives a triangle-free ordinary interior which still contains all the odd cycle copies at cube labels different from $`000`$. The displayed orientation gives a balanced nine-port prescription with a physical extension.

Pair all but one ordinary vertex in any way. Now $`s=2r`$ and $`d\le14`$, since only the nine port incidences and at most five incidences at the omitted vertex can leave the paired set. For the displayed feasible prescription, (PS1) bounds the fraction of extendible pair signs by $`\exp\!\left(-\frac{(2r-56)_+^2}{12800r}\right)`$. This shows that high cut widths and an existing rooted flow can coexist with exponentially small support on paired **vertex divergences**. The nine port directions and the vertex divergences are separate data; (PS1) bounds the latter even when all nine port directions are allowed to vary.
