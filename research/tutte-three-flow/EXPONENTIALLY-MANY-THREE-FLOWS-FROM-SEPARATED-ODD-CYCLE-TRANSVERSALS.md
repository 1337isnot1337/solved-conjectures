# Exponentially many three-flows from separated odd-cycle transversals

Let $`G`$ be a connected simple quintic graph on $`n`$ vertices. A set $`Z`$ is an odd-cycle transversal if $`G-Z`$ is bipartite. Write $`h>0`$ for a lower bound on the edge expansion, so $`|\delta(S)|\ge h|S|`$ for $`|S|\le n/2`$. Given a positive integer $`L`$, set

```math
 R=5L+\left\lceil\log_4(15L/h)\right\rceil,\qquad
 B=1+5(4^{2R}-1)/3 .
```

Suppose the radius-$`R`$ balls about the vertices of $`Z`$ induce trees and each vertex belongs to at most $`L`$ of those balls. Then **every balanced extension of any proper two-coloring of $`G-Z`$ gives a nowhere-zero three-flow on $`G`$**, and a balanced extension always exists. For $`L=1`$ it suffices that the centers are at mutual distance greater than $`2R`$ and their balls induce trees.

If $`G`$ has girth greater than $`2R+1`$, then under the same overlap hypothesis its number of physical ternary flows in fixed reference directions satisfies

```math
                      F_G(3)\ge 2^{\lfloor n/(40B)\rfloor}.
```

At $`L=1`$ this gives an exponent bounded below by a universal constant times $`h^2n`$, up to the integer part. The cardinality of $`Z`$ is unrestricted. The last section constructs examples with minimum transversal size $`\Theta(n)`$ and bounded cyclic edge connectivity.

## Cut inequalities on the original graph

Use signs $`\sigma_v=\pm1`$ for the colors and put $`d(S)=\sum_{v\in S}\sigma_v`$. A balanced assignment prescribes divergences $`3\sigma_v`$. It can be oriented exactly when $`3|d(S)|\le|\delta(S)|`$ for every shore. Indeed, assign one endpoint as the tail of each physical edge by integral bipartite matching, with endpoint quotas four at positive vertices and one at negative vertices. The Hall inequalities after summing the degrees on a shore give precisely the indicated two-sided cut condition. [The orientation criterion and its proof](SMALL-ODD-CYCLE-TRANSVERSALS-IN-QUINTIC-GRAPHS.md#orienting-a-bisection-with-few-monochromatic-edges).

In a coloring proper off $`Z`$, let $`m(S)`$ count internal monochromatic edges of $`S`$. Internal opposite-color edges cancel in the signed degree sum. Thus

```math
           5|d(S)|\le|\delta(S)|+2m(S)
                        \le|\delta(S)|+10|Z\cap S|.
```

Consequently width at least $`15|Z\cap S|`$ suffices on this shore. It suffices to test connected shores of order at most half the graph, by balance and additivity on connected components. A connected forest shore already has width $`3|S|+2`$ for every coloring. The only shores to test are therefore connected and cyclic.

Fix any proper coloring off $`Z`$, and write $`d_0`$ for its signed sum. Cancellation on its internal edges gives $`5|d_0|\le5|Z|`$ from the edges going to $`Z`$. Also $`d_0\equiv |Z|\pmod2`$ because $`n`$ is even. Assigning exactly $`(|Z|-d_0)/2`$ vertices of $`Z`$ the positive sign balances the coloring.

## Width forced by tree neighborhoods

For a connected cyclic shore $`S`$ and $`z\in Z\cap S`$, the component of $`z`$ in its radius-$`R`$ tree ball intersected with $`S`$ has a path from $`z`$ to its sphere. Otherwise the whole connected shore lies inside the tree. Take the first $`j`$ vertices of this rooted path, for $`1\le j\le R`$. They have $`3j+1`$ outward side branches disjoint inside the ball: four at the root and three at each later vertex. Count the attaching edge as part of a branch. A branch either contains a physical cut edge inside the ball or consists entirely of shore vertices after its attachment. In the latter case it contains at least $`4^{R-j}`$ shore vertices, by quintic regularity.

Let $`b_z`$ count cut edges with both ends in this ball. The preceding disjoint alternatives give

```math
 b_z+4^{j-R}|S\cap B_R(z)|\ge3j+1 .
```

On summing over the centers on the shore, each shore vertex and each cut edge occurs at most $`L`$ times. This proves the local estimate

```math
 (3j+1)|S\cap Z|\le
 L\bigl(|\delta(S)|+4^{j-R}|S|\bigr).
```

For $`|S|\le n/2`$ take $`j=5L`$ and use $`4^{j-R}/h\le1/(15L)`$. It follows that $`|\delta(S)|\ge15|S\cap Z|`$. The orientation criterion gives the first assertion.

## Counting physical flows

Reduce $`Z`$ to an inclusion-minimal transversal, retaining its neighborhood hypotheses, and write $`t=|Z|`$. In every proper coloring off $`Z`$, each vertex of $`Z`$ sees both colors outside $`Z`$. Otherwise that vertex could be restored to the bipartite graph. Its external signed neighbor sum has absolute value at most three. The signed degree sum off $`Z`$ therefore gives $`|d_0|\le3t/5`$. The required number $`k=(t-d_0)/2`$ of positive signs at the centers lies in $`[t/5,4t/5]`$. The $`\binom tk`$ choices give distinct divergence assignments and hence distinct flows. Since $`\binom tk\ge2^{\min(k,t-k)}`$, for $`t\ge n/(8B)`$ this already gives the claimed count.

For $`t<n/(8B)`$, fix one balanced assignment obtained above. Choose $`q=\lfloor n/(40B)\rfloor`$ pairs, each with one vertex of each sign. Keep all $`2q`$ vertices at distances greater than $`2R`$ from each other and from $`Z`$. The greedy choice is possible because the excluded radius-$`2R`$ balls together have at most $`B(t+2q)<n/2`$ vertices, while each sign class has size $`n/2`$. All new radius-$`R`$ balls induce trees by girth. They are disjoint from the old balls and from one another. Exchanging the signs on any chosen subcollection of pairs preserves balance, and the coloring remains proper off the enlarged transversal. The first assertion therefore realizes all $`2^q`$ divergence assignments physically.

## An unbounded minimum transversal at bounded cyclic width

Fix $`h=1/40`$, use $`L=1`$ in the radius above, and take an integer $`D>\max(2R+2,4/h)`$ and an odd integer $`p>D+2`$. Begin with a random lift of the two-vertex graph with five parallel edges, viewed as five independent perfect matchings. Its first three matching colors alone form a cubic bipartite graph with second adjacency eigenvalue at most $`2.9`$ with probability tending to one, since $`2\sqrt2<2.9`$. The event that the full five-color graph has girth greater than $`4p+4`$ has limiting probability strictly positive by the finite joint Poisson law for cycles, including digons. Fix one finite template satisfying both conditions. [Bordenave and Collins, random-lift spectrum](https://doi.org/10.4007/annals.2019.190.3.3). [Greenhill, Janson and Ruciński, Lemma 5.1 on cycle counts](https://web.maths.unsw.edu.au/~csg/papers/lifts.pdf#page=18).

In larger lifts of this fixed template, use the identity permutations for each edge of the last two colors and independent uniform permutations for the first three. The first three colors form a random lift of the fixed connected cubic subgraph. Its old second eigenvalue is at most $`2.9`$; its new eigenvalues likewise meet this bound with probability tending to one. The centered indicator of a shore of at most half the order has Laplacian quadratic form its cut width and squared norm at least half its order. Thus the cubic subgraph alone has edge expansion at least $`(3-2.9)/2=2h`$. The full lift still has girth greater than $`4p+4`$, since a cycle projects to a closed nonbacktracking walk. The final two colors form a spanning collection of disjoint even cycles of lengths bounded by the order of the fixed template, because their permutations are identities. First reserve a single cycle in the cubic subgraph of length $`O(\log n)`$. Such a cycle exists by breadth-first growth in degree three. Omit every two-color cycle at distance at most $`D`$ from the reserved cycle, which discards only $`O_D(\log n)`$ vertices because the two-color cycles have bounded length. From the rest greedily retain cycles at mutual distance greater than $`D`$. Each choice excludes only boundedly many cycles of bounded length, so a linear number is retained. Include the reserved cubic cycle in the collection to be switched.

On each such even cycle enumerate its vertices cyclically from $`x_0`$. Delete $`x_0x_1`$ and $`x_px_{p+1}`$, and add $`x_1x_p`$ and $`x_0x_{p+1}`$. These edges close the two residual paths into disjoint odd cycles, one of length $`p`$. Both new edges are monochromatic in the host bipartition. After all deletions and before the additions, endpoints of *distinct* deleted edges have mutual distance at least $`D`$. For the two deleted edges in one cycle, their short connecting arcs in the host have lengths between $`p-1`$ and $`p+1`$ and are geodesic by the host girth. The two ends of the same deleted edge have distance at least the old girth minus one after deletion. The new edges form a matching. A cycle using one of them must traverse an old-graph segment between distinct endpoints, of length at least $`D`$. The resulting simple graph has girth greater than $`2R+1`$. One chosen end of each new edge gives a transversal whose centers are at mutual distance at least $`D`$, since a path between different new edges must also traverse such a segment. Its size is minimum, by the disjoint odd cycles.

The designated cubic subgraph changes by one switch and now contains two disjoint odd cycles. It retains edge expansion at least $`h`$. A smaller shore of order at least $`2/h`$ loses at most two from its initial width of at least $`2h|S|`$; below that order the cubic graph induced on the shore was a forest by girth, with width at least $`|S|+2`$. Hence the full graph has expansion at least $`h`$. The new graph is five-edge-connected: a cut of width at most four would have a smaller shore of order at most $`4/h`$, a forest by the girth bound $`D`$, and hence width at least five. The short odd cycle of length $`p`$ gives a cyclic cut of width at most $`3p`$, since the other newly made odd cycle lies outside it. Thus the minimum vertex and edge bipartization numbers are both linear in the graph order, while cyclic width is bounded. The [earlier global bound using edge bipartization and cyclic width](CYCLIC-EDGE-CONNECTIVITY-AND-EDGE-BIPARTIZATION-IN-QUINTIC-GRAPHS.md) does not cover this family for large $`n`$. A general proof still needs a realization when odd-cycle transversals have concentrated neighborhoods or the graph has narrow cyclic shores.
