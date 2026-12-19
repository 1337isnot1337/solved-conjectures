# Private colors, paths and an exception

For [Erdős 1013(ii)](https://www.erdosproblems.com/1013), consider the [palette construction](palette.md) on a vertex-critical triangle-free $k$-chromatic graph $G$. Write $S$ for the selected vertices and $1\le r\lt k$ for the palette size. We investigate the [necessary test at a single vertex](screen.md#an-obstruction-at-each-vertex). We obtain a family of edge-disjoint odd paths, a bound on the number of labels without forced representatives, and an example where even checking every vertex and coloring misses an obstruction. The ratio limit remains open.

## Exact meaning of the test

Call a constraint **private** if one of the $k-r$ labels outside the palette occurs on just one vertex. For each vertex $v$ put $Z=S\cap N(v)$ and minimize

```math
p=p_v(S)=\min_g |g(Z)|
```

over proper $(k-1)$-colorings of $G-v$. Then $S$ meets every private constraint if and only if $p_v(S)\ge k-r$ for all $v$.

Indeed, give $v$ the private color. Any vertex of the constraint must see $v$. If $g(Z)$ misses $r$ labels, choose them as the palette $A$. Conversely, if $S$ misses this constraint, each $z\in Z$ has an available label outside $A$ different from the private color. As $Z$ is independent, we can make these choices simultaneously, obtaining a coloring with at most $k-1-r$ labels on $Z$.

There is also a useful test inside **any** fixed coloring $g$. Put

```math
L_z=[k-1]\setminus g(N(z)\setminus\{v\}).
```

For any $A$ of size $r$ some $L_z$ must be contained in $A$, if the private constraints hold. For $r\ge2$ let $m$ count the labels for which no $L_z$ is that singleton. Then

```math
 |Z|\ge k-1-m+\frac{m(m-r+1)}{2(r-1)}.
```

In fact the represented singletons already cost $k-1-m$ vertices. For each list contained in the $m$ missing labels choose one pair from that list. In the resulting simple graph every $r$-set contains an edge. In a random ordering the vertices preceding all their neighbors form an independent set, of expected size $\sum_x(1+d_x)^{-1}\ge m^2/(m+2e)$ when $m\gt0$ and there are $e$ edges. This is at most $r-1$, proving the bound. In particular at fixed $r$ a selection with $|Z|=O(k\log k)$ requires singleton lists for all but $O(\sqrt{k\log k})$ labels in **every** such coloring.

## Paths forced by a minimum

Take a coloring realizing $p$, write $P=g(Z)$, and set $R_i$ equal to the set of $z\in Z$ with $L_z\cap P$ equal to the singleton $i$. These sets are all nonempty. Otherwise move every selected neighbor colored $i$ to another available color of $P$, contradicting minimality.

For each distinct $i,j\in P$ there is an odd path in $G-v$ from $R_i$ to $R_j$ using only these two colors, with interior outside $Z$. All $\binom p2$ paths can be taken at once, with **no shared edge**.

To see this, temporarily recolor every member of $Z$ having an option in $P$ other than $i,j$ to such an option. Those with both $i,j$ as options and no other option in $P$ have no neighbor of either color in $G-v$, so can be given $j$. Every remaining vertex of $Z$ is in $R_i$ or $R_j$. If no component on these two colors meets both sets, interchange the two colors on each component meeting $R_i$. This eliminates $i$ from $Z$ without introducing a new label there, which is impossible.

A shortest path between the sets in such a component has no interior vertex in $Z$. It has odd length at least three because $Z$ is independent. Its vertices kept their original colors throughout the temporary recoloring, so this is a path in the original $g$. Edges for different pairs of colors are necessarily distinct.

For example, at least $2p-|Z|$ of the sets $R_i$ must be singletons. The corresponding vertices are the branch vertices of a totally odd strong clique immersion in $G-v$ whenever this bound is positive. This means that each pair is linked by an odd path, the paths are edge-disjoint and none passes through another branch vertex. Internal vertices may be shared. When $S$ passes the private test, $2(k-r)-|Z|$ is a lower bound on the number of these branch vertices.

## Why private tests alone fail

Take graph 75, numbering rows from one and vertices from zero, of the [order-22 file](screen.md#census). Take $r=2$ and select every vertex except 12 and 19. The following five independent classes give a proper coloring.

| Role | Vertices |
| --- | --- |
| Outside | 0, 5, 17 |
| Outside | 7, 9, 16, 20, 21 |
| Outside | 13, 18 |
| Palette | 1, 3, 6, 8, 12, 15 |
| Palette | 2, 4, 10, 11, 14, 19 |

The intersection of the three outside neighborhoods is exactly the two omitted vertices. Thus the selected set fails the full criterion. Yet it passes **every** private test. To check this last assertion directly, any four-coloring of $G-v$ has all four colors on $N(v)$ or it extends to $G$. Failure requires that both omitted vertices be neighbors of $v$, with two distinct colors absent from the selected neighbors. The possible $v$ are 0, 5, 7, 13, 18 and 21. In each case fixing colors 2 and 3 on 12 and 19, restricting the other neighbors to 0 and 1, and trying all proper extensions gives zero. I checked these six cases separately with recursive list coloring.

Here is a reproducible stronger check. Use the [same commands and pinned input](screen.md#replay) for the updated [census](census.cpp). In addition to all constraints, retain a second family restricted to singleton outside classes. Passing to maximal $r$-colorable sets as in the census is valid for this family too. A singleton outside class cannot disappear during enlargement, since that would give a $(k-1)$-coloring. After taking upward closures on the **omitted** vertices, the difference consists precisely of selections that pass the private test and fail the full test.

Across all 80 graphs and $r=2,3,4$, the only difference is on graph 75 at $r=2$. It has one minimal missed mask, $528384=2^{12}+2^{19}$. The 277 false positives break down as follows.

| Number selected | 15 | 16 | 17 | 18 | 19 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Passing private tests only | 8 | 75 | 115 | 64 | 14 | 1 |

The minimum number selected is still 15 on this graph with either test. Equality of the two minima therefore hides a genuine difference between the constraints, even among minimum selections for the private test.

For the full criterion one further restriction applies. Fix the outside classes and write $T$ for their complement and $W$ for the intersection of their neighborhoods. In **every** proper $r$-coloring of $T$, each color meets $W$. Otherwise its independent class could move, point by point, to available outside colors, saving a color. This also holds after moving any collection of vertices of $T$ legally to the outside classes, with the intersection recomputed. Bounding the cost of meeting all such constraints is still the missing step.

Research only, with author checks and no independent review or Lean verification.
