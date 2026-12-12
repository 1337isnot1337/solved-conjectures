# An obstruction to using separate two-vertex cells

Let $G$ be a simple planar path-pairable graph of even order $n$. Write $H$ for the number of its vertices of degree at least four.

**Theorem.** We have
```math
63\Delta(G)+22H\ge28n-O(1).
```
In particular, for bounded $H$ the maximum degree must be at least $4n/9-O(1)$. Moreover, in any sequence with $\Delta(G)=2n/5+o(n)$,
```math
H\ge (37/110-o(1))n,\qquad |E(G)|\ge(587/220-o(1))n.
```

This restricts a possible improvement of the [upper bound](README.md). The separate two-vertex cells used in the [restricted routing theorem](exact-routing.md) have degree three away from the hubs. Reweighting them alone cannot attain the leading constant $2/5$ for all pairings.

## 1. A cut with a choice of free components

For the first assertion suppose $\Delta\le 9n/20$, since otherwise it holds immediately. Use the [five-hub theorem](LOWER.md) and the [strip reduction](exact-lower.md). There are $N=n-O(1)$ good nonhubs, each adjacent to its two support hubs. After deleting boundedly many edges we retain those hub incidences and a union of paths on good vertices, with each path consisting of a single type. Include isolated good vertices as paths of order one.

We may take subsequences so all type proportions converge. The positive limiting types have minimum degree at least three on the five hubs by Sections 3 and 4 of the five-hub proof. By planarity there is a missing type $AB$. Label the other hubs $1,2,3$. All six spokes $Ai,Bi$ have positive limiting proportions. Write $d_v$ for the number of good neighbours of hub $v$.

Fix one of the six spokes $uv$ and put its two hubs on the left. Let $m$ be its number of good vertices and $D=d_u+d_v$. The other three hubs are on the right. There are $j=N-D+m$ good vertices entirely on the right. Here $j-m=N-D$ is positive and linear in $n$. Also $j\le N/2$ for large orders. Otherwise take the cut with those $j$ vertices and the right hubs on one side and every crossing type on the left. It has at most $N-m-j+O(1)$ edges but the smaller side has size at least $N-j-O(1)$, impossible since $m$ is linear.

Pair the $m$ left vertices to distinct right vertices, then the remaining right vertices to $j-m$ crossing vertices called pinned. This leaves
```math
f=N-2j=2D-2m-N
```
free crossing vertices. Write $s$ for the number of crossing vertices on paths of order at most three, and $b$ for the number on longer paths. Choose the free vertices first from the short paths. We can take whole path components except for splitting at most one by a single extra edge deletion. Thus there are $\min(f,s)$ selected short vertices and $(f-s)_+$ other free vertices, with bounded changes to the categories at a split.

## 2. Charging the loss

Pair free vertices within the following groups, setting aside a bounded remainder from each rule. Pair any remaining vertices of the whole graph arbitrarily. Use the counting argument and notation of [Sections 1 and 2 of the rounded lower bound](exact-lower.md). After discarding paths on deleted edges and the exceptional pairs it gives
```math
2m\le f-(U+2W+2X-2K)+O(1).
```
Here $U$ counts unused hub edges on free vertices, $W$ counts same-side hub traversals through them, $X$ counts free pairs whose terminal segments attach on opposite sides, and $K$ counts free pairs routed directly, without a hub. Charge $U$ and the two ends of each same-side traversal at their free vertices, and the contributions from pairs to their groups. Only boundedly many groups are affected by discarded paths.

* Pair isolated vertices in twos and pair components of order three in twos, matching across the two components in each case. There are no direct paths for these demands. Every intact component of odd order has at least one unused hub edge. Its used degree sum is odd, and the internal edges contribute an even number.
* Group components of order two by threes. Put one demand between each two of the three components, using both positions in every component. No direct path is possible. The charge of an intact group is even by parity at the six terminals. If it were zero, all hub edges would be used, and each component would use its internal edge. In each component the two terminal segments use two of the four hub edges, and the remaining traversal uses one to each side. Hence the terminal sides in the component are opposite. Each demand has equal terminal sides, giving three reversals around a cycle. This contradiction gives charge at least two.
* Concatenate the remaining free paths in any order and use the fourteen-position groups and demands of [Section 2](exact-lower.md). Each intact group has charge at least one. Missing links at boundaries between paths only restrict the possible matchings. A direct route must still use all consecutive links between its endpoints.

It follows that
```math
2m\le f-\tfrac13\min(f,s)-\tfrac1{14}(f-s)_++O(1)
     =\tfrac23 f+\tfrac{11}{42}(f-s)_++O(1).
```
In particular, since $(f-s)_+\le b$,
```math
5m\le 2D-N+\tfrac{11}{28}b+O(1).
```

## 3. Summing the six cuts

Put $a=d_A+d_B$ and $T=d_1+d_2+d_3=2N-a$. Summing $m$ over the spokes gives $a$. Summing $D$ gives $3a+2T$. Each type crosses at most four of these six cuts. Each long component of order $q\ge4$ has $q-2\ge q/2$ interior vertices of degree at least four in $G$. Thus the six values of $b$ sum to at most $8H$, giving
```math
3a\le 2N+\tfrac{22}{7}H+O(1).
```
Use $3\Delta\ge T$ to obtain the first assertion. All losses were bounded on the subsequence. If the claimed additive error were unbounded, taking a sequence with error tending to infinity and then the subsequence above would contradict this bound.

## 4. At the two-fifths threshold

Suppose now $\Delta=2n/5+o(n)$. Take limits after dividing counts by $n$, passing to another subsequence if needed. The [structure theorem](exact-lower.md) gives equal spoke masses $x_i$ for $Ai,Bi$, with sum $2/5$ over the three indices. Denote the limiting proportion on short components of all types together by $S$. For a cut of index $i$ let $\sigma$ be the limiting short crossing proportion. The free proportion is $F=3/5-2x_i$. Section 2 gives
```math
2x_i\le\tfrac{13}{14}F-\tfrac{11}{42}\min(F,\sigma).
```
If $x_i>3/25$ then $2x_i>2F/3$, whence $\sigma\lt F$ and
```math
\sigma\le (117/5-162x_i)/11 .
```
If all three indices satisfy this strict threshold, sum over the six cuts. Each type crosses at least three of them. Thus $3S\le54/55$.

Otherwise just one index can be at most $3/25$, since each $x_i\le13/90$. The other two sum to at least $7/25$. Use their four cuts. Every type crosses at least two of them. Hence
```math
2S\le 2(234/5-162\cdot 7/25)/11=72/275 .
```
In both cases $S\le18/55$. The long paths therefore give $H/n\ge37/110-o(1)$.

Finally, only boundedly many path components can have odd order in this regime. Indeed, pair the good vertices by disjoint types as in [Sections 3 and 4](exact-lower.md), setting aside at most one. After bounded losses every surviving path uses at least four hub incidences, so only boundedly many hub edges are unused. A component of odd order all of whose terminals survive needs at least one unused hub edge by parity. Thus the short components have at least half as many internal edges as vertices up to a bounded error. The long ones have at least three quarters as many. Including the $2N$ hub incidences gives limiting edge density at least
```math
2+\tfrac12+\tfrac14(1-18/55)=587/220 .
```
The subsequence argument gives both bounds for the original sequence.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1655) · [Source review](REVIEW.md). This is partial progress on [Problem 16](https://doi.org/10.37236/7291). Cinna Davis directed the research. Codex developed and checked the argument on 12 December 2026. No independent review or Lean verification is claimed.
