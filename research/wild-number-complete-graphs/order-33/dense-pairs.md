# At most 358 tight pairs on 34 points

In any one-factorization of $`K_{34}`$, call two colours **tight** when their matchings form seven alternating squares and one alternating hexagon. Write $`G`$ for the graph of tight pairs on the 33 colours, $`T`$ for its edge count and $`S`$ for the number of alternating squares summed over all pairs.

**Theorem.** $`T\le358`$ and $`S\le3526`$. The second bound follows from $`S\le6\binom{33}{2}+T`$. [Lean proves both](../WildNearBound.lean) independently of the probability estimates. Substitution in the [first estimate](README.md#two-bounds-for-the-winning-fraction) gives

```math
137281p\ge310.0172-m+0.045n_2.
```

This is positive for $`m\le310`$ at any prescribed root. The [Lean transfer](../WildNearApply.lean) assumes the estimate explicitly. The [previous argument](tight-pairs.md) gave $`T\le363`$ and a cutoff of 309. We retain its three-colour geometry, then count the constraints from many overlapping triangles.

## Four-cliques

Every clique of size at least four preserves a [common ten-set](../WildTightFinish.lean). Indeed choose a triangle with a ten-point exceptional region inside an initial four-clique. The [same argument for the fourth colour](tight-pairs.md#four-colours-preserve-ten-points) applies to each other member. The ten-set contains the hexagon of every pair, since the other components have size four.

Eight such colours would commute on the other 24 points. Each orbit has size a power of two by [the commuting involution argument](../many_commuting.md). It contains at least nine points, including the eight distinct partners of any one point. Thus it has size 16, impossible for a partition of 24. [Lean builds the orbits](../WildNearOrbit.lean) by adding one generator at a time.

A nine-set with at least 35 edges contains an eight-clique. Start the [four-clique deletion bound](tight-pairs.md#bounding-the-number-of-tight-pairs) at 34 edges instead. For orders 13, 17, 21, 25 and 29 take the larger of the Turán bound and the preceding bound plus $`2n+8`$. This gives 68, 110, 160, 218 and 284. If $`G`$ contains a four-clique, [one last deletion](../WildNearFour.lean) gives $`284+74=358`$.

## Two maximum degree cuts

Suppose now that $`G`$ is four-clique-free with at least 359 edges. The general tripartite conclusion in this range also follows from Brouwer's theorem, as stated in [Korándi, Roberts and Scott, Theorem 1.1](https://people.maths.ox.ac.uk/scott/Papers/turanstability.pdf#page=2). Here are the elementary counts used in Lean.

Take a vertex $`a`$ of maximum degree $`k\ge22`$. Set $`N=N(a)`$ and $`A=V(G)\setminus N`$. The triangle-free graph on $`N`$ has maximum degree $`l`$. Take the neighbourhood $`L`$ of such a vertex within $`N`$, and put $`B=N\setminus L`$, $`b=k-l`$. Then $`L`$ is independent. Summing degrees over $`A`$ in $`G`$ and over $`B`$ in $`N`$ gives

```math
359\le e(G)\le(33-k)k+e(N),\qquad
e(N)\le bl,\qquad 2e(N)\le kl.
```

[These inequalities](../WildNearNested.lean) leave just the following rows. The last column is $`(33-k)k+bl-359`$.

| $`k`$ | $`b`$ | $`l`$ | Slack |
| ---: | ---: | ---: | ---: |
| 22 | 11 | 11 | 4 |
| 22 | 10 | 12 | 3 |
| 22 | 9 | 13 | 0 |
| 23 | 11 | 12 | 3 |
| 23 | 10 | 13 | 1 |
| 24 | 12 | 12 | 1 |
| 24 | 11 | 13 | 0 |

For either cut the degree sum counts internal edges on the first side twice. Thus the number of missing cross edges is at most twice the slack, hence at most eight. In particular two vertices of $`B`$ have a common neighbour in $`L`$, so $`B`$ is independent. Now the number $`\delta`$ of missing $`B,L`$ edges is at most the slack itself.

We show below that the four rows with $`k\ge23`$ are impossible. For $`k=22`$, an edge inside $`A`$ would have at least 14 common neighbours in $`N`$. These form an independent set by four-clique-freeness. The remaining at most eight vertices could meet at most $`8l\le104`$ edges in $`N`$, whereas $`e(N)\ge117`$. So $`A`$ is independent too. Counting degrees in $`B`$ gives $`359\le22(22-l)+11l`$, forcing $`l=11`$. Thus all three parts have size 11 and [at most four cross edges are missing in total](../WildNearBalanced.lean).

## Hexagon counts at a vertex

Fix a colour $`a`$ and two disjoint sets $`B,L`$ of its tight neighbours. Write $`b=|B|`$, $`l=|L|`$, $`k=b+l`$, $`E=e(B,L)`$ and $`\delta=bl-E`$. For each neighbour $`c`$ write $`X_c`$ for the six vertices of the $`ac`$-hexagon. Use the colour letters for the corresponding partner involutions. Define

```math
r_x=\#\{b'\in B:x\in X_{b'}\},\qquad
s_x=\#\{c\in L:x\in X_c\},\qquad
Q=\sum_x r_xs_x.
```

In this section $`x`$ ranges over the **34 points**. We will use the following consequence of [the triangle analysis](tight-pairs.md#three-colours). For $`b'\in B,c\in L`$ joined by an edge, put $`X=X_{b'}, Y=X_c`$ and let $`Z`$ be the $`b'c`$-hexagon. For some $`i=0,1,2`$ all pairwise intersections have size $`6-2i`$, the triple intersection has size $`6-3i`$ and the exceptional region has size $`6+4i`$.

### Counting diagonals

For a colour set $`D`$ let $`U_D`$ count pairs $`(c,w)`$ with $`c\in D`$ and $`w\notin X_c`$ for which the diagonal $`w\,a(c(w))`$ of the $`ac`$-square has colour in $`D`$. Each $`c`$ has 28 such candidate points before testing the diagonal colour. We have

```math
8E+U_B\le28b+2Q,\qquad 8E+U_L\le28l+2Q.
```

Indeed if $`i`$ is even, the $`7-i`$ squares of $`ab'`$ off the exceptional region are permuted by $`c`$, so it fixes one setwise. Both diagonals have colour $`c`$. In particular $`8\le2|X\cap Y|`$ plus the number of $`ab'`$-square points with diagonal colour $`c`$, also when $`i=1`$. Sum over cross edges. The diagonal points used by the opposite class are disjoint from those counted by $`U_B`$. Interchange the classes for the second inequality. See [the square count](../WildNearReserve.lean).

### Counting arrivals

For $`x\in Y\setminus X`$, [following the two partners](../WildNearTurn.lean) gives $`b'(x)\notin Y`$ and $`c(b'(x))\in X`$. Here is a derivation using [the toggle lemma](../WildTightInteraction.lean). First suppose $`x\in Z`$. Moving by $`b'`$ toggles membership of $`Y`$, so $`w=b'(x)`$ lies outside $`Y`$. Put $`u=c(w)`$. If $`u`$ also lies outside $`X`$, it belongs to $`Z\setminus Y`$ and $`b'(u)`$ lies in $`(Y\cap Z)\setminus X`$. It differs from $`x`$ because $`c`$ has no fixed point, and from $`c(x)`$ because $`b'`$ and $`c`$ do not commute at $`x`$. Thus $`(Y\cap Z)\setminus X`$ contains at least two points, namely $`x`$ and $`b'(u)`$. Its size is $`i`$, so $`i=2`$ and the triple intersection is empty. Then $`c(x)`$ belongs to it too, a contradiction. If $`x\notin Z`$, use the first case at $`a(x)\in Z`$ and commute $`a`$ past $`b'`$ at $`x`$ and past $`c`$ off $`Y`$.

For fixed $`b'`$ and $`x\notin X`$, discard the non-neighbours of $`b'`$ among the $`s_x`$ choices. If $`h`$ remain, their destinations $`c(w)`$ are distinct points of $`X`$, so $`h\le6`$. At least $`2(h-3)_+`$ destinations have their $`a`$-partners among those destinations. For each of them the diagonal colour at $`w`$ is another member of $`L`$, so $`(c,w)`$ is counted by $`U_L`$.

Summing the first observation at a fixed point, and then the second over all points, gives the [arrival bounds](../WildNearPressure.lean)

```math
(b-r_x)(s_x-6)_+\le\delta,\qquad
2\sum_x (b-r_x)(s_x-3)_+\le12\delta+6U_L.
```

The second needs $`r_y\le6`$ at every point $`y`$. Each missing edge costs at most twice the six points of its hexagon. A given $`(c,w)`$ is used at most $`r_{c(w)}`$ times since $`c(w)\in X_{b'}`$, and $`w`$ determines $`x`$ once $`b'`$ is known. Both bounds also hold with the classes interchanged.

### Bounding the overlap

Consider the last four rows of the table and also $`b=l=11`$ with $`\delta\le2`$. The first arrival bound and its reverse imply that at each point either $`r_x=b,s_x=l`$ or both loads are at most six. Indeed if $`r_x\lt b`$, successive applications give $`s_x\le9,r_x\le7,s_x\le7,r_x\le6,s_x\le6`$. If $`r_x=b`$ then $`b\ge10`$ forces $`s_x=l`$.

For any set of $`k`$ tight neighbours and any union $`H`$ of $`a`$-edges with $`z=|H|`$ let $`v`$ be the sum of the loads over $`H`$. Put $`e=z(z-2)`$. Then

```math
v\le2k+e,\qquad 2v\le6k+e,\qquad v\le6k.
```

Indeed if $`h=|H\cap X_c|`$, then $`h`$ is even and at least $`2h-6`$ vertices of $`H`$ have their $`c`$-partner in $`H`$. The same count is at least $`h-2`$ by checking $`h=0,2,4,6`$. Sum over $`c`$. There are only $`e`$ ordered pairs of distinct points of $`H`$ after removing the $`a`$-edges. See [the load bounds](../WildNearLoad.lean).

If all loads $`r_x,s_x`$ are at most six, apply this to $`H=\{x:r_x+s_x>t\}`$, which is preserved by $`a`$. For each odd $`t`$ from 1 to 11 maximize

```math
\min(2k+e,3k+e/2,6k,12z)-tz
```

over even $`0\le z\le34`$. This bounds $`\sum_x(r_x+s_x-t)_+`$. The [six bounds](../WildNearCutoffs.lean) sum to a bound on $`Q`$ since $`rs\le\lfloor(r+s)^2/4\rfloor=\sum_t(r+s-t)_+`$ for $`r+s\le12`$.

| $`k`$ | 1 | 3 | 5 | 7 | 9 | 11 | Sum |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 22 | 118 | 90 | 66 | 42 | 18 | 4 | 338 |
| 23 | 124 | 96 | 69 | 45 | 21 | 5 | 360 |
| 24 | 130 | 102 | 74 | 48 | 24 | 8 | 386 |

If instead some point lies on all the hexagons, its entire $`a`$-edge does. Call this a **common edge** for the neighbourhood. Any other $`a`$-edge occurs in at most four of those hexagons. Indeed apply $`v\le2k+e`$ to the four points of the two edges, restricting to neighbours containing both edges. At the other 32 points $`r_xs_x\le r_x+s_x`$ because $`r_x+s_x\le4`$. Thus [in this case](../WildNearCentral.lean) $`Q\le2bl+4k`$.

Both bounds violate $`8E\le28b+2Q`$ in every row with $`k=23,24`$. For $`b=l=11`$ and $`\delta\le2`$ suppose there is no common edge. Use

```math
20rs\le12\big((11-r)(s-3)_++(11-s)(r-3)_+\big)+30(r+s)
```

for $`0\le r,s\le6`$. Summing and using both arrival bounds gives

```math
20Q\le144\delta+36(U_B+U_L)+3960
\le288+36(4Q-1288)+3960.
```

Here $`E\ge119`$ gives $`U_B,U_L\le2Q-644`$. Hence $`124Q\ge42120`$, contradicting $`Q\le338`$. This [forces a common edge](../WildNearDense.lean).

## Two adjacent colours

Among the three cuts between parts of size 11, two have at most two missing edges each. In the part opposite each such cut choose a vertex joined to every vertex of the other two parts. At most four vertices of each part are affected by any missing edge. The chosen colours $`a,b`$ are adjacent and have eleven common neighbours in the third part. Their respective common edges $`P,Q`$ are both in the $`ab`$-hexagon $`X`$.

For each common neighbour $`c`$ let $`Y,Z`$ denote the $`ac,bc`$-hexagons. We have $`P\subseteq Y`$ and $`Q\subseteq Z`$.

* If $`P,Q`$ meet, $`X\cap Y\cap Z`$ is nonempty, so $`i=0`$ or $`1`$. Each $`c`$ uses an internal edge of $`X`$. There are just nine such edges left after removing the six of $`a,b`$.
* If they are disjoint, at most seven neighbours have even $`i`$ by the fixed-square count. For $`i=1`$ the common triangle $`X\cap Y\cap Z`$ meets both $`P`$ and $`Q`$, since its size is three and the respective pairwise intersections have size four. Each colour has an edge in that triangle since the corresponding four-set is paired internally. Choose $`z`$ on $`P`$ and $`w`$ on $`Q`$ in the triangle. Its edge $`zw`$ has colour $`c`$ since the edges $`P,Q`$ are disjoint. The remaining vertex must be $`b(z)=a(w)`$. Indeed the opposite assignment would put that vertex in both $`P,Q`$. Hence $`c(z)=a(b(z))`$ and [the two possible endpoints](../WildNearTriangle.lean) allow at most two such colours.

Either way there are [at most nine common neighbours](../WildNearJoint.lean). This [contradiction](../WildNearCentres.lean) proves the theorem.

## An example at 310

The [example generator](near_pairs.py) constructs three cyclic Steiner systems of order 13 with the same three-point block and otherwise disjoint point sets. It uses the translates of $`\{0,1,4\},\{0,2,7\}`$ modulo 13. The 76 resulting triples give three records each. Split the remaining pairs by the three private groups of ten. For each row $`i`$ and column $`j`$, take the three symbols $`z,u,v`$ from the Latin squares in the script. Colour $`ij`$ by $`z`$, $`iu`$ by $`j`$ and $`jv`$ by $`i`$. The root edge at each point takes that point's colour.

The script also checks each six-bit entry of the [packed matching table](../WildNearPalette.lean). In 33 cells the three entries agree and in 67 cells they are pairwise different. Since each cross-group triple determines its cell, $`n_3=109,n_2=0,n_1=201`$. Group this list into consecutive triples.

```text
23 27 3   8 10 26   6 4 24   22 29 16   19 15 0   17 21 2
14 9 28   5 18 7    25 11 12 30 32 13   20 31 1
```

Colours 8 and 28 isolate the second and seventh triples. The script checks all 495 single exchanges and the two repairs $`23\leftrightarrow26`$ and $`4\leftrightarrow28`$, which together win in either order. A direct proof only needs to check single exchanges between the two isolated triples. Colour 10 fails on all of those since its component on the first and third triples is unchanged.

Starting instead from the winning partition, undo the disjoint swaps $`19\leftrightarrow26`$ and $`1\leftrightarrow22`$. In the resulting start the first, fourth, fifth and eleventh triples are isolated by colours 27, 1, 15 and 20 respectively. A single exchange can touch only two of them.

[Lean counts the labels](../WildNearLabels.lean) via the 327 squares at the root and the fact that every one has a third matching. [Lean verifies both starts](../WildNearWitness.lean), the win and the sharp graph values for this example without assuming the probability estimate. The numerical cut test uses [the earlier cut masks](../WildExchangeCuts.lean). The Python check tests both starts by graph traversal after deleting the root.

Only one colour pair is tight here. This example also passes the earlier estimate with its actual cycle count. It shows that the support size 310 occurs. We do not claim sharpness of this cutoff or of the lower bounds on the numbers of wins and starts.
