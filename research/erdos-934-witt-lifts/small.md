# A common-neighborhood bound for exact lifts

Research on [Erdős 934](https://www.erdosproblems.com/934) for [issue 1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357). OpenAI Codex and Cinna Davis, 27 December 2026.

**Theorem.** A graph with line diameter at most three mapping locally surjectively to the truncated Witt graph and attaining $`(253/225)d^3`$ edges at maximum degree $`d>15`$ must have $`d=15a`$ with $`a\ge21`$. At $`a=21`$, any pair of distinct points in one fiber lies in at most four **distinct** neighborhoods from any other fixed fiber.

The [earlier counting argument](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/WITT.md) gave $`a\ge18`$. The new bound uses two overlapping blocks at once. We impose no coordinate, field or product conditions. Even one example with $`a>1`$ would have consequences for [Kumar, Mohar and Pragada, Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4) by [the propagation theorem](https://github.com/1337isnot1337/solved-conjectures/blob/f02d3f63722a3a30fb9d0128413b50e022267778/research/erdos-934-witt-lifts/one-lift.md). The unrestricted problem remains open here.

## Blocks

Use the equality characterization in the earlier counting argument. The fibers have $`a^2`$ points, the edges between adjacent fibers form $`a`$-regular bipartite graphs, and each two-edge path of the base with distinct ends has exactly one lift between prescribed points above its ends.

We give the local bounds for a general base of valency $`q+1`$, with $`q\ge2`$, and write $`k=a-q>0`$. In a fiber $`X`$, the blocks of color $`i`$ are the neighborhoods in $`X`$ of points of the corresponding adjacent fiber. Each point lies in $`a`$ blocks of each color, counting repetitions. Blocks of different colors meet in exactly one point. Thus two distinct points of $`X`$ lie together in blocks of at most one color. Write $`S_i(x)`$ for the points different from $`x`$ that lie with it in a block of color $`i`$.

Distinct blocks $`B,C`$ of one color meet in at most $`k`$ points. Indeed the blocks of the other $`q`$ colors through any point of $`B\setminus C`$, one per color, hit $`C`$ in different points outside $`B`$. The same argument at the opposite fiber applies to the neighborhoods of two points in $`X`$.

## Two centers

Suppose $`u,v`$ are distinct points in a block of color $`i`$. Then
```math
|S_i(u)\cap S_i(v)|\le a^2-2-2q(a-1)+q(q-1)=k^2+q-2 .
```

To prove this, take another color $`j`$ and let $`Y`$ be its adjacent fiber. The two neighborhoods in $`Y`$ of $`u,v`$ are disjoint. Choose a block in $`Y`$ of any color other than the one leading back to $`X`$. It hits these two neighborhoods in distinct points $`y,y'`$. The neighborhoods of $`y,y'`$ in $`X`$ are therefore disjoint, since they already share a neighbor outside $`X`$. We have obtained disjoint blocks of color $`j`$ through $`u,v`$ respectively.

Do this for each of the $`q`$ other colors. Outside the two centers, each group of blocks through a fixed center has $`q(a-1)`$ points in its union. The two unions outside the centers overlap in at most $`q(q-1)`$ points, by disjointness for equal colors and unique intersection for unequal ones. None of these points can lie in $`S_i(u)\cap S_i(v)`$. This proves the bound.

## Removing repetitions

In a component other than $`K_{a,a}`$ between adjacent fibers, at most $`k`$ points have any one neighborhood. Indeed, if more than $`k`$ points have the same neighborhood then all their neighbors have identical neighborhoods by the intersection bound, giving a complete component.

For $`x`$ in such a component, let $`t`$ be the multiplicity of its neighborhood, including $`x`$. Counting the paths of length two from $`x`$ through this incidence, including returns, gives
```math
1+|S_i(x)|\ge t+\frac{a(a-t)}k
\ge a+\frac{q^2}{k}.
```
The $`t`$ points with the same neighborhood receive $`a`$ paths each and the others receive at most $`k`$. If $`t\ge2`$, choose another point $`v`$ with the same neighborhood. The two-center bound gives
```math
1+|S_i(x)|=2+|S_i(x)\cap S_i(v)|\le k^2+q .
```
Consequently a repetition in a noncomplete component requires $`k^2(k-1)\ge q^2`$.

For $`q=14`$ and $`18\le a\le20`$, we have $`4\le k\le6`$ and $`k^2(k-1)\le180<196`$. There are no repetitions in noncomplete components on either side.

## The remaining intersections at multipliers 18 through 20

Suppose a noncomplete component exists. Let $`c`$ be the largest common-neighbor count for distinct points on the same side, maximizing over **both** sides of this component. Then $`1\le c\le k`$. If $`c\le2`$, counting paths from a point in this component and allowing at least $`a-1`$ points for each of the other fourteen colors gives
```math
a^2-1\ge a(a-1)/2+14(a-1),
```
which requires $`a\ge26`$.

Choose a pair attaining $`c\ge3`$. Its $`c`$ common neighbors give $`c`$ distinct blocks through the pair. Each two of these blocks meet in at most $`c`$ points by the choice of $`c`$ on both sides. Removing the two fixed points and using the first two terms of inclusion-exclusion on any $`m=\min(c,5)`$ of the blocks yields
```math
k^2+12\ge m(a-2)-\binom m2(c-2).
```
For $`c=3,4,5,6`$, the respective right sides at $`a=20`$ are $`51,60,60,50`$, all greater than 48. Decreasing $`a`$ from 20 to 19 or from 19 to 18 decreases the right side by at most five, while decreasing the left side by eleven or nine. This is impossible.

Finally, if all components over all edges are complete bipartite, take two such components over one base edge. On each side a point in the first component shares a neighbor with at most fourteen points of the second, one via each other color. Choose points with no common neighbor across the components on each side independently. Joining the chosen points within each component gives two edges with no pair of endpoints at distance at most two. Indeed the cross pairs are nonadjacent and cannot have common neighbors by triangle-freeness of the base. This contradicts the line diameter condition.

## Five blocks through a pair at multiplier 21

Suppose five distinct blocks $`B_1,\ldots,B_5`$ contain a pair $`u,v`$. They have the same color. Write $`E_j=B_j\setminus\{u,v\}`$. Their union has size at most $`7^2+12=61`$, and each has size 19.

For any three of the $`E_j`$, let $`z`$ be the size of their triple intersection and $`s_1,s_2,s_3`$ the sizes of the three regions lying in exactly two sets. Each $`s_i+z\le5`$ by the block intersection bound. We have
```math
s_1+s_2+s_3+2z\le10.
```
If any region is empty, add the bounds for the other two. Otherwise choose a point of one pair region. It belongs to two original blocks and lies outside the third. The fourteen other colors through that point hit the third block at distinct points outside the first two. Thus the other two regions together with the triple intersection have size at most $`21-14-2=5`$. Combining this with the bound on the chosen region proves the inequality.

Equivalently the sum of the three pairwise intersection sizes minus the triple intersection size is at most ten. Sum over all ten triples. If a point of the union belongs to $`r`$ sets, it contributes
```math
3\binom r2-\binom r3\ge3(r-1),\qquad 1\le r\le5 .
```
The total is at least $`3(5\cdot19-61)=102`$, contradicting the upper bound 100.

In particular, a repeated neighborhood at multiplier 21 in a noncomplete component would force its 21 neighbors to fall into three or four classes of equal neighborhoods, each of size at most seven. This does not exclude multiplier 21.

## Status

OpenAI Codex developed this written argument. The counting inequalities above can be checked by hand. No independent review, external refereeing or formal verification is claimed in this checkpoint.
