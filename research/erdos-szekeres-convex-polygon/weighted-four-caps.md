# A sharp four-cap bound between two weighted hull vertices

[Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Erdős 107](https://www.erdosproblems.com/107) · 22 December 2026

**Partial result.** In the [two-anchor sweep](weighted-hull-sweep.md) for the heptagon, at most 13 unit points can avoid a four-cap in any one projection interval. The bound is sharp. In particular a 21-point obstruction would require at least eight distinct points in **each** of the four positions in four-caps, and likewise in four-cups. The sets for different positions may overlap. The existence of a 21-point obstruction remains open.

## The general statement

Let $`s\ge4`$ be an integer. In a planar set in general position give adjacent hull vertices $`p,q`$ positive integer weights $`h,g`$ with $`h+g=s-2`$. The other points $R$ have weight one. Require every subset in convex position to have weight at most $s$. Use the [homogeneous coordinates](weighted-hull-sweep.md#the-two-orders)

```math
 p=(0,-1,0),\quad q=(-1,0,0),\quad i=(x_i,y_i,1),\quad X_i=x_i+t y_i,\quad Y_i=y_i.
```

Take any $`t\ge0`$ with distinct $X$ coordinates on $R$. In increasing $X$ order, a cap has every triple determinant negative and a cup has every triple determinant positive. Equivalently the consecutive slopes decrease strictly or increase strictly, respectively.

**Theorem.** The largest possible number of points of $R$ in a subset without a four-cap is

```math
 B_s(g)=\binom{s}{2}+1-\binom{g+1}{2}.
```

For $`t>0`$ the corresponding maximum without a four-cup is $`B_s(h)`$. Indeed exchange $x,y$ and $p,q$, and replace $t$ by $`1/t`$. The order stays the same and the turns reverse. Sharpness is for a single chosen projection.

## Why the second anchor saves a triangular number

Keep only a subset with no four-cap. There is no cap triple whose $Y$ coordinates decrease. Its $x$ coordinates would increase, so putting $p,q$ before the triple would give all triple determinants negative and weight $`s+1`$. Here we use

```math
 [p,q,i]=-1,\quad [p,i,j]=x_i-x_j,\quad [q,i,j]=y_j-y_i.
```

In the $X,Y$ plane adjoin a cluster $Q$ of $`\binom{g+1}{2}`$ new points to the left. Use the following signs.

1. Inside $Q$ there is no four-cap and no cup of size $`g+1`$.
2. Every two new points in increasing order followed by any old point have positive determinant.
3. A new point followed by old points $i,j$ gives the sign of $`y_j-y_i`$.

For the first property one can use blocks of lengths $`1,2,\ldots,g`$ as described below. Shear their vertical coordinate so that all internal slopes are negative. Translate down until the cluster is below all old points. This gives the second property after moving it to the left. A sufficiently large translation left gives the third property as well, since all old ordinates are distinct.

A four-cap meeting both parts cannot have two new points by property 2. With just one new point its three old points would be a cap decreasing in $Y$, by property 3. Hence no four-cap occurs.

In a convex selection using both parts, the new points must form a cup. In fact the middle point of a new cap triple lies strictly inside the triangle of its two neighbours and any old point, by property 2. Thus there are at most $g$ new points. Retaining one of them and replacing it by $q$ preserves convexity by property 3 and the signs on old triples. This can only increase the weight. The original weight bound therefore precludes a convex $`(s+1)`$-gon meeting both parts. Within $Q$ a convex polygon splits into a cup of at most $g$ points and a cap of at most three, sharing their two endpoints, so has at most $`g+1`$ points. The case $`g=1`$ is immediate.

[Jineon Baek, Theorem 1.6](https://arxiv.org/pdf/2206.04260v2#page=2) bounds a set without a four-cap or a convex $`(s+1)`$-gon by $`\binom{s}{2}+1`$ points. Subtracting the cluster proves the upper bound.

## Blocks and equality

For a list of block lengths totalling $N$, put the points at

```math
 (i,(N+1)^{r_i}),\qquad 1\le i\le N,
```

where the ranks $`1,\ldots,N`$ are reversed within each successive block. Each block falls and every later block is strictly higher. A triple in increasing order has negative determinant exactly when its middle point has the greatest ordinate. Indeed the largest power dominates in

```math
 (k-j)y_i-(k-i)y_j+(j-i)y_k.
```

If the largest power has a positive coefficient, that coefficient is at least one and $`k-i<N+1`$. If the middle term dominates, its coefficient in absolute value is the sum of the others. Two consecutive peaks are impossible, so there is no four-cap. A cup takes at most one point from each occupied block after its first, since the first two points it took from any later block would give a peak with an earlier point. This proves property 1 above for lengths $`1,\ldots,g`$.

For equality, take these blocks for $R$ in the original $x,y$ plane, with lengths

```math
 g+1,\ g+2,\ \ldots,\ s-1,\ 1.
```

Their sum is $`B_s(g)`$. Take $p,q$ as above. To see the configuration in a finite affine chart use last coordinate $`K w-x-y`$ on a lift $`(x,y,w)`$, with $K$ larger than every $`x_i+y_i`$. This coordinate is positive on all lifts and the line $`w=0`$ supports exactly the two anchors. All determinants are nonzero. For a prescribed $t$ one may first stretch the $x$ coordinates sufficiently to keep $X$ in the original order. This preserves all determinant signs.

* **Neither anchor.** A cup starting at the final singleton consists of one point. A cup starting in an earlier block of size $j$ takes at most $`j+(s-1-j)+1=s`$ points. Equality requires the final singleton, the highest point. Thus a convex polygon has at most $s$ vertices. The only possible excess would use a cup of size $s$ together with a three-point cap on the same endpoints. Its middle point would have to be higher than the singleton.
* **Only $p$.** The ordinary points must form a cap in $x$ order, since the determinants starting with $p$ are all negative in that order. There are at most three, and $`h+3\le s`$.
* **Only $q$.** In increasing $y$ order the ordinary points must have all triple determinants positive in the original plane. Within a block the order is reversed, so at most two may be used. If two come from one block and a point comes from a later block, their determinant is negative. Indeed the corresponding triple in $x$ order has its highest point last, and the two earlier points exchange places. Thus only the last occupied block can contribute two. If the singleton is used there is at most one per block. Either way the count is at most $`s-g`$.
* **Both anchors.** In increasing $x$ order the ordinary points must form a cap decreasing in $y$. They lie in a single block, which is a cup. At most two can be used.

The anchor tests use the cyclic order viewed from the chosen hull vertex. In particular the order of rays from $p$ is given by $x$ and from $q$ by $y$, with opposite signs as in the determinant identities above. With both anchors the supporting edge $pq$ fixes the direction of traversal.

## Consequences for the heptagon

For $`h=g=2`$ the equality example has blocks of lengths $`3,4,5,1`$. In any projection interval, removing the points that occur in one specified position in four-caps kills all four-caps. At least $`|R|-13`$ points must be removed. The same holds for four-cups.

The same sharp bound of 13 applies if one forbids cap triples that rise in $y$ in the initial $x$ order. Indeed every four-cap begins with two rising edges, since otherwise its last two edges would give a decreasing cap triple. The equality example has no rising cap triple, by the peak rule. The reflected statement forbids cup triples that rise in both coordinates. In particular, among every 14 ordinary points of an obstruction there must be triples rising in both coordinates of each turn sign.

At the first interval the four-cup conclusion is stronger. There is no five-cap since $p$ has weight two. By the classical cups-caps theorem, at most $`\binom52=10`$ points can avoid a four-cup there. Thus for 21 points each position in four-cups has at least eleven representatives in that interval. The last interval gives the mirror statement for four-caps. Also, in the general case $`g=1`$, the weight of $p$ alone excludes four-caps in $x$ order. The unrestricted maximum in this case is exactly $`\binom s2`$.

## Deleting second points

For two double anchors one can bound the full size of $R$ by **26** using [Schroeder's Theorem 5.2](https://zenodo.org/records/22842891). This result is computer-assisted. I have not replayed its certificates. The question is whether 20 is an upper bound.

In $x$ order there is no five-cap, no seven-cup and no decreasing cap triple, by the weight bound. In increasing $y$ order there is no sequence of five with all triple determinants positive in the original plane, since adding $q$ would give weight seven. In particular every six-cup in $x$ order starts with two falls in $y$. Otherwise its last five points would rise in $y$, by the increasing slopes.

Let $B$ consist of all second points $b$ of six-cups $`a,b,c,\ldots`$. We show $`|B|\le6`$.

1. **The orders agree on $B$.** If $z$ is left of and above $b$, the decreasing triple $`z,b,c`$ is a cup. Thus replacing $a$ by $z$ gives a six-cup. But $b$ itself cannot start any six-cup. Its first edge would fall, and prepending $a$ would extend it to a seven-cup. Hence no member of $B$ is left of and above another.
2. **There is no four-cup in $B$.** Suppose one ends with $z,b$. Append the corresponding $a$ in $y$ order. The turn at $b$ is positive because the two steps have coordinate signs $`(+,+)`$ and $`(-,+)`$. The resulting five points in $y$ order have all triple determinants positive. To see this, exchange coordinates. The consecutive turns are then negative with increasing first coordinates, so all turns are negative in the exchanged plane. This contradicts the condition from $q$.
3. **There is no four-cap in $B$.** If one ends at $b$, its last slope is positive since the orders agree. Appending the corresponding $c$ gives a five-cap, as the new edge falls.

The cups-caps theorem gives $`|B|\le\binom42`$. Delete $B$. There is no six-cup left and still no five-cap. By the [five-point extension at the left anchor](weighted-hull-sweep.md#why-the-two-chains-must-overlap) using Schroeder's theorem, the remaining set has at most 20 points. This proves the claimed upper bound.

### A bound without the computer-assisted input

The same deletion rule also gives a general estimate

```math
 |R|\le\binom{s}{g+1}+\binom{s-1}{g+1}+(g-1)\binom{s-2}{g}.
```

For example this gives 36 in place of 26 for the double anchors. Use $x$ order. Caps have at most $`g+2`$ points by adjoining $p$. A sequence in $y$ order with all positive determinants has at most $`h+2`$ points by adjoining $q$.

For $`k=s,s-1,\ldots,h+3`$, collect and delete the set $B_k$ of second points of all remaining $k$-cups. There is no $`(k+1)`$-cup at the start of the step. The first $`k-h-2`$ edges of a $k$-cup must fall, or its last $`h+3`$ points would rise. As above $B_k$ increases in both coordinates. In that argument, if $bc$ rises, $`z,b,c`$ is still a cup since $zb$ falls.

Appending $a$ in $y$ order as above shows cups in $B_k$ have at most $`h+1`$ points. For $`k\ge h+4`$ the second edge $bc$ falls, so caps there have at most $`g+1`$ points by appending $c$. At the last deletion we only use the cap bound $`g+2`$. Applying the cups-caps theorem at each deletion bounds the sizes by $`\binom{s-2}g`$ for the first $`g-1`$ deletions and $`\binom{s-1}{g+1}`$ at the last one. The remaining set has cup and cap sizes at most $`h+2`$ and $`g+2`$, hence size at most $`\binom{s}{g+1}`$.

## Checks and review

[Exact example checks](weighted-four-caps.py) use integer determinants and a convex hull test on all weight $`s+1`$ subsets for the ten splits with $`4\le s\le7`$. They cover 489,758 weighted selections and 1,314,345 selections in the expanded sets, as well as the required cluster signs. For the second-point argument the script also checks all 16,896 restrictions of the 13-point equality example and the [eight-point sweep example](weighted-hull-sweep.py), counting each choice of the two coordinate orders. It finds 924 nonempty sets of second points of six-cups. These examples test the argument and cannot establish the upper bound by themselves.

OpenAI Codex developed the sharp four-cap result. A separate Codex session checked the determinant signs, the cluster argument, the construction, the singleton case and the test counts. Claude Opus 5.6 independently checked that result and supplied the end-interval observation and the second-point deletion argument. Codex checked the latter proof and added the finite tests. Only the bound of 26 here uses the computer-assisted six-chain alternative. We have no Lean verification or external referee report.
