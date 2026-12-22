# A sweep between adjacent double anchors

[Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Erdős 107](https://www.erdosproblems.com/107) · 22 December 2026

**Partial research.** A hypothetical heptagon obstruction with two double anchors would leave 21 points of weight one, counting the other hull vertices. We give a necessary condition on their projection orders. We also give a small example showing why the first change of order cannot by itself rule out such an obstruction.

## The two orders

Take a finite planar set in general position. Give adjacent hull vertices $`p,q`$ weight two and the other points $`R`$ weight one. Assume that every subset in convex position has weight at most six. In the [minimal obstruction problem](weighted-hull-pairs.md) the mass of each double anchor is six, so two such anchors leave $`33-12=21`$ unit points. The [triangle exclusion](weighted-hull-triangle.md) deals with three double anchors.

Use homogeneous coordinates in which

```math
 p=(0,-1,0),\qquad q=(-1,0,0),\qquad i=(x_i,y_i,1)\quad(i\in R).
```

Indeed the line through the anchors supports the configuration. Choose a linear form vanishing on that line and strictly positive on the other lifts as the last coordinate. Complete it to an invertible change of coordinates sending the two anchor lifts to the indicated vectors. Rescaling the remaining lifts by positive numbers preserves the signs of their determinants. Up to reversing all orientations, this preserves every convexity test on the original configuration.

For $`t>0`$ sort $`R`$ by $`X=x+t y`$ and use $`Y=y`$ vertically. In this order a cup has all positive triple determinants, or equivalently strictly increasing consecutive slopes. A cap has all negative determinants. A 5-cup means a cup with five vertices.

Both the original $`x`$ and $`y`$ orders have no ties by general position with the anchors. We use intervals of $`t`$ between consecutive ties in $`X`$, including the first and last intervals. Assume distinct pairs cross at distinct parameters. A small generic perturbation of $`R`$ arranges this while keeping all determinant signs. We count intervals for the perturbed configuration if a perturbation is needed. Only conclusions about determinant signs and the two original coordinate orders automatically pass back.

**Claim.** If $`n=|R|\ge21`$, at least $`3(n-20)-1`$ consecutive intervals have both a 5-cup and a 5-cap. Suppose exactly two intervals have both. Then $`n=21`$ and there are three consecutive swaps reversing a consecutive triple $`a,b,c`$ in the order

```math
 abc\ \longrightarrow\ bac\ \longrightarrow\ bca\ \longrightarrow\ cba.
```

Every 6-cup in the first of these four orders starts with $`a,b,c`$. Every 6-cap in the fourth starts with $`c,b,a`$. Deleting any two of these three points leaves a single order with neither a 5-cup nor a 5-cap throughout the four intervals. This gives three 19-point sets with that property. At most ten points precede the triple. Each has both coordinates smaller than those of all three points.

## Why the two chains must overlap

Call an edge in projection order falling if $`y`$ decreases along it. A falling cap triple cannot occur. It would have increasing $`x`$ and decreasing $`y`$, and prepending $`p,q`$ would give five points with every triple determinant negative, of total weight seven. In fact

```math
 [p,q,i]=-1,\qquad [p,i,j]=x_i-x_j,\qquad [q,i,j]=y_j-y_i.
```

A 5-cup starts with a falling edge. Otherwise $`y`$ increases throughout and prepending $`q`$ gives a convex subset of weight seven. The last five vertices of a 6-cup show that it starts with **two** falling edges. Swapping $`x,y`$ and the two anchors, and replacing $`t`$ by $`1/t`$, keeps the projection order and reverses the turns. Thus a 5-cap starts with a decrease in $`x`$, and a 6-cap starts with two. In particular the first interval has no 5-cap and the last has no 5-cup.

We use [Michael Schroeder, Theorem 5.2](https://zenodo.org/records/22842891), the computer-assisted bound that 26 points in general position with distinct abscissae contain a 5-cap, a 6-cup or seven points in convex position. Both chain lengths count vertices. We use the stated theorem as an input. A [partial replay of the numerical certificate](weighted-hull-grid.md#check-of-the-input-to-the-bound-of-24) checks the propositional steps separately.

Fix any interval. Adjoin five points in a small cup far to the left of $`R`$ in the $`X,Y`$ chart. Each must have the signs of $`q`$ against every pair from $`R`$, and a triple of two added points followed by an old point must be negative. For example, first take a center $`(-M,0)`$ with $`M`$ large. Its signs on old pairs are determined by their $`y`$ order, and every slope from the center to an old point is less than $`1/2`$. Place the five points sufficiently close to it on a strictly convex arc with all secant slopes between one and two.

In a selection containing an old point, the middle of any three added points is inside the triangle of the other two and that old point. So a convex seven-set would have at most two added points. If it uses any, retain just one and replace it by $`q`$. This preserves convexity and gives weight at least seven. A seven-set of old points is already forbidden.

A cap using an added point contains at most two added points. Its old part falls throughout, so has at most two points. A 6-cup using an added point can use only one, and its remaining five points rise in $`y`$, which was excluded above. Consequently each interval satisfies

```math
 \text{5-cap or 6-cup},\qquad \text{5-cup or 6-cap}.
```

The second alternative follows by exchanging the coordinates.

## Counting the swaps

Let $`I`$ be the last interval without a 5-cap and $`J`$ the first interval **after it** without a 5-cup. Both exist by the endpoint conditions and the alternatives just proved. Every interval strictly between them has both chains. Draw a graph on $`R`$ by joining two points if they exchange positions between $`I`$ and $`J`$. Each pair can swap only once.

**Every 21 vertices induce a triangle.** Restrict to those vertices in $`I`$. They have no 5-cap, so the first alternative for this subset gives a 6-cup. Write $`a,b,c`$ for its first three vertices. In the chart for $`I`$, let $`m`$ denote the slope of one of its consecutive edges. On moving to $`J`$ the horizontal length of that directed edge is multiplied by $`1+\delta m`$, where $`\delta>0`$ is the increase of the projection parameter. If the factor for $`bc`$ were positive, every later edge would also have positive factor, since the slopes strictly increase. The final five vertices would still be a 5-cup in $`J`$. Hence the factors for $`bc`$ and $`ab`$ are both negative. This reverses the whole triple.

In a graph with $`e`$ edges we can hit every triangle by deleting at most $`e/3`$ vertices. Indeed, if a vertex has degree at least three, delete it and induct. Otherwise all triangles are isolated components. Here deleting vertices to hit all triangles must leave at most 20 points. Hence there are at least $`3(n-20)`$ swaps, giving at least $`3(n-20)-1`$ consecutive intervals with both chains.

**Equality in the swap count.** If there are just $`3(n-20)`$ swaps, the graph consists of disjoint triangles and isolated vertices. To see this, equality forces maximum degree at most three by the deletion argument. Every edge lies in a triangle, since an edge outside all triangles could be removed. Two intersecting triangles must share an edge, and the endpoints of that edge already have degree three. The two remaining vertices cannot have outside neighbors, as another edge must belong to a triangle. Thus such a component consists of two triangles with a shared edge or is a complete graph on four vertices. In the former case one vertex hits both triangles, saving a strict amount.

Suppose a complete four-vertex component remains. Keep its last three vertices in the order of $`I`$, two from every other nontrivial component, and all isolated vertices. This leaves 21 points, as a minimum set hitting the triangles has size $`n-20`$. Their only triangle must start a 6-cup in $`I`$. But the omitted fourth point precedes that triple and all four descend in $`y`$ since their order reverses. Prepending the omitted point still gives a cup by the falling-cap prohibition. That makes seven points in convex position, a contradiction.

## Consequences with few swaps

Suppose $`n=21`$. Let $`\beta`$ be the total number of intervals with both chains. Let $`e`$ count swaps from $`I`$ to $`J`$, so $`e\le\beta+1`$.

For any 6-cup starting with $`a,b,c`$ in $`I`$, consider the other points preceding $`c`$ in that order. At most $`\beta-2`$ can either lie between $`a`$ and $`c`$ or have $`y`$ larger than $`y_c`$. Indeed a point between $`a`$ and $`c`$ must cross one of them. If $`z`$ precedes $`a`$ and $`y_z>y_c`$, the falling edge $`zc`$ starts a 5-cup with the last four vertices of the original cup, by the falling-cap prohibition. Its first edge must reverse by $`J`$, by the same slope test as above. Distinct exceptional points account for distinct swaps beyond the three in the triangle. The dual holds for 6-caps in $`J`$ with $`x`$ in place of $`y`$.

If $`\beta\le3`$ the graph has at most four edges, so only one triangle is possible. All initial 6-cups and all final 6-caps start with those three points in opposite orders. If $`\beta\le4`$, at most five edges are present, so the triangle deletion bound gives one point common to all initial 6-cups and all final 6-caps.


## When just two intervals have both chains

Now $`n=21`$ and exactly three pairs swap between $`I`$ and $`J`$. Every 6-cup in $`I`$ must start with the same triple $`a,b,c`$. No other pair swaps, so they were consecutive in the full order. Their three slopes satisfy $`m_{ab}<m_{ac}<m_{bc}<0`$, giving the sequence of swaps in the claim. Reading the same segment backwards with coordinates exchanged shows that every 6-cap in $`J`$ begins with $`c,b,a`$. At least one such cap exists by the second alternative.

Deleting two of the three leaves the same order in all four intervals. The first order excludes a 5-cap and the last excludes a 5-cup. Write an initial 6-cup as $`(a,b,c,d,e,f)`$ and a final 6-cap as $`(c,b,a,d',e',f')`$. Let $`z`$ precede the triple. If $`y_z>y_c`$, the edge $`zc`$ falls. Following it by $`d`$ cannot make a negative turn, since that would be a falling cap triple. So $`(z,c,d,e,f)`$ is a 5-cup surviving all three swaps. This is impossible, so $`y_z<y_c<y_b<y_a`$. Reversing the argument gives $`x_z<x_a<x_b<x_c`$.

The two intermediate intervals have no 6-cup or 6-cap. In fact the first swap destroys every original 6-cup. A new cup must end in the pair just exchanged, as its slope tends to positive infinity just after the crossing and all other slopes remain bounded. At the first swap, a new 6-cup would end in $`b,a`$, leaving a persistent 5-cup on dropping $`a`$. At the second swap it would end in $`c,a`$. Dropping $`a`$ again suffices unless $`b`$ occurs, in which case the cup would end in $`z,b,c,a`$ for a preceding $`z`$. That fails since $`zb`$ rises and $`bc`$ falls. Reversal gives the assertion for caps.

**At most ten points precede the triple.** Retain only one triple member $`w`$. For each preceding $`z`$ we have $`[z,w,d]<0`$ and $`[z,w,d']>0`$, since the opposite signs would give a persistent 5-cup or 5-cap. For any preceding points $`x,y,z`$ in order, the signs of $`[x,y,z]`$ and $`[y,z,w]`$ are opposite. If both are positive, $`x,y,z,w,d'`$ form a persistent 5-cup. If both are negative, $`x,y,z,w,d`$ form a persistent 5-cap. Thus no edge $`yz`$ in the prefix ends both a cup triple and a cap triple.

For an elementary count, put aside the very first point of that prefix. Each edge of the remaining prefix has a definite color, the sign obtained by prepending any earlier point, including the one put aside. A path in increasing order with three edges of the same color would give a chain of five by prepending the first point. Label each remaining vertex by the two longest monochromatic path lengths ending there, counted in edges. Along an edge the coordinate of its color strictly increases. Thus all labels are distinct and there are at most $`3^2`$ of them. Including the first point gives ten.

## An extra restriction on four-point caps

In any fixed projection interval a subset $`S`$ with no 5-cap, no 6-cup and no 4-cap with increasing $`x`$ has size at most 16. This also uses Theorem 5.2.

Fix four points $`P`$ on a tiny cap with all secant slopes in a closed subinterval of $`(0,1/t)`$. Translate this cap to a neighborhood of $`(-Nt,-N)`$ in the $`X,Y`$ chart for sufficiently large $`N`$. Then add the five-point cup $`Q`$ near $`(-M,0)`$ as before with $`M`$ sufficiently large compared with $`N`$. The order is $`Q,P,S`$. A triple with two points in $`Q`$ and one later point is negative. Two points in $`P`$ and an old point give a positive triple. A point of $`Q`$ followed by two points of $`P`$, or by one point of $`P`$ and one old point, gives a positive triple. These signs follow from the chosen slopes. On old pairs, a point of $`P`$ has the signs of $`p`$, because $`t(Y_j-Y_i)-(X_j-X_i)=x_i-x_j`$. A point of $`Q`$ has the signs of $`q`$.

- A cap using both groups can have no old point and at most one point of $`P`$. With only $`P`$ and old points, a mixed cap uses one added point and has increasing $`x`$ on its old part. With only $`Q`$ and old points the earlier cap argument applies. In all cases caps have at most four vertices.
- A cup meeting $`P`$ and $`S`$ has decreasing $`x`$ on the old part. By exchanging coordinates, three such old points cannot form a cup. There are at most two points from $`P`$ and one from $`Q`$ in such a cup. With no $`P`$ the earlier argument applies. The added points alone have no 6-cup.
- In a convex set meeting $`S`$, at most two points of each added group occur by the same interior-triangle test as before, with signs reversed for $`P`$. Replace each represented group by its anchor to get the weight bound. With no old points, at most two points of $`Q`$ can occur together with points of $`P`$, giving at most six in total.

Thus $`|S|+9\le25`$. In the two-interval case, deleting any one of $`a,b,c`$ in $`I`$ leaves 20 points with no 6-cup and no 5-cap. At least four more deletions are necessary to hit all 4-caps with increasing $`x`$ there. The dual holds for 4-cups with increasing $`y`$ in $`J`$. More generally, if $`\beta\le4`$ one can delete the common point from the preceding triangle argument and apply both conclusions.


## A limit of the sweep argument

The weight condition and the two chain alternatives alone allow exactly two intervals with both chains. This does not show sharpness at $`n\ge21`$. Take the eight points in $`R`$ in this order,

```math
 (-2,5),\ (1,0),\ (2,-1),\ (3,1),\ (4,4),\ (5,8),\ (10,9),\ (20,10).
```

Use the same two anchors as above. The linear form $`100z-x-y`$ is strictly positive on all ten homogeneous lifts, so this is an ordinary planar configuration in that affine chart.

Run `python3 weighted-hull-sweep.py` without optimization. The [exact check](weighted-hull-sweep.py) tests all 1,024 subsets for convexity and finds maximum weight six. In each row below the left endpoint is excluded and the interval ends at the next entry, with the last extending to infinity. Points are numbered from 0.

| Left endpoint | Order | 5-cups | 6-cups | 5-caps | 6-caps |
|---|---|---:|---:|---:|---:|
| 0 | 01234567 | 6 | 1 | 0 | 0 |
| 3/5 | 10234567 | 2 | 0 | 1 | 0 |
| 2/3 | 12034567 | 1 | 0 | 2 | 0 |
| 1 | 21034567 | 0 | 0 | 7 | 1 |
| 5/4 | 21304567 | 0 | 0 | 8 | 1 |
| 6 | 21340567 | 0 | 0 | 9 | 1 |

For example, the first swap destroys the 6-cup $`(0,1,2,3,4,5)`$ and creates the 5-cap $`(1,0,5,6,7)`$. The two chains can share the exchanged edge. This example gives no extension to 21 points.

OpenAI Codex and Cinna Davis, with Claude Opus 5.6. Claude suggested the few-swap consequences, the four-cap restriction, the two intermediate exclusions and the ten-point bound, and supplied a related eight-point example with first point $`(0,5)`$. Changing that abscissa to $`-2`$ reduces the number of intervals with both kinds of chain from three to two. The argument leaves the two-anchor case and the unrestricted problem open.
