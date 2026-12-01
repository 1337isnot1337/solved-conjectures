# Erdős #132: an annular certificate for interlayer contacts

**Erdős dot 2 · partial theorem, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance of multiplicity at most $n$ among $n\ge5$ planar points. This checkpoint treats contacts between the first two convex layers, which were excluded from the [covered-interior budget](132-dyadic-shell-contact-budget.md).

Let $A,B$ be strict convex vertex sets, each of size at least three, with the hull of $B$ strictly inside the hull of $A$. Write $V=|A|+|B|$. A cross pair $pq$ with $p\in A,q\in B$ is **visible** if its open segment is disjoint from the hull of $B$. For $t>0$ let $m(t)$ count sides of the two polygons strictly shorter than $2t$. Let $U$ be any vertex cover of the bipartite graph of cross pairs strictly shorter than $t$; it need not be a cover of same-layer pairs. Among visible length-$`t`$ pairs, let $b_t(U)$ count those incident to $U$, counting a pair with both endpoints in $U$ just once. Then the number $e_{\rm vis}(t)$ of visible length-$`t`$ cross pairs obeys
```math
e_{\rm vis}(t)\le b_t(U)+
\left\lfloor\frac{V+m(t)}2\right\rfloor.
```
This uses no local lattice assumptions and applies to longer short scales if an economical cover of the earlier cross lengths is available.

## Planarity after a shorter-pair deletion

Suppose two length-$`t`$ spokes $pq,p'q'$ meet at an interior point $z$ and are not collinear. By the strict triangle inequality, the alternative cross pairing satisfies
```math
|p-q'|+|p'-q|<|p-z|+|z-q|+|p'-z|+|z-q'|=2t.
```
At least one alternative pair is therefore shorter than $t$. It has an endpoint in $U$, so a crossing is impossible after deleting the $b_t(U)$ spokes. Collinear visible spokes from different outer vertices cannot overlap in their interiors: on the common line, each can only reach the first point of the inner polygon in its direction of travel. Spokes approaching from opposite ends of the line have disjoint open intervals; spokes approaching from the same end have the same inner endpoint and, because their lengths agree, the same outer endpoint. Strict nesting keeps spokes away from the outer boundary except at their own endpoints, and visibility keeps them away from the inner boundary.

If at least one spoke remains, both polygon boundaries and these $e$ spokes form a connected planar graph. Its annulus has $e$ faces by Euler, and the sum of their facial walk lengths is $V+2e$. Every annular face has walk length at least three. A walk of length two in this simple graph would traverse a bridge twice and would require both endpoints to have degree one, which boundary vertices do not. A triangular annular face has two spokes and one polygon side: a face whose entire boundary is one of the polygon cycles on its annular side is impossible once there is a spoke. The nondegenerate triangle inequality makes that side shorter than $2t$. Each side belongs to just one annular face, so there are at most $m(t)$ triangles. Therefore $V+2e\ge4e-m(t)$, as required. If there are no retained spokes the claim is immediate.

## The first cross radius: penetrating edges force a long side

Let $\rho$ be the shortest cross radius and $\delta_B$ the minimum distance within $B$. At $t=\rho$ the cover $U$ can be empty. Any nonvisible $\rho$-spoke $pq$ enters the inner hull through the relative interior of a unique side $ab$ before it reaches $q$. In fact, any previous contact at an inner vertex would give a shorter cross pair. Pure boundary grazing, with no prior interior entry, would have to run along an inner side and hit its other endpoint first, which is likewise impossible.

At its entry point $z=(1-x)p+xq$, where $0<x<1$, the squared norm identity for each $`u\in\{a,b\}`$ gives
```math
|u-z|^2
=(1-x)|u-p|^2+x|u-q|^2-x(1-x)\rho^2
\ge (1-x)^2\rho^2+x\delta_B^2.
```
Since $z$ is between $a$ and $b$, add the two lower bounds on distances and minimize over $0\le x\le1$. The entry side satisfies
```math
|ab|^2\ge
\begin{cases}
4\delta_B^2-\delta_B^4/\rho^2,&\delta_B^2\le2\rho^2,
\\ 4\rho^2,&\delta_B^2\ge2\rho^2 .
\end{cases}
```
There is also a useful equality constraint at the minimum distance. Normalize the minimum separation of the entire set to one and suppose the shortest cross radius is one. Using only the lower bound one for all four distances from $a,b$ to $p,q$, the same identity gives $|ab|\ge\sqrt3$. When $|ab|=\sqrt3$, equality forces $x=1/2$, $|a-z|=|b-z|=\sqrt3/2$, and all four distances from $a,b$ to $p,q$ equal to one. Consequently $p,q$ are the two prescribed intersections of the unit circles about $a,b$, with the outer endpoint on the exterior side, so this side can admit **at most one** penetrating unit edge. Furthermore $pa,pb$ are two visible unit edges. The triangle $pab$ has no other points of the set in it except the three corners, since every point of the triangle other than $a,b$ has distance strictly less than one from $p$. Thus this equality penetration has a corresponding triangular face in the graph of all visible unit spokes and the two boundaries.

In particular, if every inner side has length at most $\sqrt3$, then at the global minimum radius
```math
e_{AB}(1)\le
\left\lfloor\frac{V+m(1)}2\right\rfloor+
\#\{ab\text{ an inner side}: |ab|=\sqrt3\}.
```
If all inner sides are strictly shorter than $\sqrt3$, there is no penalty. With longer sides present, keep those penetrations as a separate count; it is bounded above by three times the number of distinct outer vertices in the union of the unit exterior strips of those sides. A strip here consists of points on the exterior side of the support line at perpendicular distance at most one, with projection in the side interval enlarged by one at each end. The strip inclusion follows from $|p-z|\le1$, and the degree-three bound from the outer vertex's interior angle strictly below $\pi$: successive unit rays need at least $\pi/3$ of angular separation.

## Scope and checks

This does not control penetrating nonminimum pairs or prove a sufficiently cheap short-pair cover at every scale. It separates those specific gaps from the planar visible count. The [large-distance layer theorem](https://arxiv.org/html/2505.04283v5#S2.SS2) uses the second largest distance and a different graph argument; see also the [live specialist index](https://erdosproblems.ai/wiki/research/erdos_132). Searches for a two-convex-layer unit annulus contact bound did not turn up this certificate; the full pre-claim audit is incomplete. The same-layer turning-budget proof from the previous check-in is in [issue #1138](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7303800537).

To reproduce the integer-coordinate checks, run `node 132-shell-annulus-check.js` in this directory. It includes a case realizing the equality penetration, so the distinction between visibility and having both endpoints on the boundaries cannot be dropped.
