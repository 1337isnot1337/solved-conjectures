# A triangular-lattice core needs many rim exceptions or unit hull sides

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Unlike the earlier lattice-hull obstruction, this allows many vertices off the lattice and uses the geometry of their unit attachments to it.

**Theorem.** Fix any translated and rotated unit triangular lattice $`\Lambda`$. At a sufficiently large finite-multiplicity order, let $`X`$ be an exact optimizer with diameter $`D`$. Say a hull vertex $`x`$ is *simple relative to* $`\Lambda`$ if it is in $`\Lambda`$ or has exactly one unit neighbor in $`X`$, and that neighbor is in $`\Lambda`$. Every diameter matching whose endpoints are all simple has size $`O_\epsilon(D^{1/5+\epsilon})`$ for each $`\epsilon>0`$. Hence the hull has $`\Omega(\sqrt D)=\Omega(n^{1/4})`$ vertices that are not simple relative to $`\Lambda`$, uniformly over the lattice's pose.

In particular, let $`u`$ be the number of unit hull sides and $`b`$ the number of off-lattice interior sites within distance one of the hull boundary. Then
```math
                        2u+6b\gg n^{1/4}.
```
Thus an optimizer with a lattice interior cannot have $`o(n^{1/4})`$ unit hull sides at a large finite-multiplicity order. If the unit hull sides are sparse, the same order of off-lattice exceptions must extend into the interior boundary layer. This does not establish that either type of exception is rare in actual optimizers.

## A force bound for one-contact attachments

At finite multiplicity, every first-order feasible velocity is Euclidean, by the [general motion-lifting theorem](general-first-order-lift.md). Every active row is therefore forced, and the [positive equilibrium argument](forced-stress-core.md) gives a single nonnegative equilibrium with strictly positive coefficient on every active unit or diameter row. Write $`\alpha_x`$ for the length of the hull's outward normal interval at $`x`$.

If $`x`$ lies in $`\Lambda`$, set $`a_x=x`$, $`r_x=0`$. Otherwise for a simple vertex take its unique unit neighbor $`a_x\in\Lambda`$ and set $`r_x=1`$. At the latter vertex equilibrium reads
```math
       \lambda_x(x-a_x)=\sum_{y:\,|x-y|=D}\mu_{xy}(x-y),
                       \qquad \lambda_x>0,\quad \mu_{xy}>0 .
```
For any diametral partner $`y`$, the unit vector $`(x-y)/D`$ is an outward supporting normal at $`x`$, since any point projecting beyond $`x`$ along that vector would have distance greater than $`D`$ from $`y`$. Thus all right-side vectors lie in the same convex normal cone of angular width $`\alpha_x`$; their positive sum does also. In particular the attached unit vector $`x-a_x`$ is within angle $`\alpha_x`$ of any incident oriented diameter from $`y`$ to $`x`$.

For a diameter edge $`xy`$ with simple endpoints, orient it from $`y`$ to $`x`$, put $`d=(x-y)/D`$, and let $`s=r_x+r_y\in\{0,1,2\}`$. Write
```math
       a_x-a_y=(D-s)d+w .
```
The support-angle observation gives $`|w|\ll \alpha_x+\alpha_y`$ and $`|d\cdot w|\ll \alpha_x^2+\alpha_y^2`$. Indeed an attachment at $`x`$ differs from $`d`$ by the sine-scale angular error and has a cosine-scale error in its projection on $`d`$; at $`y`$ use $`-d`$. There is no error at a lattice endpoint. Hence
```math
       \left|\,|a_x-a_y|^2-(D-s)^2\,\right|
                   \ll D(\alpha_x^2+\alpha_y^2).
```

## Matchings of simple vertices are too small

Let a matching of these diameters have $`k`$ edges. The [cubic normal-turn estimate](quarter-power-induced-diameter-matching.md) gives $`\sum_x\alpha_x^3=O(1/D)`$ with an absolute constant. Discard edges with an endpoint whose turn exceeds $`T=C(Dk)^{-1/3}`$, choosing the absolute constant $`C`$ large. Since the endpoints are distinct, at most $`k/2`$ edges are discarded. The remaining anchor vectors belong to three squared-radius bands, each of width $`O(D^{1/3}k^{-2/3})`$.

Within any one value of $`s`$, the map from the remaining edges to oriented anchor displacements $`a_x-a_y`$ is injective for sufficiently large $`D`$. To see this, write the two oriented diameter vectors as $`D d`$, $`D d'`$, with initial endpoints $`x,x'`$ in the formula above. If their anchor displacements agree, the error estimate implies $`(D-s)|d-d'|\ll T`$. On the other hand, writing the opposite endpoints as $`y,y'`$ and $`v=x-x'`$, the two cross distances satisfy
```math
        |D d'+v|^2\le D^2,\qquad |D d-v|^2\le D^2 .
```
Adding gives $`|v|^2\le D(d-d')\cdot v`$, so $`|x-x'|\le D|d-d'|\ll T=o(1)`$. This contradicts unit separation for different edges of the matching. Orienting each edge arbitrarily still gives this injection for identical oriented anchor displacements.

The displacement $`a_x-a_y`$ lies in the difference triangular lattice. Its squared length is integral, and for each squared length $`N=O(D^2)`$ there are $`O_\epsilon(D^\epsilon)`$ vectors of that length, by the [lattice circle estimate](lattice-boundary-rigidity-obstruction.md) or the ideal count in the Eisenstein integers. Each band contains $`O(1+D^{1/3}k^{-2/3})`$ integer squared lengths. Therefore
```math
           k\ll_\epsilon (1+D^{1/3} k^{-2/3})D^\epsilon .
```
If the constant term dominates this gives $`k\ll D^\epsilon`$; otherwise $`k^{5/3}\ll D^{1/3+\epsilon}`$. This proves the bound $`O_\epsilon(D^{1/5+\epsilon})`$ after adjusting the exponent parameter.

Now the [quarter-power matching theorem](quarter-power-induced-diameter-matching.md) supplies a diameter matching of size $`\Omega(\sqrt D)`$ at every finite-multiplicity optimizer. Only $`o(\sqrt D)`$ of its edges can have both endpoints simple, by the result just proved. The other edges are disjoint and each has a nonsimple endpoint. Thus there are $`\Omega(\sqrt D)`$ nonsimple hull vertices.

## Unit chords and the rim count

For large $`D`$, a unit edge between hull vertices must be a hull side. The [near-disk estimate](circular-minors-diameter-matching.md) gives a center with support values and hull vertex radii between $`D/2-O(\sqrt D)`$ and $`D/2+O(\sqrt D)`$. Every outward normal at a hull vertex makes angle $`O(D^{-1/4})`$ with its ray from that center: take the ratio of the support projection and its radius and use the bound on $`1-\cos`$ of that angle. Two vertices of distance one have radial angle difference $`O(1/D)`$. On the short radial arc between them, the intervening hull sides have all their outward normals in a single arc of width $`O(D^{-1/4})`$. The counterclockwise directed side vectors along the chain therefore project on a common unit tangent with ratio $`1-o(1)`$ of their length. If the chain had at least two sides, each length at least one, the projection of the chord would exceed one, a contradiction. This proves the claim about unit edges.

Also, a site with two distinct unit neighbors in the unit triangular lattice is itself in that lattice. The lattice separation of the two neighbors is at most two; the possible nonzero squared lengths in this range are $`1,3,4`$, from the integer form $`a^2+ab+b^2`$. Up to lattice symmetries the separation vectors are one shortest vector, a sum of two adjacent shortest vectors, or twice a shortest vector (easily checked in the same form). In each case the common unit-circle intersection points lie in the lattice: respectively the two possible equilateral tips, the two shortest-step intermediate sites, or the midpoint.

Now a nonsimple hull vertex is off the lattice. If it is not incident to any unit hull side, all its unit neighbors are interior by the unit-chord observation. There is at least one neighbor by connectivity. If all neighbors lay in $`\Lambda`$, there would be exactly one by the unit-circle intersection fact, making the vertex simple. Thus each nonsimple hull vertex is incident to a unit hull side or has a unit contact with an off-lattice interior site at distance at most one from the hull boundary. The former account for at most $`2u`$ vertices, and the latter at most $`6b`$ by the angular bound of six unit neighbors at any site. This proves the rim inequality.

The remaining obstacle is to force an optimizer into a small-exception regime, or to handle exact optimizers where unit hull edges and off-lattice interior boundary sites already meet the lower bound.
