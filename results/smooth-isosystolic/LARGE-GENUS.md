# Smooth isosystolic surfaces in every sufficiently large genus

OpenAI Codex and Cinna Davis

The genus-two construction at <https://github.com/1337isnot1337/solved-conjectures/blob/f2c39799a695ec99cb099b5b23091b5459c07e8a/research/smooth-isosystolic/CONSTRUCTION.md> answers the existence question of Gromov, §5.6.B, <https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/fillingRiemannianManifolds.pdf#page=62>. We give a different global argument that allows the genus to vary.

**Theorem.** For every integer $`g\ge12`$ there is a smooth Riemannian metric on a closed orientable surface of genus $`g`$ with homotopy systole four and a shortest noncontractible loop through every point.

## 1. A branched cover of a triangular torus

Put $`N=2g-2`$. In the Euclidean plane take a triangular lattice with edge length two. In its basis of two adjacent edge vectors at angle $`\pi/3`$ use the sublattice

```math
 \Lambda=\{(m,n)\in\mathbb Z^2: 2m-3n\equiv0\pmod N\}.
```

This has index $`N`$. Every nonzero translation in it has length at least $`2\sqrt{19}`$. Indeed if $`2m=3n`$ this follows from the vector $`(3,2)`$, and otherwise

```math
 N^2\le (2m-3n)^2
 \le\frac{76}{3}(m^2+mn+n^2),\qquad N\ge22 .
```

Use the quotient triangulation of the torus $`T`$. On its underlying topological space put the following metrics. The Euclidean distances used in discussing the lattice will always refer to the original triangulation in the plane, with side two.

Write

```math
 \alpha=\pi/6,\qquad a=\cos\alpha,\qquad b=\tan(\alpha/2)=2-\sqrt3 .
```

In every triangle put three copies of the quadrilateral $`Q`$ in §1 of the genus-two proof, now with this $`a`$. At the vertex $`A`$ of $`ABC`$ the coordinates $`u,v`$ correspond to $`AB,AC`$. Keep the inverse metric $`g^{11}=g^{22}=1`$, $`g^{12}=g^{21}=c`$. Use the same collar construction with $`1/2\le c\le a`$, $`c=1/2`$ near $`O=(1,1)`$, and $`c=a`$ unless both $`u,v\gt1-\epsilon`$, for $`0\lt\epsilon\lt1/50`$. The calculation there uses only $`1/2\lt a\lt1`$. The unmodified quadrilateral has Cartesian coordinates

```math
 x=u,\qquad y=(v-au)/\sin\alpha,
```

with corners $`(0,0),(1,0),(1,b),(a,\sin\alpha)`$. Its tip angle is $`\alpha`$. The two right angles are unchanged. The modified angle at $`O`$ is $`2\pi/3`$.

Glue as in the genus-two proof to obtain a metric $`h_\epsilon`$ on the torus with angle $`\pi`$ at each lattice vertex. All other points are smooth. For $`h_0`$ take the original constant $`c=a`$ everywhere. This gives angle $`5\pi/2`$ at each triangle center $`O`$.

Take a connected double cover $`M\to T`$ branched once at each of the $`N`$ vertices. It exists since $`N`$ is even, by sending puncture loops to one and both handle generators to zero in the group of order two. The Euler characteristic upstairs is $`-N`$. Denote the deck involution by $`\tau`$. The lifted metric $`g_\epsilon`$ is smooth for $`\epsilon\gt0`$ and its fixed points under $`\tau`$ are precisely the branch lifts. The comparison metric $`g_0`$ has only the cone points of angle $`5\pi/2`$. In particular it is locally CAT(0).

The vertex cell $`D_A`$ consists of the six quadrilaterals at $`A`$ on $`T`$. For $`h_0`$ it is a regular Euclidean dodecagon of inradius one modulo the central half-turn. Its preimage upstairs is the full dodecagon. For every $`\epsilon`$, distinct branch lifts have distance at least two. To see this, $`\max(u,v)`$ on each sector is a continuous 1-Lipschitz function in the cell, zero at the tip and one on the entire cell boundary. A path must leave one cell and enter the other.

## 2. Coverage by loops of length four

Use a lattice edge $`AB`$ and one of its incident triangles $`ABC`$. In the sector at $`A`$ start on $`u=1`$, $`a\lt v\lt1`$ and follow $`-\nabla u`$. The derivatives of $`u,v`$ are $`-1,-c`$. Before reaching the tip we hit $`u=av`$ on $`AC`$, since $`v-au`$ stays positive and $`v`$ is positive even at the extrapolated time $`u=0`$ if there has been no hit. The bound $`v\le(1+u)/2`$ gives

```math
 v\le(2-a)^{-1}\lt9/10
```

at the hit. Continue horizontally towards $`x=0`$, in the half of the cell on the $`C`$ side of $`AB`$. In the flat development the angle from $`AB`$ to the opposite lattice ray at $`A`$ is now three sectors of $`\pi/6`$, hence a right angle. This continuation stays inside radius $`9/10`$, a flat region away from the tip, and ends on that opposite lattice ray. It has length equal to the remaining value of $`u`$ at the hit, so the whole path has length one.

Reflect in the perpendicular bisector of $`AB`$ to get an arc of length two. Reflect that arc in the lattice line through $`AB`$ to obtain a simple closed curve of length four. The reflections are taken in the triangulated plane, acting by the combinatorial isometries of the modified cells. The two halves of the first arc are in the two distinct vertex cells and meet only at their common starting point. The open arc is strictly on one side of the lattice line. The closed curve surrounds exactly $`A,B`$ in the union of their two cells. This union projects injectively to the torus, since its Euclidean diameter is at most $`2+4/\sqrt3\lt2\sqrt{19}`$. Both the enclosed disk and its complement contain branch points, hence have connected preimages. The two lifts of the curve are nonseparating, as in the genus-two proof.

The positive gradient from any point with $`au\lt v\lt u`$ reaches the stated open part of $`u=1`$ by monotonicity of $`u-v`$ and uniqueness along $`v=au`$. The transposed paths cover the opposite open half. This gives noncontractible loops of length four through a dense set upstairs, so the based systole is at most four everywhere by continuity.

## 3. Comparison with the flat metric

Identify each unmodified triangle with its lattice triangle by the piecewise linear map $`F`$ taking tips, midpoints and centers to the corresponding points. On the half of the sector at $`A`$ adjacent to $`AB`$ and cut off by the angle bisector, it has the formula

```math
 (x,y)\longmapsto (x,K y),\qquad
 K=\frac{1}{\sqrt3\, b}=\frac{2+\sqrt3}{\sqrt3}.
```

Here the Euclidean target has $`A`$ at zero and $`AB`$ horizontal. Reflecting the formula in the domain and target bisectors gives the other half. On the developed torus, meaning the universal cover of $`T`$ with the lifted length metric, the map is a $`K`$-Lipschitz homeomorphism to the lattice plane for $`h_0`$. Notice that

```math
 4K\lt 2\sqrt{19},\qquad 2K\lt4.32 .
```

All the metrics under consideration are uniformly bilipschitz to their unmodified versions, by the bounds on $`c`$. Their distances converge uniformly to those of the unmodified metrics on compact sets, both upstairs and in the developed torus. Indeed the changes lie inside finitely many disjoint flat-metric balls of radius $`O(\epsilon)`$ around triangle centers on any fixed compact region. A path between two fixed compact sets of bounded length stays in a bounded region by uniform comparison. In comparing the two distances, replace the section between the first and last visits to each such ball by a path through its center of cost $`O(\epsilon)`$. This works in both directions. In particular uniformly convergent curves of bounded length in the varying metrics have limiting unmodified length at most the lower limit, by taking finite partitions.

Suppose for a sequence $`\epsilon\downarrow0`$ there is a shortest noncontractible loop $`\gamma`$ of length less than four in $`g_\epsilon`$. Each is a simple closed geodesic. Any two distinct shortest noncontractible geodesics intersect at most once. Indeed two points of intersection give two shorter subarcs, one per curve, each at most half the systole. If the resulting loop is essential, shorten a corner. Otherwise replace the longer of the two selected arcs by the other in its original curve and shorten a corner. Distinct geodesics can only meet transversely.

If $`\tau\gamma=\gamma`$ with fixed points on it, the involution of the circle is a reflection. The two half-arcs between its fixed points both have length at least two, impossible. If $`\tau\gamma\ne\gamma`$, any intersection would come in a pair, since a fixed point has derivative minus the identity and would give the same geodesic by uniqueness. Thus in this case $`\gamma`$ projects to a simple closed curve of length less than four avoiding the vertices. In the remaining invariant, fixed-point-free case the projection is simple of length less than two.

For all sufficiently large indices these projected curves are contractible on the torus with its vertices included. Otherwise lift to the developed torus starting in one fixed fundamental region. The endpoints differ by a nonzero lattice period, bounded by uniform comparison, hence constant after taking a subsequence. Parametrize at constant speed and take a uniformly convergent subsequence. Its limit has $`h_0`$-length at most four, and its $`F`$-image has length at most $`4K`$, less than the length of a nonzero period.

Each projected curve thus bounds an embedded disk in the torus. Its development encloses a finite set of lattice vertices. We can keep that set fixed along a subsequence by compactness of the starting region and the bound on lengths. Every enclosed vertex belongs to the convex hull of the limiting $`F`$-image, since this holds before the limit. Hence the perimeter of their convex hull, using twice the length for a segment, is at most $`4K`$, or $`2K`$ in the double-traversal case. Here we use the elementary bound of convex hull perimeter by curve length, obtained by integrating the total variations of orthogonal projections.

The disk must contain at least two vertices since the preimage of a disk with at most one branch point consists of disks. In the double-traversal case it must contain an odd number, hence at least three, which requires perimeter at least six. This rules out that case. In the single-traversal case its vertex count is even.

Divide plane lengths by two temporarily so the lattice spacing is one. A set of at least four lattice points whose hull has perimeter at most $`2K\lt4.32`$ consists of the four corners of a unit rhombus. Indeed four collinear points require perimeter at least six. A triangle with a fourth point on a side has one side at least two and the sum of the others at least $`1+\sqrt3`$, since the next possible edge length after one is $`\sqrt3`$ and the triangle is nondegenerate. With an interior lattice point, the triangle has area at least $`3\sqrt3/4`$ by subdivision into lattice triangles. This exceeds the area $`4.32^2/(12\sqrt3)`$ of the equilateral triangle with perimeter $`4.32`$. Five sides are impossible, and for four sides every side must have length one. Such a rhombus is the union of two elementary triangles. We now return to spacing two.

## 4. The four-vertex disk costs more than four

Suppose the four points form the rhombus just described. Let $`A,D`$ be the ends of its long diagonal. Place $`A`$ below $`D`$ with this diagonal vertical. Its length in the lattice plane is $`2\sqrt3`$. The limiting curve surrounds the points in the following weak sense. It meets each of the two vertical rays from these vertices pointing away from the rhombus. Indeed each prelimit curve meets each ray, and we can pass to limits of the two parameters. Write $`p,q`$ for the inverse images of such hits under $`F`$. The shorter arc between them has $`h_0`$-length at most two. Thus their vertical separation is at most $`2K`$. Their total displacement outwards in the lattice plane is at most $`2K-2\sqrt3`$.

The outgoing rays bisect lattice sectors at the two vertices. Up to the first triangle centers their inverse images are radial segments of length $`\sec(\pi/12)`$, corresponding to target length $`2/\sqrt3`$. So $`p,q`$ are in the respective vertex cells at radial distances $`s,t`$ with

```math
 s+t\le\frac{\sqrt3}{2\cos(\pi/12)}(2K-2\sqrt3)
       =\frac{\sqrt3-1}{\cos(\pi/12)}\lt0.77 .
```

Consider the first exit from $`D_A`$ and the last entry to $`D_D`$ of a path from $`p`$ to $`q`$. The target cells are regular hexagons of circumradius $`2/\sqrt3`$. Their extreme corners facing each other are on the diagonal. Call the two sides incident to such a corner the front sides of each cell. The vertical gap between the cells is $`2/\sqrt3`$. If either contact is off the corresponding front sides, its vertical coordinate retreats by at least $`1/\sqrt3`$ from the extreme coordinate. In this case the path costs at least

```math
 (1-s)+(1-t)+\sqrt3/K\gt2 .
```

If both contacts are on front sides, the two initial costs can be replaced by $`1-s\sin(\pi/12)`$ and $`1-t\sin(\pi/12)`$. Indeed in a developed dodecagon, the outward ray makes angle $`\pi/2`$ with the bisector toward the other cell. The normals of the front sides differ from that latter bisector by $`\pi/12`$. Taking either lift of the sides gives the stated lower bound by orthogonal projection. This distance estimate works also in the half-turn quotient by minimizing over the two lifts. The total cost is now at least

```math
 2-(s+t)\sin(\pi/12)+\frac{2}{\sqrt3\,K}\gt2 .
```

Both cases contradict the arc of length at most two. This leaves disks with exactly two vertices.

## 5. What an almost short two-vertex disk converges to

We recall the CAT(0) facts used below. The universal cover of the complete flat cone surface $`(M,g_0)`$ with angles at least $`2\pi`$ is CAT(0) by the link condition and Cartan–Hadamard. In particular local geodesics there are minimizing. Geodesic lines a bounded distance apart bound a Euclidean strip if they are distinct, by the flat strip theorem. See Bridson and Haefliger, *Metric Spaces of Non-Positive Curvature*, Chapters II.1, II.2 and II.4, in particular <https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=205>.

Take a uniformly convergent subsequence of the original loops $`\gamma`$ on $`M`$. Its limit $`\gamma_0`$ has $`g_0`$-length at most four. The limit and all sufficiently late loops are in one nontrivial free homotopy class, since uniformly close parametrized loops are homotopic. Use any fixed smooth reference metric for this fact.

For any one of these late loops its projected disk with two vertices lifts to an annulus. An embedded arc joining the two vertices inside the disk lifts to a core circle. Indeed cutting along the arc gives a slit disk and the two slit disks in the construction of the cover lie on opposite sides of that circle. Thus the free class is represented by an arc between two branch lifts followed by the reverse of its image under $`\tau`$.

Lift the arc to the CAT(0) universal cover from $`\widetilde A`$ to $`\widetilde B`$, lifts of distinct branch vertices. Replace it by the distance segment there and project it back. Doubling this segment by the indicated involution gives a closed local geodesic of the same free class. At its endpoints the two halves meet straight because the involution acts by a half-turn. A closed local geodesic minimizes length in its free class here. Indeed its lift is an axis for a deck transformation. The displacement of the transformation at any point is at least its translation along the axis, by applying the triangle inequality to high powers and dividing by the power.

Consequently

```math
 4\ge \mathop{\mathrm{length}}_{g_0}(\gamma_0)
 \ge 2d(\widetilde A,\widetilde B)\ge4 .
```

Equality in the last bound forces the segment to be a lattice edge. To leave the first dodecagon and reach the center of the second in total length two it must hit a common side at its midpoint along straight normals. Thus the doubled edge is a core geodesic for this class.

The core has a closed flat cylinder of half-width $`b`$ around it. In the two dodecagons take strips of that half-width about the straight lines of the core and glue across the two opposite sides between them. The perpendicular edges of these strips have endpoints at the triangle centers, which are cone points of angle $`5\pi/2`$. No parallel line in the universal cover can be farther from the core axis. Otherwise the flat strip theorem gives a Euclidean strip containing one such cone point in its interior. At the core the side of this strip determines the perpendicular segments uniquely until their first cone point. In particular it contains the perpendicular from the midpoint of a common side to its endpoint. An interior point of a Euclidean strip would have a Euclidean neighborhood in the surface by invariance of domain.

The limit $`\gamma_0`$, reparametrized by arclength, is a closed local geodesic by equality and local shortening. It lifts to an axis of the same transformation after a suitable choice of lift and orientation. The axes are a bounded distance apart by periodicity. Hence $`\gamma_0`$ lies in the closed cylinder, even when it passes through one of the cone points.

## 6. A length certificate on the entire closed cylinder

There is a fixed open neighborhood of this cylinder and a circle-valued map on it, of period four, that equals longitudinal coordinate on the cylinder for $`g_0`$ and is locally 1-Lipschitz for all sufficiently small $`\epsilon`$. We specify this last point, since comparison with the singular flat metric alone would only give a limiting lower bound.

Set the coordinate of $`A`$ equal to zero, that of $`B`$ equal to two. In the interiors of their dodecagons use ordinary signed orthogonal projection onto the core axis in the **old** flat coordinates, based at the indicated values and with the same orientation along the cylinder. Restrict to a sufficiently small neighborhood of the closed strips. The only triangle centers this neighborhood needs to touch are the endpoints of the two common sides. Work near one of them in the triangle $`ABC`$, with $`u`$ the coordinate from $`A`$ toward $`B`$ and $`u'`$ from $`B`$ toward $`A`$. On the first side the projections take the values $`u`$ and $`2-u'`$. They agree on the side. Extend into the sector at $`C`$, with $`r,t`$ its coordinates toward $`A,B`$, using

```math
 1-r+t .
```

On $`r=1`$ one has $`t=u`$, and on $`t=1`$ one has $`r=u'`$. The coordinate thus agrees on the seams. For the other common side use the negatives of these formulas modulo four. The two sides have distinct endpoints in $`M`$, since the cover is unbranched about each center and the two incident triangles are distinct. Inside the two dodecagons the strip meets their remaining boundary only at those endpoints. The formulas therefore give a continuous map on the stated neighborhood.

The coordinate differentials $`du,du'`$ have norm one in every modified metric. In the third sector $`|dr-dt|^2=2-2c\le1`$. All other points of the neighborhood are unmodified, or covered by those formulas. These differential estimates give the length bound across the seams by the glued length metric. The restriction to the core has degree one.

By uniform convergence the late loops lie in that open neighborhood. Their circle maps have absolute degree one by uniform closeness to the coordinate of $`\gamma_0`$, which travels once along the cylinder. They must have length at least four. This final contradiction proves the lower bound for all sufficiently small positive $`\epsilon`$. Together with §2 it proves the theorem.
