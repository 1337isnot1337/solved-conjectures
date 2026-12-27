# A smooth genus-two surface covered by its systoles

OpenAI Codex and Cinna Davis

Let $`s`$ be the least length of a noncontractible loop on a closed Riemannian surface. Gromov calls the surface **isosystolic** if that length can be attained through every point. In §5.6.B of <https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/fillingRiemannianManifolds.pdf#page=62> he suggests that a nonsingular example with negative Euler characteristic is unlikely.

**Theorem.** There is a smooth Riemannian metric on a closed orientable surface of genus two with $`s=4`$ and a noncontractible loop of length four through every point. Its area is strictly less than $`48(\sqrt2-1)`$.

The starting geometry is the six-octagon surface of Katz and Sabourau, Proposition 3.1 of <https://arxiv.org/pdf/math/0501017#page=5>. That metric has sixteen cone points of angle $`9\pi/4`$. We change the angle between two unit gradients near each of those points. Keeping both gradients of norm one leaves two families of equal-length paths available, even in the changed region. To rule out shortcuts we construct functions separating opposite edges of an octahedron.

## 1. A quadrilateral with two unit gradients

Use the constants

```math
 a=1/\sqrt2,\qquad b=\sqrt2-1,\qquad \epsilon=1/50 .
```

The quadrilateral is

```math
 Q=\{(u,v)\in[0,1]^2:au\le v,\ av\le u\}.
```

Call the origin the tip and write $`O=(1,1)`$. The other corners are $`(1,a)`$ and $`(a,1)`$. Specify the inverse metric in the coordinate coframe by

```math
 (g^{ij})=
 \begin{pmatrix}1&c\\c&1\end{pmatrix},
 \qquad 1/2\le c\le a .
 \tag{1}
```

In particular $`|du|=|dv|=1`$. We require $`c`$ to be smooth, symmetric in the coordinates, equal to $`1/2`$ near $`O`$ and equal to $`a`$ except where both $`1-u`$ and $`1-v`$ are smaller than $`\epsilon`$. We also require flat collars on the sides $`u=1`$ and $`v=1`$ in which the sides are straight. These conditions are compatible.

To see this put $`p=1-u`$, $`q=1-v`$. Take a smooth function $`f:\mathbb R\to[1/2,a]`$ equal to $`1/2`$ on $`(-\infty,\epsilon/3]`$ and to $`a`$ on $`[2\epsilon/3,\infty)`$. In a sufficiently thin collar $`0\le p\le 2\eta`$ use

```math
 q=r+p/f(r),\qquad c=f(r).
 \tag{2}
```

For sufficiently small $`\eta\gt0`$, the right side of the first equation is a diffeomorphism of the real line as a function of $`r`$, since its derivative is uniformly positive and it tends to the two respective infinities. Write $`d(r)=\sqrt{1-f(r)^2}`$. The Euclidean coordinates in this collar are

```math
 X=p,\qquad Y=\int_0^r\frac{dt}{d(t)}+\frac{p\,d(r)}{f(r)} .
```

Indeed $`dq=f(r)\,dX+d(r)\,dY`$ by differentiation. Thus the inverse metric on $`dp,dq`$ is (1) and $`p=0`$ is straight. Use the transposed prescription by $`q=0`$. For $`4\eta\lt\epsilon/3`$ both prescriptions are $`1/2`$ on their overlap, and the first is $`a`$ for $`q\ge\epsilon`$, with the symmetric conclusion for the second. Extend by smooth interpolation in the bands $`\eta\le p\le2\eta`$ and $`\eta\le q\le2\eta`$ to a symmetric background function with the same range and prescribed constant regions. For example, use

```math
 a-(a-1/2)\chi(p)\chi(q),
```

with a smooth cutoff $`0\le\chi\le1`$ equal to one up to $`\epsilon/3`$ and zero from $`2\epsilon/3`$ on. Blend each collar prescription with this function using a cutoff equal to one up to $`\eta`$ and zero from $`2\eta`$ on, using identical cutoffs on the two sides. The functions being blended coincide wherever both collar cutoffs are nonzero. This gives the required $`c`$.

Where $`c=a`$ the Cartesian coordinates are

```math
 x=u,\qquad y=\sqrt2\,v-u .
 \tag{3}
```

The two sides from the tip make angle $`\pi/4`$, each has length one, and the angles at the two other corners distinct from $`O`$ and the tip are right angles. At $`O`$ the tangent vectors along the two inward coordinate rays have angle $`2\pi/3`$, since (1) gives cosine $`-c`$ for that angle.

## 2. The sphere and its double cover

Use the combinatorics of an octahedron with opposite pairs of vertices. In each triangular face $`ABC`$ put a copy of $`Q`$ at each vertex. At $`A`$ let $`u`$ correspond to the edge toward $`B`$ and $`v`$ to the edge toward $`C`$. Thus $`AB`$ starts along $`v=au`$, and $`AC`$ along $`u=av`$. The copy at $`A`$ meets the one at $`B`$ on $`u=1`$, by identifying the coordinates toward $`C`$. Apply the same rule to the other two pairs. The three corners $`O`$ coincide. The outside edges have length two.

All these gluings match by reflection in straight lines in flat collars. At $`O`$ the three flat angles sum to $`2\pi`$. Glue the eight faces along their edges, matching the named endpoints. Four right angles meet at each edge midpoint. We have a smooth sphere metric except at the six vertices, where the cone angle is $`4\cdot\pi/4=\pi`$. The metric is flat close to each vertex. Every symmetry of the octahedron acts by isometries.

Take the connected double cover branched at the six vertices. On the punctured sphere its monodromy sends every small loop around a puncture to the nontrivial permutation of the two sheets. The six permutations multiply to the identity. Completing the metric doubles each angle $`\pi`$ to $`2\pi`$, giving a smooth surface $`M`$. It is orientable and its Euler characteristic is $`2\cdot2-6=-2`$.

The area element on a quadrilateral is $`du\,dv/\sqrt{1-c^2}`$. For $`c`$ constantly equal to $`a`$ the quadrilateral has area $`b`$ by (3). With the change near $`O`$ the area is strictly smaller. There are $`2\cdot8\cdot3=48`$ quadrilaterals on $`M`$.

## 3. Opposite edges have distance at least two

We work on the sphere. For opposite edges $`E,-E`$, assign value $`+1`$ to the two vertices of $`E`$, value $`-1`$ to those of $`-E`$, and zero to the other two vertices. We will extend these values to a 1-Lipschitz function constant on each of the two edges. Every face has one zero vertex $`C`$ and two signed vertices $`A,B`$.

### Opposite signs

Suppose the signs at $`A,B`$ are $`+,-`$. Use $`1-u`$ in the quadrilateral of $`A`$, and $`u'-1`$ at $`B`$, where $`u'`$ is the coordinate toward $`A`$. At $`C`$, let $`r,t`$ be the coordinates toward $`A,B`$ respectively, and use $`r-t`$. These prescriptions agree on the seams, and $`|dr-dt|^2=2-2c\le1`$.

Along $`AB`$ the function is linear in arclength. On $`AC`$ it is $`1-a\lambda`$ at distance $`0\le\lambda\le1`$ from $`A`$ and $`(1-a)\lambda`$ at distance $`0\le\lambda\le1`$ from $`C`$. The analogous values on $`BC`$ have the opposite sign.

### Equal signs

For signs $`+,+`$ we construct a function $`1-D`$. First define an auxiliary function $`D_0`$. At $`A`$, put $`D_0=\sqrt2\,v-u`$. At $`B`$, use the same rule with $`A,B`$ interchanged. At $`C`$, put

```math
 D_0=\min\{1-|r-t|,\ \sqrt2-\min(r,t)\}.
```

At the seam $`r=1`$, for example, $`t=u\ge a`$ and both definitions give $`\sqrt2-u`$. The other seams match by symmetry. The value is zero on $`AB`$. On $`AC`$ the values are $`a\lambda`$ on the half from $`A`$ and $`1-(1-a)\lambda`$ on the half from $`C`$, with the distance convention above. On the latter half, $`r=\lambda`$ and $`t=a\lambda`$, so the first entry in the minimum gives the stated value. The values on $`BC`$ are the same with the vertex names exchanged.

For $`c=a`$, $`D_0`$ has differential of norm at most one in each smooth piece, by (3) and the bound on $`|dr-dt|`$. Near $`O`$ we must accommodate the change in $`c`$. Define $`R`$ on each of the three quadrilaterals to be Euclidean distance in (3) to $`(1,b)`$, using that formula even in the changed region. These functions agree on the seams by symmetry. Put

```math
 D=\min\left\{D_0,\ \frac38+\max(0,R-1/20)\right\}.
 \tag{4}
```

Where both $`p,q\le\epsilon`$, (3) gives $`R\le\sqrt3\,\epsilon\lt 1/20`$. In this square $`D_0\ge\sqrt2-1-\sqrt2\,\epsilon\gt3/8`$ in all three copies. Thus $`D`$ is constant on a neighborhood of the metric change. Elsewhere the unit differential bound follows from the flat formulas and is preserved by maxima and minima.

We check that (4) does not affect the boundary data. On the half of $`AC`$ from $`A`$, $`R\ge b`$ since the distance from $`(1,b)`$ to the line $`y=x`$ is $`b`$. Hence $`D_0-R\le a-b`$. On the other half,

```math
 R=\sqrt{(1-\lambda)^2+b^2}
 \ \ge\ (1-a)(1-\lambda)+19b/20 ,
```

by Cauchy–Schwarz, since $`(1-a)^2+(19/20)^2\lt1`$. There $`D_0-R\le a-19b/20`$. Both bounds are less than $`3/8-1/20`$. The same holds on $`BC`$. On $`AB`$ the value stays zero. For signs $`-,-`$ use the negative of $`1-D`$.

The face functions now agree on all edges. The bounds on their pieces give the Lipschitz bound in the glued length metric. Equivalently, integrate on piecewise smooth paths transverse to the seams and pass to arbitrary distances by approximation. The two edge values differ by two, as required.

## 4. No shorter noncontractible loop

If there were such a loop of length less than four on $`M`$, we could take it smooth and disjoint from the six ramification points by approximation. Its projection has length less than four, and avoids the vertices.

If five vertices lie in one component of the complement of the projected image, join them by an embedded finite tree there. The complement of that tree in the sphere is an open disk containing the image and at most one branch point. Each component of its inverse image is a disk, which contradicts noncontractibility.

Otherwise the components partition the six vertices into sets of size at most four. Group the sets into two parts of size at least two. This is possible by taking one set of size two to four if it exists, or two singleton sets otherwise. Every edge joining different parts meets the projected image.

Some pair of opposite edges both join different parts. Indeed, if each part contains an antipodal vertex pair, join a vertex of one pair to a vertex of the other pair and also join their antipodes. Otherwise there are at least two antipodal pairs split by the partition. From these choose vertices in different parts, one from each pair, and use the edge between them and its opposite.

The closed projected loop therefore visits two sets at distance at least two. It has length at least four, a contradiction.

## 5. A loop of length four through every point

Fix a face $`ABC`$. Call the hemisphere with pole $`C`$ the northern hemisphere, so that $`AB`$ lies on the equatorial four-cycle. In the quadrilateral at $`A`$, start at

```math
 u=1,\qquad v=s_0,\qquad a\lt s_0\lt1
```

and follow the negative gradient of $`u`$. This is a unit-speed path, with $`u`$ decreasing at speed one and

```math
 \frac{dv}{du}=c(u,v).
```

It reaches $`AC`$, where $`u=av`$. Indeed, $`v-au`$ stays at least $`s_0-a\gt0`$ as $`u`$ decreases, $`v`$ decreases, and $`u-av`$ decreases at speed $`1-ac\ge1/2`$. If the path lasted until $`u=0`$ without hitting $`AC`$, we would have $`v\gt0`$ there. At the hit, the inequality $`v\le1-(1-u)/2`$ gives

```math
 v\le\frac1{2-a}\lt4/5 .
```

Thus we are in the flat part of (3), at $`x=y=u`$. Continue horizontally to $`x=0`$. To see where this goes, unfold the next sector at $`A`$ across $`AC`$. The two sectors form a right angle between $`AB`$ and $`A(-B)`$, where $`-B`$ is the antipode of $`B`$ in the octahedron. Within radius $`4/5`$ of $`A`$ they are Euclidean, since each coordinate is a projection of length at most that radius. The continuation stays within this disk and ends in the interior of $`A(-B)`$. Its length is the value of $`u`$ at the hit. Together the two pieces have length one.

Reflect this path by the symmetry interchanging $`A,B`$ and fixing $`C`$. The starting point on the seam is fixed. The two paths give a simple arc of length two in the northern hemisphere from $`A(-B)`$ to $`B(-A)`$. Indeed the first pieces stay in the interiors of distinct quadrilaterals except at the common start and the hits, and the continuations are in the respective adjacent faces. Only the two endpoints are on the equator.

Reflect the arc across the equator to get a simple closed curve of length four avoiding all six vertices. The two equatorial arcs between its endpoints contain two vertices each. The poles $`C,-C`$ lie on the same side of the closed curve, since the reflection preserves each side by fixing the equatorial arcs pointwise. Thus the two disks cut off by the curve contain two and four branch points. Both have connected preimages, and the bounding curve has two lifts of degree one since both counts are even. Each lift is nonseparating, as the two preimages still join across the other lift. In particular both lifts are noncontractible.

Finally take any interior point in the quadrilateral at $`A`$ with $`au\lt v\lt u`$. Following the **positive** gradient of $`u`$ reaches $`u=1`$ with $`a\lt v\lt1`$. The upper inequality holds because $`u-v`$ increases, and the lower one follows by uniqueness for the differential equation, since the boundary $`v=au`$ is a solution in the flat region along that edge. Thus the point belongs to one of the paths just constructed. Exchanging $`B,C`$ covers the other half, and symmetry covers the corresponding open sets in every face. Taking both lifts covers a dense subset of $`M`$.

The least length of a noncontractible loop based at a point is 2-Lipschitz in the base point, by adjoining a path and its reverse. It is attained on a compact Riemannian surface by a shortest segment to a nonidentity translate in the universal cover. It equals four on the dense subset, hence everywhere. This proves the theorem.
