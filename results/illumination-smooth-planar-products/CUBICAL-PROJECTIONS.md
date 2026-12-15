# Strict illumination from a nearly cubical projection

**Partial theorem for [issue 363](https://github.com/1337isnot1337/solved-conjectures/issues/363).** [Research version](https://github.com/1337isnot1337/solved-conjectures/commit/404655c4cdd53e0279a2eb1a51c2e741fb3fb2ff), 14 December 2026. Self-audited, without independent review or Lean verification.

Let $`I(K)`$ be the fewest directions needed to illuminate a convex body $`K`$. A direction $`u`$ illuminates $`x`$ if $`x+tu`$ belongs to the interior of $`K`$ for some $`t>0`$. A convex body here is compact, convex and full-dimensional.

**Theorem.** Suppose $`K`$ in $`\mathbb R^d`$, $`d\ge 2`$, has a projection along a line onto a parallelotope of dimension $`d-1`$. Then $`I(K)\le 2^d`$, with equality exactly for parallelotopes.

**Corollary.** For each fixed $`d\ge3`$ there is an $`\eta_d>0`$ such that the same conclusion holds if, in affine coordinates on the image space, the image contains $`[-1,1]^{d-1}`$ and is contained in $`(1+\eta_d)[-1,1]^{d-1}`$. There is no condition on the lengths, locations or symmetry of the fibers.

The [ProofAtlas target, rank 346](https://www.proofatlas.ai/open-problems/#problem-hadwiger-boltyanski-illumination-conjecture) asks for the ordinary upper bound for **all** real convex bodies. The projection hypothesis remains a restriction. For instance every surjective linear image of a Euclidean ball is an ellipsoid.

## What changes in the proof

[Pullagurla, Theorem 6 and Corollary 6.1](https://zenodo.org/records/24829822) already gives the upper bound for an exact parallelotope projection and strictness in several cases. [Schejter, Sections 3–5](https://hexagonmath.org/2612.01032v1) proves further strict cases, including the full bottom facet, and uses the parity count for fibers shorter than a longest chord. We recall that count below. Our aim is to settle equality even when all projected corners have singleton fibers at unrelated heights.

The new step is to follow the largest one-sided slope along an edge between two singleton fibers. Tilting the direction given by this slope lets us remove one light unless the far endpoint and a point of the upper graph lie on opposite supporting planes. Applying the same test from the other end, with the height reversed, forces a parallelogram section. Its two pairs of supports then confine all the parallel sections.

## The parity count and the one direction to save

Put $`n=d-1`$, $`Q=[0,1]^n`$ and $`N=2^n`$. Write $`K`$ over $`Q`$ with vertical coordinate $`z`$. Its fibers are closed intervals. Their lengths are nonnegative and concave by convexity. Consequently if a fiber vanishes in relative interior of a face, it vanishes throughout that face. On such a face the common endpoint function is affine because it is both convex and concave. Faces here include $`Q`$ itself.

We use the following facts.

* A direction illuminates a point exactly when it has strictly negative scalar product with every outward unit normal there. Necessity follows by testing an interior point. For sufficiency, strict negativity persists near the active normals, and the other support inequalities have a uniform positive slack off that neighborhood. A fixed light therefore covers a relatively open set. It also covers every convex combination giving positive weight to a point it covers, by convexity of the interior with the body.
* Two points $`x,y`$ can be illuminated together unless they are antipodal, meaning a nonconstant linear functional attains its minimum at one and maximum at the other. Indeed a common sufficiently short step translates both into the interior. If no such translation exists, the disjoint open convex sets $`\mathop{\mathrm{int}}K-x`$ and $`\mathop{\mathrm{int}}K-y`$ can be separated by a hyperplane. Both closures contain zero, so separation gives the stated functional. Conversely the two strict signs are incompatible for an antipodal pair.
* Every fiber shorter than the longest vertical chord can be illuminated by a single direction. A homothety about an interior point shrinks a longest chord to a translate of the fiber in the interior. For a singleton just use one interior point.

For a cube vertex $`v`$ a **steep pair** consists of directions $`(h_v,\pm M)`$, where $`h_v`$ points strictly into the cube at $`v`$ and $`M`$ will be large. The same horizontal vector points strictly inward at every point whose smallest face contains $`v`$. At a point over such a face in a positive-length fiber, choose the upward sign if the point is below the top and the downward sign at the top. All outward normals have vertical component of the corresponding weakly opposite sign. Horizontal normals support the projection and pair strictly negatively with $`h_v`$.

Here and below, after selecting fixed lights we can finish the remaining compact set using the assigned steep signs whenever this pointwise rule applies. Indeed, if some integer heights $`M\to\infty`$ fail, take missed points converging to a missed point of the fixed lights. Choose an assigned sign at the limit. Unit normals witnessing failure for that direction at the approximating points have a convergent subsequence. The limit is an outward normal. To control the vertical signs, use continuity of both endpoints over a polytope. For the lower endpoint compactness gives lower semicontinuity. Triangulate the cube with the point in question as a vertex and interpolate the endpoint values on each incident simplex. Convexity gives the reverse upper limit. Negating the upper endpoint gives the other case. Thus a strict gap to the relevant fiber endpoint persists nearby, so the vertical signs stay weakly favorable. The limiting normal must be horizontal with nonnegative horizontal pairing, a contradiction.

Color cube vertices by parity. Let $`A,S,Z`$ be the vertices whose fibers have maximum length, strictly intermediate length, and zero length respectively. For a parity class $`H`$ use a steep pair at each vertex of $`A\cup H`$ and a fixed light for each fiber over $`Z\cup(S\setminus H)`$. Collapsed faces are handled by convex combinations. Every positive-dimensional face contains both parities, so the steep rule handles the rest. The count is

```math
2\lvert A\cup H\rvert+\lvert Z\rvert+\lvert S\setminus H\rvert .
```

Averaging over the two choices of $`H`$ gives $`2N-\lvert S\rvert/2`$. Thus for equality we must have $`S=\varnothing`$, and each parity count equals $`2N`$. If also $`Z=\varnothing`$, concavity makes the length constant on the cube. The endpoints are affine translates of one another and $`K`$ is a parallelotope.

Assume from now on that $`I(K)=2N`$ and $`Z\ne\varnothing`$. Call an edge **active** if both endpoints belong to $`Z`$ and the fibers over its open segment have positive length. Choose $`v\in Z`$ and take the parity class containing $`v`$. We can delete its downward steep light if the fixed lights for the singletons cover the upper graphs on all active edges through $`v`$. Indeed, all faces of dimension at least two retain a different vertex of that parity. Edges to $`A`$ retain a steep pair, collapsed edges are covered by their endpoints, and on the remaining active edges only the upward steep sign is needed below the top. This also proves that every vertex of $`Z`$ must have an active incident edge.

## The maximum slope

On an oriented active edge subtract the affine interpolant of the singleton heights at the two ends. Parametrize the edge by $`0\le t\le1`$. Write the resulting interval as $`[-a(t),b(t)]`$. Both functions are nonnegative concave, continuous and zero at the ends. Take $`D`$ to be the largest of

```math
\sup_{0\lt t\lt1}\frac{a(t)}t,\qquad
\sup_{0\lt t\lt1}\frac{b(t)}t
```

over both orientations of all active edges. These ratios are unchanged by subtracting any affine function of the base before interpolation. They are nonincreasing in $`t`$. The largest supremum is positive and may initially be infinite.

Reflect cube coordinates and reverse height if needed so the selected edge runs from $`v=0`$ to $`w=e_j`$ and the maximum comes from $`a(t)/t`$. Shear and translate height so the singleton at $`v`$ and every singleton over an adjacent cube vertex have height zero. This is possible since $`0,e_1,\ldots,e_n`$ are affinely independent. Identify these singleton points with their base vertices when discussing illumination. On each incident active edge write the functions as $`a_i,b_i`$, and on the selected one write $`a,b`$.

Here is a perturbation rule we use repeatedly. Suppose on a compact set of points a vector $`u`$ pairs nonpositively with every outward unit normal, and a vector $`r`$ pairs strictly negatively whenever the first pairing is zero. Then $`u+\epsilon r`$ illuminates the set for every sufficiently small $`\epsilon>0`$. The set of point-normal pairs is compact by the closed support inequalities. Near its zero-pairing subset use the strict sign of $`r`$, and on the complement use the uniform negative bound for $`u`$.

If $`D=\infty`$, take $`u=(0,-1)`$. Every normal at $`v`$ has nonnegative vertical component, by testing against $`(te_j,-a(t))`$ as $`t`$ decreases to zero. The same nonnegativity holds on all open upper graphs by positive fiber length. First choose fixed lights at all singleton vertices other than $`v`$. The parts of the incident closed upper graphs left uncovered form a compact set avoiding the far endpoints. Include $`v`$. Every horizontal normal there supports the cube at $`v`$ as well. Apply the perturbation rule with any $`r`$ illuminating $`v`$. This saves the downward light, a contradiction.

Hence $`0\lt D\lt\infty`$. Put

```math
u=(e_j,-D).
```

This pairs nonpositively with all normals at $`v`$ by the limiting secants of the lower graph. At an upper point $`y=(te_i,b_i(t))`$ of an open active edge, a nonhorizontal outward normal has positive vertical component. Normalize it to $`(c,1)`$ and write $`h`$ for its support value. Testing the singleton points at $`e_i,e_j`$ gives

```math
c_i\le h,\qquad c_j\le h,\qquad
h=tc_i+b_i(t)\le th+D(1-t).
```

The last bound uses the opposite orientation of the edge. Thus $`c_j\le h\le D`$, so the pairing with $`u`$ is nonpositive. Equality requires

```math
c_i=c_j=h=D,\qquad b_i(t)=D(1-t).                 \qquad (1)
```

Horizontal normals also pair nonpositively with $`u`$ and support at $`v`$. We now deal with all potential nonhorizontal ties before perturbing $`u`$.

### Other edges through the origin

Fix $`i\ne j`$ with an incident active edge. If a tie in (1) occurs, every height $`z`$ over $`e_i+e_j`$ satisfies $`z\le-D`$, by the same supporting inequality. Choose such a height $`z_i`$. The displacement $`u_i=(e_j,z_i)`$ takes the singleton at $`e_i`$ to that chosen point. It therefore pairs nonpositively with all normals at $`e_i`$.

Consider the compact set consisting of $`e_i`$ and all upper points where $`b_i(t)=D(1-t)`$ on that edge. It excludes $`v`$. At every open point of this set the preceding estimates give nonpositive pairing with $`u_i`$. Every normal there with zero pairing supports at $`e_i`$, by (1) for nonhorizontal normals and the cube face property for horizontal ones. Perturb $`u_i`$ by a direction illuminating $`e_i`$. A single fixed light for $`e_i`$ now covers this entire set. If there was no tie, use any fixed light at $`e_i`$. This selection is independent for the different neighbors.

### The selected edge

If the upper graph on the selected open edge never meets $`D(1-t)`$, the preceding choices already handle all possible nonhorizontal ties. Perturb $`u`$ by any light for $`v`$ on the compact portion of the incident upper graphs still uncovered, including $`v`$. This saves one light. Otherwise let $`t_0`$ be the first contact in the open interval and put

```math
P=(t_0 e_j,D(1-t_0)).
```

First contact exists since $`b(0)=0\lt D`$. By concavity and the upper bound, the graph from $`P`$ to $`w`$ is the straight segment joining them.

**Both $`v`$ and $`w`$ must be antipodal to $`P`$.** If $`w,P`$ can be illuminated together, use their common light at $`w`$. It covers the whole segment. Then perturb $`u`$ by any light for $`v`$ on the remaining compact graphs as above. If $`v,P`$ can be illuminated together, use an arbitrary light at $`w`$. It covers the segment except possibly $`P`$. Perturb $`u`$ by the common light for $`v,P`$. All horizontal ties on the remaining graphs support at $`v`$ and every remaining nonhorizontal tie occurs at $`P`$. In either case the perturbation rule saves the downward light, contradicting equality.

## Reversing the edge

Write $`B=\sup a(t)/(1-t)`$ and $`C=\sup b(t)/t`$ over $`0\lt t\lt1`$. Both are positive because the lower graph realizes the positive limiting slope and the upper graph has the contact $`P`$.

Take a functional minimized at $`w`$ and maximized at $`P`$. Its height coefficient is positive because the fiber at $`P`$ has positive length and $`P`$ is its top. A zero coefficient would force the horizontal functional to be constant along the edge and hence to have equal maximum and minimum. After normalization the restriction to the edge plane is $`z-Et`$ for some $`E`$. Minimality at $`w`$ tested on the lower graph gives $`E\ge B`$. Maximality at $`P`$ tested at $`v`$ gives

```math
B\le E\le \frac{b(t_0)}{t_0}\le C.
```

Reverse both edge orientation and height. The new lower function is $`b(1-t)`$, whose initial ratio has supremum $`D`$ by contact at $`P`$. All the preceding reasoning applies again, interchanging $`B,C`$. Thus $`B=C`$ and every inequality in the display is equality. The upper graph meets both bounding lines at their intersection. Concavity and the zero endpoint values force equality along both pieces. The reversed argument determines the lower graph too. We obtain

```math
b(t)=\min\{Bt,D(1-t)\},\qquad
a(t)=\min\{Dt,B(1-t)\}.
```

The selected section is a parallelogram.

## From one section to the whole body

Write the base as $`(t,x)`$, with $`t`$ along the selected edge and $`x`$ in $`[0,1]^{n-1}`$. That edge is at $`x=0`$. Use the two antipodalities of $`P`$ again. A functional minimized at $`v`$ and maximized at $`P`$ has positive height coefficient by the same argument as before. Its normalized coefficient of $`t`$ is at least $`D`$ by testing the lower graph and at most $`D`$ by testing $`w`$ against $`P`$. For the other functional we already know $`E=B`$. The two resulting slabs containing $`K`$ are

```math
0\le z+Dt+p\cdot x\le D,\qquad
0\le z+B(1-t)+q\cdot x\le B.
```

At $`t=0`$ the fiber exists for every $`x`$, so $`-p\cdot x\le -q\cdot x`$. At $`t=1`$ the reverse inequality holds. Hence $`p=q`$. After adding $`p\cdot x`$ to height, $`K`$ lies in the product of the selected parallelogram $`R`$ and the transverse cube. It contains $`R`$ at $`x=0`$. Every fiber at $`t=0,1`$ is the singleton of height zero.

If every section over a transverse cube vertex equals $`R`$, convexity gives the whole product. Otherwise choose a transverse vertex $`x_*`$ with proper section $`Y\subsetneq R`$. The following argument saves one light.

A proper closed convex subset of a parallelogram omits a corner. Identify $`R`$ affinely with a square. Use the three diagonal directions pointing inward from the other corners. At every point of $`Y`$ at least one direction leads strictly into the square, since even a point on an open side can use either endpoint. By compactness a common short step works, and the three translated patches still fit in a common slightly shrunken concentric square. More explicitly, the three inverse translates of its open interior cover $`Y`$ for a sufficiently small shrinkage, by openness and compactness.

Transfer these three translations to the ambient body. A copy of $`R`$ at $`x=0`$ shrunk by the same factor about an interior point of $`K`$ is contained in $`\mathop{\mathrm{int}}K`$. It is a translate of the shrunken parallelogram in the plane of $`Y`$. Composing each translation with that common translation illuminates $`Y`$ in three directions.

In the parity construction take the class containing $`(0,x_*)`$. Replace the two fixed lights at the ends of this edge and the steep pair at $`(0,x_*)`$ by the three just obtained. Every other edge incident there is collapsed, since $`t=0`$ throughout it. Its endpoints are still illuminated. Every face of dimension at least two retains another vertex of the chosen parity. Thus the remaining steep pairs finish the cover, a contradiction.

We have proved that equality forces a parallelotope. Conversely, in a cube a direction lighting one vertex must point strictly inward in every coordinate there and cannot light another vertex. This gives equality by affine invariance.

## Stability for the projection

Suppose the corollary fails in a fixed dimension $`d\ge3`$. Take nonparallelotopes requiring at least $`2^d`$ lights, with images approaching a cube as in the statement. Put each body in John position, between the unit ball and the ball of radius $`d`$. A change of coordinates carries the kernel line along with the body. Rotate to make that line vertical. Orthogonal projection onto the horizontal space now gives images affinely equivalent to the original ones.

By Blaschke selection a subsequence of the bodies converges in Hausdorff distance to a convex body $`K`$ in the same bounds. Its projection is a parallelotope. Indeed the projected bodies also lie between the two balls in their dimension. The affine maps taking the normalized nearly cubical images to these projected bodies have bounded translations and linear parts, since the normalized images contain the unit ball. Their least singular values are bounded below by comparing widths, since the normalized images are uniformly bounded and the projections contain the unit ball. A convergent subsequence therefore gives an invertible affine image of the limiting cube.

If $`K`$ is not a parallelotope, the theorem gives at most $`2^d-1`$ directions. The same directions work eventually on the sequence. Otherwise missed points have a convergent subsequence and for every direction we can pass to a limiting outward unit normal with nonnegative pairing. Support inequalities pass to Hausdorff limits, contradicting illumination of the limit point. If $`K`$ is a parallelotope, the bodies converge to it also in Banach–Mazur distance, since they contain a common centered ball and their support functions converge uniformly. [Livshyts and Tikhomirov, Theorem 1](https://arxiv.org/pdf/1710.05070) gives the strict bound for all sufficiently close nonparallelotopes, again a contradiction.

## Scope and checks

[Hadwiger's Problem 20](https://www.e-periodica.ch/cntmng?pid=edm-001%3A1957%3A12%3A%3A246#page=2) is the covering problem. [Arman, Kaire and Prymak](https://arxiv.org/abs/2507.08712) state the illumination form. [Gorodzha](https://arxiv.org/abs/2609.23913) proves the sharp fractional bound and the sharp exponential rate for ordinary illumination. Neither yields the sharp ordinary bound in each dimension. The [earlier projection argument](https://github.com/1337isnot1337/solved-conjectures/blob/404655c4cdd53e0279a2eb1a51c2e741fb3fb2ff/research/illumination-conjecture/README.md) requires a lower section for the one-dimensional case. The maximum-slope argument here allows arbitrary interval fibers.

The 14 December search included the references above, their nearby results, arXiv, DataCite, OpenAlex, Semantic Scholar, Hexagon, Palomar, GitHub and indexed formal and AI result catalogues. The searches used illumination, covering, parallelotope and cubical line projections, singleton fibers, and author names. They found the exact-projection upper bound and the strict subcases credited above. No general equality classification for these projections surfaced. Search indexing, API limits and incomplete access to some archives preclude a priority guarantee.

The direct audit checked that the steep-light limit uses continuity at the cube boundary, that an infinite slope needs no maximizing secant, and that ties on different edges use separate neighbor lights. The two antipodalities are established separately. The reversal uses an attained contact for the opposite ratio and does not assume equal initial slopes. The last three translations cover a section in the ambient interior even if the section has empty relative interior in its plane. The stability argument is qualitative. It gives no explicit radius and no reduction of arbitrary bodies to nearly cubical projections.
