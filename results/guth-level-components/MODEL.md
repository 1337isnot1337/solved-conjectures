# A triangle gluing problem equivalent to Guth’s question

OpenAI Codex and Cinna Davis

Guth asks for a Morse function on each closed Riemannian surface for which every component of every level has length at most a universal multiple of the square root of the area. See Burns and Matveev, [§8.7, functional (b)](https://arxiv.org/pdf/1308.5417v3#page=22) and [Question 8.7.3](https://arxiv.org/pdf/1308.5417v3#page=24). We give an equivalent question about gluing the triangles of a subdivision in some order. We do not know the required bound.

## The discrete question

Let $`T`$ be a finite simplicial triangulation of a connected closed surface, with $`n`$ triangles. Both orientability types are allowed. Start with separate triangles, keeping their side identifications as instructions. Choose a total order on the edges of $`T`$. At each step glue the two sides of the next edge, in the prescribed direction.

Trace boundary circuits by going along the still free sides, passing through the successive glued corners at each endpoint. Equivalently, splicing two free sides removes them and joins their incident ends in the prescribed pairs. We retain circuits through a common vertex separately according to the corner order. One can also see these circuits by taking a disk inside each triangle and attaching narrow bands across precisely the glued edges. Each unused side contributes one mark to its boundary circuit. A circuit without marks has length zero.

Let $`B(T)`$ be the minimum over orders of the largest number of marks on **one** circuit, over all stages including the initial stage. In this definition a gluing can merge two circuits, split one in two or leave one circuit. No global orientation is needed.

Write $`T_m`$ for the usual subdivision into $`m^2`$ triangles per original triangle by lines parallel to its three sides, at the fractions $`i/m`$ for $`1\le i\lt m`$.

**Theorem.** Guth’s question has an affirmative answer if and only if there exists an absolute $`K`$ such that for every $`T`$ as above,

```math
\liminf_{m\to\infty} \frac{B(T_m)}{m} \le K\sqrt{n}.
```

One can equivalently put a limsup here, or take the infimum over all positive integers $`m`$. These are equivalences of uniform estimates. No uniform rate of subdivision is required.

The proof relates single boundary circuits to single level components in both directions. For context, Colin de Verdière, Hubard and de Mesmay [§3](https://arxiv.org/pdf/1408.4036#page=6) compare the discrete and Riemannian lengths of curves. We use the same equilateral cone metric in one direction, with a separate argument for a whole sequence of level components.

## From an edge order to a Morse function

A smooth triangulation here uses smooth nondegenerate triangle parametrizations up to their edges, agreeing on shared edges in affine coordinates. Suppose each face map from the unit equilateral triangle to the surface is $`H`$-Lipschitz. We claim that for every $`\eta>0`$ there is a smooth Morse function with every level component of length at most

```math
4H B(T)+\eta.
```

Use an optimal order with $`q`$ edges. Barycentrically subdivide the triangles for the following construction only. Assign values zero at the face centers, one at the old vertices, and

```math
t_j=1-\rho^j,\qquad 0<\rho<1,
```

at the midpoint of the edge of rank $`j`$. Extend affinely on each small triangle using its original face coordinates. Call this function $`F`$.

For $`0\lt t<1`$ there is one segment in each small triangle. It starts on the radius from the face center to the vertex. If $`t\lt t_j`$ it runs to the radius from the center to the edge midpoint. Thus the two segments at that side run together along the face, realizing its mark. If $`t>t_j`$ it runs instead to the half-edge from the vertex to the midpoint and continues through the next face at the same vertex. This is exactly the splice in the boundary rule. At equality the four incident segments meet at the midpoint. In particular at a critical level the affected component uses at most the marks of two circuits just before the gluing.

The number of segments belonging to free sides on any one component is at most $`4B(T)`$, counting an edge at equality as still free. Each segment has length at most $`H`$. A segment at an already glued edge $`i`$ lies in the corner at the old vertex, in a triangle of scale at most $`(1-t)/(1-t_i)`$. For $`t\ge t_j`$ and $`i\lt j`$ this is at most $`\rho`$. At a regular level count the **most recently** glued edge separately. Its four segments could still be long. But immediately below its saddle they were all free, and each component just above the saddle uses parts of at most two preceding circuits. Thus the $`4B(T)`$ count still works if those four segments are counted as free. This convention applies until the next critical value, when the preceding edge is already short. The total contribution of all other glued edges is at most $`6nH\rho`$. At zero and one the level components are points. Choose $`\rho`$ small enough, then use the smoothing lemma below.

## Smoothing lemma

In a fixed smooth triangulation, let $`F`$ be continuous and affine in the coordinates of each triangle. Assume that every edge has different endpoint heights, and that at each vertex the neighboring signs relative to its value are either constant or have exactly four changes in cyclic order. Then smooth Morse functions exist with maximum level-component length at most that for $`F`$ plus any prescribed error.

These hypotheses hold above. Around each midpoint the lower face centers alternate with the higher old vertices. All other vertices are extrema.

Here are details to keep the length assertion uniform in the level. In a smooth coordinate disk at a vertex subtract the vertex value and use polar coordinates $`(r,\theta)`$. The rays of the incident edges have distinct limiting directions, with positive sector angles. The first-order model on the tangent sectors is $`r\phi(\theta)`$, with $`\phi`$ continuous, piecewise smooth and nonzero at all edge directions. Within each sector it is the restriction of a linear functional to the unit circle. Its zeros are simple and interior to the sectors. There are four or none.

If the incident edges are curved, use angular coordinates in the punctured disk that fix their directions. Indeed each edge has angle $`\theta_i+O(r)`$ varying smoothly with $`r`$. Add these small angular displacements to the constant directions with disjoint smooth angular cutoffs equal to one near the corresponding rays. This gives a smooth polar change for $`r>0`$ that differs from the identity by $`O(r)`$ in angle. In these coordinates the function on each closed sector is $`r\phi+O(r^2)`$, with the expansion differentiable in polar coordinates. On any annulus rescaled to fixed radii the remainder divided by the outer radius tends to zero in the piecewise $`C^1`$ norm.

Inside a disk of radius $`s`$, cut off the remainder on the outer annulus $`[s/2,s]`$. This creates no critical points for small $`s`$, since each linear model has nonzero gradient, including the one-sided limits. Along an edge the radial derivative keeps its nonzero sign. On the next annulus interpolate to a smooth angular factor by smoothing $`\phi`$ only in very small disjoint intervals around the edge directions. Keep its sign there and make the uniform change small enough that the radial derivative, including the cutoff term, stays away from zero on those intervals. On a further annulus return to the original polar angle by cutting off the angular displacements, now in a smooth profile. This last change is small in the rescaled $`C^1`$ norm.

The smooth profile can be joined through profiles with simple zeros to $`\cos(2\theta)`$ in the saddle case, and to $`1`$ or $`-1`$ at an extremum. Indeed move the four cyclically ordered zeros to the appropriate four target zeros by a circle diffeomorphism isotopic to the identity. A lift with positive derivative can be interpolated linearly with the identity lift. After this motion the ratio of the two profiles is smooth and positive, including at the zeros, and can be interpolated to one. Take this path constant near its endpoints. For its profiles $`\psi_u`$, the norm of $`(\psi_u,\partial_\theta\psi_u)`$ has a positive lower bound by compactness. Vary $`u`$ slowly in $`\log r`$, so that the extra term in the radial derivative of $`r\psi_u`$ is smaller than half this bound. The required annulus has a fixed ratio of radii independent of $`s`$. Finally replace the radial factor by a positive increasing factor, equal near zero to a constant times $`r^2`$, with positive derivative away from zero. For example interpolate the logarithmic derivative with respect to $`\log r`$ between two and one. This gives an ordinary nondegenerate quadratic critical point.

In these modified disks every level has length $`O_F(s)`$, with constants allowed to depend on the fixed triangulation and function. After rescaling by $`s`$, away from the quadratic centers there are finitely many fixed annuli with regular smooth models on closed sectors and convergence in $`C^1`$ on each sector. Finitely many graph charts with one partial derivative bounded away from zero bound the length of every level there. The sector formulas extend to the charts across their sides. The quadratic center has the same uniform length bound on the rescaled disk by splitting its conics into monotone arcs.

There remain seams along the edges away from the smooth cores. With $`s`$ fixed these are disjoint compact arcs extendible a little into the smooth parts. Their tangential derivative stays nonzero. In thin disjoint tubular coordinates smooth across each seam, preserving that derivative sign. More explicitly, extend each one-sided smooth formula across the seam and interpolate them by a smooth cutoff across a strip of width $`b`$. Their difference is $`O_s(b)`$ in the strip because they agree on the seam. Thus the transverse derivative is bounded independently of $`b`$, and the tangential derivative keeps its sign, since the cutoff depends only on the transverse coordinate. The extensions can agree at the ends where the formulas are already smooth. Every level in that strip is a graph over part of a transverse interval of length $`O(b)`$, with bounded slope depending on $`s`$. Make the total strip contribution tend to zero by taking $`b`$ sufficiently small after $`s`$.

The resulting functions converge uniformly to $`F`$ as $`s`$ tends to zero. For a sequence of components at levels converging to $`t`$, take a Hausdorff-convergent subsequence of the components. The limit is connected and lies in one component of $`F^{-1}(t)`$. Outside the disks and strips the original affine segments are unchanged. On each triangle these segments converge to the segment at $`t`$, possibly a point or empty. Their lengths converge in the fixed smooth face metric whenever the segments persist. Only triangles contributing a nonvanishing length need be counted. Each of their limiting segments belongs to the same limiting level component, as it meets the Hausdorff limit. No positive length is counted twice since each edge is nonconstant. Adding the vanishing disk and strip contributions gives the required upper bound by contradiction. This proves the lemma.

## Choosing a mesh

Here is a direct way to obtain the only mesh estimate needed in this direction. On a fixed smooth closed surface of area $`A`$, for all sufficiently small $`h>0`$ we can take a smooth triangulation with at most $`C A/h^2`$ faces and face Lipschitz constants at most $`C h`$. The constants are absolute. Skinny triangles cause no difficulty.

Start with a finite smooth triangulation. After a fixed preliminary subdivision, use a separate affine coordinate change on each face that makes the pulled-back metric Euclidean at one point. By continuity and sufficiently fine preliminary subdivision all length distortions on these faces are between $`1/2`$ and $`2`$. Cut each planar triangle by a square grid of mesh $`h`$. Include the cuts from **both** incident grids on a shared side. Choose generic offsets to avoid coincidences at corners. Subdivide each clipped cell by joining an interior point to all its boundary vertices, including the extra collinear ones. This gives compatible triangulations since all changes of parameter along a shared side are affine.

Whole squares contribute at most a constant times $`A/h^2`$ triangles. Boundary squares and added side cuts contribute $`O_M(1/h+1)`$ by the finite total perimeter and face count of the fixed preliminary triangulation. Take $`h`$ small enough to absorb that error. Every small triangle lies in one square, so the operator norm of its affine map from the unit equilateral triangle is at most a constant times $`h`$, even when the inverse is poorly conditioned.

For the $`m`$-fold subdivision of this mesh the Lipschitz bound is $`C h/m`$. If the discrete estimate holds, take an $`m`$ with $`B(T_m)/m\le (K+1)\sqrt n`$. The previous construction gives the desired bound $`C'(K+1)\sqrt A`$ after enlarging the constant to absorb the smoothing error. Thus even a bound on the infimum over $`m`$ suffices.

## From a Morse function to edge orders

Use the piecewise Euclidean metric $`d`$ obtained by making every original face a unit equilateral triangle. Choose a smooth metric $`g`$ of area at most $`2n`$ that dominates $`d`$ in length. This is the unnormalized smoothing in [Lemma 3.3](https://arxiv.org/pdf/1408.4036#page=7) of Colin de Verdière, Hubard and de Mesmay. Directly, at a vertex of degree $`k`$ the cone metric in polar coordinates of period $`2\pi`$ is

```math
dr^2+(k/6)^2r^2\,d\theta^2.
```

Use this polar disk as a smooth chart. A constant multiple of the Euclidean metric dominates the cone metric there. Interpolate by a radial cutoff to this multiple in a sufficiently small disk, incurring arbitrarily small total area cost for the fixed finite triangulation. This also shows that the metrics have the same topology.

Suppose $`f`$ is any smooth Morse function in this metric with all its level components of length at most $`W`$. We prove

```math
\limsup_{m\to\infty} B(T_m)/m\le C W
```

for an absolute $`C`$. Order the edges by the values of $`f`$ at their midpoints, resolving ties arbitrarily. At any stage other than the empty and complete ones choose $`t`$ between the last processed and first unprocessed midpoint heights, allowing equality.

A circuit with more than three marks cannot contain a side of an untouched triangle, because all three sides of that triangle then form their own circuit. Thus each of its marks comes from a triangle with at least one processed and one unprocessed side. The segment between the two corresponding midpoints meets $`f^{-1}(t)`$. In particular each marked side lies within distance $`1/m`$ of this level in $`d`$. The union of the marked sides of a given circuit in the original surface is connected. Consecutive sides share the same original point of $`T_m`$ at their common end, even when intervening glued corners have been passed. A side can occur at most twice.

We give the counting details because a bound for the total length of a level would lose precisely the uniformity in genus that is at issue.

**A tube estimate.** For a union of $`b`$ connected finite rectifiable graphs of total $`g`$-length $`l`$, the number of small sides meeting its closed $`1/m`$-neighborhood in $`d`$ is at most

```math
C(ml+b)+O_T(1).
```

Indeed each graph can be traversed in length at most twice its length by doubling edges. Use the domination of $`d`$-length and place centers at intervals $`1/m`$ on each walk, also allowing a singleton graph. Balls of radius $`2/m`$ suffice. For clarity, on the complement of the $`10/m`$-disks about original vertices, such balls meet only a bounded number of small sides. A center at distance at least $`8/m`$ from the vertices admits the ordinary flat development on that scale. Within distance $`2/m`$ it can reach at most one distinct edge of its containing original face, since a point within $`2/m`$ of two sides of a unit equilateral triangle is within $`4/m`$ of their common vertex. After crossing one edge, a path of that length cannot reach another edge of the adjacent face either, since the crossing point would then be within $`4/m`$ of an endpoint. Unfolding these two faces gives the uniform lattice bound. Balls with closer centers contribute only sides meeting the vertex disks. In the finitely many incident sectors these disks meet a bounded number per sector for all sufficiently large $`m`$. This gives the additive term.

**One limiting component.** Take stages and circuits along a sequence $`m\to\infty`$, retaining only circuits with more than three marks. Pass to a subsequence on which the thresholds converge to $`t_*`$ and the compact connected side unions converge in Hausdorff distance. By the distance estimate and continuity their limit lies in a single component $`D`$ of $`f^{-1}(t_*)`$.

The level has finitely many components. Take pairwise disjoint open neighborhoods of them with disjoint closures. For all nearby values the whole level lies in these neighborhoods by compactness. Every marked side of the selected circuit is within $`1/m`$ of the portion in the neighborhood of $`D`$ once $`m`$ is large. This portion consists of a bounded number of components for the fixed $`f`$, and its total length tends to the length of $`D`$.

To see the last assertions, take small coordinate disks about the critical points of the limiting level in which $`f-t_*`$ is a signed sum of two squares. In a disk of radius $`r`$ all nearby levels have length $`O_f(r)`$, by circles or the finitely many coordinate-monotone arcs of hyperbolas. Choose the disk boundaries transverse to the limiting level wherever they meet it. Away from the disks the regular arcs and circles vary smoothly, including their transverse endpoints, so their lengths converge and their number stays bounded. The finite local models bound the number of components inside the disks as well. Letting $`r`$ decrease proves length convergence. This allows several critical points at one height.

Apply the tube estimate to this portion only, and allow two marks per geometric side. After division by $`m`$ the bound on the number of components and the term depending on $`T`$ disappear. The remaining upper bound is $`C\mathop{\mathrm{length}}_g(D)\le C W`$ with an absolute constant. Applying the subsequence argument to any putative violation proves the limsup estimate.

An affirmative answer to Guth’s question supplies $`W\le C'\sqrt{2n}`$. This proves the strongest of the stated discrete estimates and completes the equivalence. In particular a negative answer by this route must withstand arbitrarily fine subdivisions. A difficult order problem on one coarse mesh in isolation would not suffice.
