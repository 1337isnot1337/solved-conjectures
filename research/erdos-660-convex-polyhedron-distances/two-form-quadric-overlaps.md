# The two-form bound on strictly convex quadric surfaces

This is a partial result for [Erdős #660](README.md). Let $P$ be the vertices of a convex polyhedron in $\mathbb R^3$ and let $H$ be a real symmetric matrix with three distinct eigenvalues. Let $J$ count joint displacement labels $(\lVert p-q\rVert^2,(p-q)^{\mathsf T}H(p-q))$ for $p\ne q$ in $P$.

- If $P$ lies on an elliptic paraboloid or on one sheet of an elliptic two-sheeted hyperboloid, then $J\ge n/2-O(n/(\log n)^2)$.
- If $P$ lies on an ellipsoid with center $c$, and $s=|P\cap(2c-P)|$, then
```math
J\ge\frac12(n^3-s^3/2)^{1/3}-O(n/(\log n)^2).
```
In particular the ellipsoid gives the asymptotic $n/2$ coefficient when $s=o(n)$.

The ordinary distances inherit these conclusions when they preserve the second form, so that $J$ is exactly the ordinary distance count. The ellipsoid result here does not assume that its defining form is fixed by the Euclidean labels.

## Reduce to the third moments of translations and inversions

A plane intersects any of the stated quadrics in a conic or in at most one point, with no real line contained. A noncircular conic containing $m$ of the vertices gives $\Omega(m^{4/3})$ Euclidean distances by Pach–de Zeeuw, applied in its plane. If any circular section has more than a sufficiently large constant times $n/\log n$ points, the [large-circle result](large-circle.md#apply-the-rank-bound-to-a-circle-with-arbitrary-angles) already gives $J\ge n/2-O(n/(\log n)^2)$. Otherwise, under $J\le n/2$, every plane contains at most $M=O(n/\log n)$ of the vertices. The case $J\ge n/2$ is immediate. [Pach and de Zeeuw, *Distinct distances on algebraic curves in the plane*](https://arxiv.org/abs/1308.0177).

For each ordered noncollinear triangle, retain its three joint edge labels. Among triangles whose plane does not have scalar restriction of $H$, there are at most eight translation and central-inversion classes for each datum, by the [triangle placement count](two-forms-no-four-coplanar.md#count-triangles-with-exactly-two-zero-edges-separately). This class bound works for all nonscalar triangles, including ones with two zero edges. There are at most $2nM^2$ scalar triangles, since the scalar plane directions are exactly two and each direction has disjoint parallel slices. The total number of ordered triangles is $n(n-1)(n-2)$.

Write $`r_-(t)=|\{p\in P:p-t\in P\}|`$ and $`r_+(t)=|\{p\in P:t-p\in P\}|`$. For each representation function, the first moment over all $t$ is $n^2$. The number of ordered pairs of triangles related by a nonzero translation is bounded by $\sum_{t\ne0}r_-(t)^3$. The analogous bound for central inversions is $\sum_t r_+(t)^3$. On a centered ellipsoid we first discard one representative from every pair of triangles related by inversion about the center. This loses at most $s^3/2$ triangles. The remaining excess of triangles over classes is bounded by the same cube sums, omitting the central parameter in the sum for $r_+$. On one sheet of a centered two-sheeted hyperboloid the central parameter has zero matches.

## Centered quadrics

To estimate the moments, use any affine normalization of the defining quadric. Translation and inversion counts are unchanged under this normalization, up to relabeling the parameters. All actual plane-section occupancies remain bounded by $M$.

For ellipsoids take the normalized quadric to be the unit sphere. For a two-sheeted hyperboloid use $z^2-x^2-y^2=1$ and retain the upper sheet. Write either equation as $Q(x)=1$ for a nonsingular quadratic form, with associated bilinear form $B$. If $p\in P$ contributes to $r_-(t)$ or $r_+(t)$ then
```math
2B(t,p)=Q(t),
```
by expanding $Q(p-t)=1$ or $Q(t-p)=1$. For every represented nonzero $t$, $Q(t)\ne0$. This is immediate on the sphere. On the hyperboloid, a nonzero null vector can be written as $(a,0,\pm a)$ after rotating horizontal coordinates. Orthogonality to it would force $p_z=\pm p_x$, yielding $Q(p)=-p_y^2\le0$. Thus distinct represented nonzero $t$ give different plane sections. Equality of the planes forces proportionality of their normals, and the nonzero quadratic right-hand sides force the proportionality factor to be one.

Stereographic projection on the sphere sends these plane sections to circles, with the pole chosen outside the finitely many relevant sections. On the upper hyperboloid use $(u,v)=(x/(z+1),y/(z+1))$. The inverse is
```math
(x,y,z)=\frac{(2u,2v,1+u^2+v^2)}{1-u^2-v^2}.
```
A plane equation transforms to a circle or line equation, and the map on their four coefficients is invertible. Hence distinct relevant sections correspond to distinct planar circles or lines. Singleton sections do not contribute to the rich count.

For either representation function with $t\ne0$, the number of parameters with at least $k$ matches, for all sufficiently large $k$, is therefore
```math
O\!\left(n^2/k^3+n^3/k^{11/2}+n/k\right).
```
This follows from the planar circle bound of Janzer–Janzer–Methuku–Tardos, with the line term from Szemerédi–Trotter if needed. Below $K=\lceil n^{1/4}\rceil$, the cube sum is at most $K^2n^2$ by the first moment. On dyadic levels $[k,2k)$ above $K$, summing cubes costs $O(n^2\log n+n^3/K^{5/2}+nM^2)$. Thus both noncentral moment sums are $O(n^3/(\log n)^2)$. [Janzer–Janzer–Methuku–Tardos, Corollary 1.12](https://arxiv.org/abs/2411.07188), [Szemerédi and Trotter, *Extremal problems in discrete geometry*](https://doi.org/10.1007/BF02579194).

## Elliptic paraboloids

Normalize the paraboloid to $z=|x|^2$ with $x\in\mathbb R^2$. The projected points are all distinct. For $r_+(t)$ with $t=(u,b)$, the matched planar points satisfy
```math
|x|^2+|u-x|^2=b.
```
This is a circle centered at $u/2$, with radius determined by $b$. Hence distinct rich parameters give distinct circles. The same incidence argument as above bounds the entire inversion cube sum by $O(n^3/(\log n)^2)$.

For a nonzero translation $t=(u,b)$ with any matches, $u\ne0$ and its source points project to the line $2u\cdot x=b+|u|^2$. Its target points project to the parallel line translated by $-u$. The ordered pair of these parallel distinct lines determines $t$, since $u$ is normal to the two lines and their offset fixes $u$. The lifted source line is a parabola in a vertical plane. Thus if $h$ vertices project to any one line, their physical points belong to a noncircular conic and $h=O(n^{3/4})$. The number of $k$-rich lines in the projection is $O(n^2/k^3+n/k)$. A parallel family contains at most $n/k$ such lines, so the number of translations with at least $k$ matches is
```math
O(n^3/k^4+n^2/k^2).
```
Below $K=\lceil n^{1/3}\rceil$ the cube sum is at most $K^2n^2$. Above $K$, dyadic summation up to $O(n^{3/4})$ gives $O(n^3/K+n^{11/4})$. The nonzero translation cube sum is therefore $O(n^{11/4})$.

## Conclusion

The nonscalar joint data give at most $8J^3$ classes. Subtracting the translation and inversion excess from the number of nonscalar triangles yields
```math
8J^3\ge n^3-s^3/2-O(n^3/(\log n)^2),
```
where $s=0$ on the paraboloid and on a single hyperboloid sheet. This proves the stated bounds. The central term for the ellipsoid is the remaining obstruction in this counting argument. The earlier [sphere result](spherical-two-quadratic-forms.md) already treats spheres without that term. The full convex-polyhedron conjecture remains open.
