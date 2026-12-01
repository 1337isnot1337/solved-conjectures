# Translated overlaps with two quadratic forms

This is a reduction for [Erdős #660](README.md). Let $P$ be a set of $n$ points in convex position in $\mathbb R^3$. Let $H$ be a real symmetric matrix with three distinct eigenvalues, and put
```math
\mathcal Q(w)=(\lVert w\rVert^2,w^{\mathsf T}Hw).
```
Write $J$ for the number of values of $\mathcal Q$ on nonzero displacements in $P-P$. For any nonzero shift $v$, let $`S_v=\{p\in P:p+v\in P\}`$ and write $k_v=|S_v|$. Then
```math
k_v=
\begin{cases}
O\bigl(\sqrt J+J^{8/9}n^{-1/3}+J^{4/3}/n+1\bigr),&v\text{ is not an eigenvector of }H,
\\ O(J^{3/4}),&v\text{ is an eigenvector of }H .
\end{cases}
```
The constants are absolute. In particular, a fixed-deficit configuration with a common triaxial quadratic form has $O(n^{5/9})$ matches for every noneigenaxis translation. The eigenaxis translations together contribute $O(n^{5/2})$ to the sum of cubes of translation occupancies.

## Projection of an overlap and bounds on its scalar slices

Orthogonal projection along $v$ maps $S_v$ injectively onto a planar set in convex position. Indeed, points of $S_v$ on the same projection fibre would give at least three collinear vertices of $P$. If the projection of $p\in S_v$ were a convex combination of projections of other points $p_i\in S_v$, the same convex combination of the $p_i$ and of the $p_i+v$ would give a segment of length $\lVert v\rVert$ on the fibre over $p$. The segment from $p$ to $p+v$ already has that length. Both must be the same segment. Otherwise one of $p,p+v$ is interior to the convex hull on that fibre. The endpoints of the convex combinations would then contradict extremality of $p,p+v$.

In a planar convex-position set a prescribed nonzero directed displacement occurs at most twice. Apply the same projection argument in its direction. The projections of matched points must be in convex position on a line, where there are at most two. It follows that nonzero differences within $S_v$ also have multiplicity at most two.

Write $F(w)=w^{\mathsf T}(H-\lambda_2 I)w$ for the shift of the quadratic form by the middle eigenvalue. Its two scalar plane directions are the two linear factors of its zero set, as in the [triangle reduction](two-forms-no-four-coplanar.md#a-triangle-determines-the-squared-normal-coordinates-of-its-plane). Every parallel slice in either scalar direction contains $O(\sqrt J)$ points of $S_v$. If $v$ is parallel to the slice, the planar translate bound gives at most two. Otherwise the slice and its translate are distinct parallel planes. A joint label of a displacement from the original slice to its translate fixes one nonzero factor of $F$ by the plane heights, and then fixes the other factor. Along the line defined by those two linear coordinates, the Euclidean squared length allows at most two vectors. If the slice contains $m$ matches, the cross differences include $v$ plus the differences of those $m$ points, giving $\Omega(m^2)$ vectors by planar convexity. Thus $m=O(\sqrt J)$.

## Incidences between an original and a shifted label

Assume $v$ is not an eigenvector. Call a label $(s,t)$ ordinary if $s\gt0$ and $t/s$ is different from all three eigenvalues of $H$. We show there are $O(J^{4/3})$ distinct vectors $w$ for which both $\mathcal Q(w)$ and $\mathcal Q(w+v)$ are ordinary labels in the palette. The count concerns real vectors, but we use complex algebraic curves to bound intersections.

The two independent dot products $2v\cdot w,2Hv\cdot w$ form a rank-two linear map $L$. For fixed $\mathcal Q(w)=\ell=(s,t)$,
```math
\mathcal Q(w+v)=\ell+\mathcal Q(v)+L(w).
```
In orthonormal coordinates $(x,y,z)$ with $x$ along $v$ and $y$ along the component of $Hv$ perpendicular to $v$, the map $L$ is invertible as a function of $(x,y)$ and ignores $z$. Write $\lambda$ for the $zz$ entry of $H$, $\gamma$ for the $yz$ entry, and $G(x,y)$ for its $xy$ restriction minus $\lambda(x^2+y^2)$. The $xz$ entry vanishes by the choice of axes. The two original label equations become
```math
z^2=s-x^2-y^2,\qquad t-\lambda s-G(x,y)=2\gamma yz .
```
If $\gamma=0$, the projected locus is the conic $G=t-\lambda s$. The $z$ axis is then an eigenaxis, so $G$ is nonsingular and the right-hand side is nonzero for ordinary labels. If $\gamma\ne0$, the projected locus is the quartic
```math
(t-\lambda s-G(x,y))^2-4\gamma^2y^2(s-x^2-y^2)=0.
```
Both equations describe the complex projection exactly. In the quartic case solve for $z$ when $y\ne0$. When $y=0$, the quartic forces $t-\lambda s=G(x,0)$ and a square root of $s-x^2$ supplies $z$. The conic case also follows by taking a square root.

For an ordinary label, the intersection of the two original quadrics is irreducible over $\mathbb C$. In an eigenbasis their equations express the squares of two coordinates as affine functions of the square of the third. As functions of that square, the three squares have distinct simple roots and nonzero leading coefficients. A common root or a root at zero would give a displacement supported on only one eigenaxis and force $t/s$ to equal an eigenvalue. Thus they are independent square classes in the rational function field of the third square. The coordinate ring is free over the polynomial ring in that square, with basis the products of distinct coordinate variables, so it embeds in the resulting multiquadratic field. This proves irreducibility. In the quartic case eliminating $z$ on $y\ne0$ therefore gives an irreducible equation after localization. There is no factor $y$. Such a factor would require $G(x,0)=0$ identically and $t-\lambda s=0$. Then the restriction of $H$ to the $xz$ plane would be scalar, forcing $\lambda=\lambda_2$ and contradicting ordinariness.

The resulting irreducible curves for the shifted labels, as $\ell$ varies, are all distinct. In the common coordinates obtained by applying the inverse of $L$ on the $xy$ plane to the shifted label, the equation of the curve is the preceding polynomial translated by $L^{-1}(\ell+\mathcal Q(v))$. Before this translation each polynomial is even and has the same leading homogeneous term. In the conic case the leading quadratic is nonsingular. In the quartic case the leading term is
```math
G(x,y)^2+4\gamma^2 y^2(x^2+y^2).
```
It is not constant in any nonzero real direction. If it were, homogeneity would make it a multiple of the fourth power of a linear function. Since it is positive when $y\ne0$, that function would have to be proportional to $y$. This forces $G(x,0)=0$, in which case the coefficient of $x^2y^2$ is strictly positive, a contradiction. Comparing the term of degree one below the leading degree therefore recovers the center of the translation. Distinct labels have different centers and cannot give the same curve.

Any two such curves meet in at most 16 points by Bézout. Any two ordinary output labels also lie on at most 16 of the curves. Indeed, the input labels incident to a fixed output label are on its corresponding curve for the shift $-v$, by putting $u=w+v$ in the equations. The exact complex projection statement justifies this even if an incidence was obtained at a point that does not lift to a real vector. Thus the curves have two degrees of freedom on the ordinary output labels. The Pach–Sharir bound gives $O(J^{4/3})$ incidences. Each allows at most two real vectors $w$, because $L(w)$ fixes $x,y$ and the Euclidean norm fixes $z^2$. [Pach and Sharir, *On the Number of Incidences Between Points and Curves*](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-the-number-of-incidences-between-points-and-curves/D82C6E430EE5402A3FE18C724A0C14B1).

## Use the whole vertex set as the other side of the incidence count

Project $P$ along $v$ and choose one representative $q$ per projected point. There are at least $n/2$ such representatives by convex position. For each $q$, consider differences $w=p-q$ with $p\in S_v$. Both $w$ and $w+v$ are displacements in $P-P$. The exceptions to ordinariness remove only $O(\sqrt J+1)$ targets $p$ for each $q$. At an extreme eigenvalue, the displacement is along an eigenaxis, so at most two vertices occur on each of the finitely many lines through $q$ or $q-v$. At the middle eigenvalue, $p$ must be in a fixed scalar slice through $q$ or $q-v$, whose intersection with $S_v$ has size $O(\sqrt J)$. There are at most two zero vectors to exclude.

The planar projection of $S_v$ lies on the boundary of a compact strictly convex body $K$. For example, intersect one closed disk per projected vertex, tangent at that vertex to an outward supporting line and large enough to contain all the other vertices in its interior. The intersection is strictly convex since open segments of each disk lie in its interior. Any two distinct translates of $\partial K$ meet at at most two points. In a fixed translation direction, their intersection corresponds to chords of $K$ of the specified length. The chord length is strictly concave as a function of the transverse position by strict convexity, so a positive level occurs at most twice. Likewise two distinct points lie on at most two translates, since their difference fixes the chord vector on the original boundary.

For each representative $q$, its ordinary projected differences with $S_v$ give at least $k_v-O(\sqrt J+1)$ points on the corresponding translate of $\partial K$. All these projected differences range over a set of size $O(J^{4/3})$ by the preceding section. Apply the planar incidence bound to these points and the at least $n/2$ translates, splitting each convex boundary into two monotone arcs if needed. It gives
```math
nk_v\le O\bigl(n\sqrt J+(J^{4/3})^{2/3}n^{2/3}+J^{4/3}+n\bigr).
```
This is the noneigenaxis estimate.

## Eigenaxis shifts

Let $v$ be on an eigenaxis of eigenvalue $\lambda$. For $\mathcal Q(w)=(s,t)$ the scalar $g=t-\lambda s$ is unchanged when replacing $w$ by $w+v$. Group the palette by $g$, and let $m_g$ be the number of joint labels in each group. A pair of labels in one group fixes the axial coordinate of $w$ by subtracting the squared lengths. It then fixes the two squared perpendicular coordinates by solving a linear system using the distinct remaining eigenvalues. Thus for each group there are $O(m_g^2)$ vectors $w$, and as many ordered pairs of points of $S_v$ up to a constant by the projected displacement bound.

For the projected convex-position set of size $k_v$, the group condition is one nonsingular planar quadratic form of the displacement equal to $g$. For $g\ne0$, this is an incidence problem with translates of one irreducible conic. Two curves meet at most four times. Two distinct points lie on at most two translates because subtracting the equations gives a nontrivial line in the center coordinates. For $g=0$ the set of displacements is at most a union of two lines, giving $O(k_v)$ pairs by convex position. Thus each group also contributes $O(k_v^{4/3})$ ordered pairs. Summing the bound $O(\min(m_g^2,k_v^{4/3}))=O(m_g k_v^{2/3})$ gives $k_v(k_v-1)=O(Jk_v^{2/3})$. It follows that $k_v=O(J^{3/4})$.

Along any eigenaxis direction each vertex has at most one other vertex on its line in that direction. Therefore the sum of $k_v$ over all nonzero eigenaxis shifts is $O(n)$. Their cube sum is consequently $O(nJ^{3/2})$. For noneigenaxis shifts with $J=O(n)$ the general estimate gives $k_v=O(n^{5/9})$. This individual bound does not yet control their cube sum at the subcubic scale needed by the [triangle excess reduction](two-forms-no-four-coplanar.md#count-triangles-with-exactly-two-zero-edges-separately).
