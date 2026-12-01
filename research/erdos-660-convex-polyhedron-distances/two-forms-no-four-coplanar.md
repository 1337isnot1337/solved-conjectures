# Joint distance labels without four coplanar vertices

**Partial theorem for [Erdős #660](README.md).** Let $P$ be an $n$-vertex convex polyhedron with no four coplanar vertices, and let $H$ be a nonscalar real symmetric matrix. Write $J$ for the number of distinct pairs
```math
\bigl(\lVert p-q\rVert^2,\ (p-q)^{\mathsf T}H(p-q)\bigr),
\qquad p,q\in P,\quad p\ne q.
```
If $H$ has three distinct eigenvalues, then $J\ge\lfloor n/2\rfloor$ for $n\ge5$. If $H$ has a repeated eigenvalue, then $J\ge n/2-O(\sqrt n)$. In particular, a fixed deficit in a polyhedron with no four coplanar vertices forces the full five-dimensional [displacement collision span](displacement-directions.md), even when the vertices do not lie on a sphere.

## A triangle determines the squared normal coordinates of its plane

Suppose $H$ has distinct eigenvalues $\lambda_1,\lambda_2,\lambda_3$. If two ordered noncollinear triangles have the same three joint edge labels, the unique affine map between their planes matching the ordered vertices is a Euclidean isometry. Its linear part $A:E\to E'$ also preserves the restrictions of the quadratic form to the two direction planes. Indeed the two independent edge vectors from the first vertex and their difference determine the bilinear form on the plane by polarization.

For a unit normal $u$ of $E$, the characteristic polynomial of the compression $H_E$ of $H$ to $E$ is, in the eigenbasis of $H$,
```math
\det(tI_E-H_E)=u^{\mathsf T}\mathop{\mathrm{adj}}(tI-H)u
=\sum_{i=1}^3u_i^2\prod_{j\ne i}(t-\lambda_j).
```
The first identity is the cofactor formula in an orthonormal basis ending in $u$. Evaluating the identity at $t=\lambda_i$ recovers $u_i^2$. Hence the common joint labels of a triangle allow at most four unoriented target plane directions. Their normals have the same three squared coordinates, so there are at most eight sign choices before identifying opposite normals.

If $H_E$ has two distinct eigenvalues, there are at most four possible linear maps $A$ for each target plane direction. Each sends the two principal unit eigenvectors in $E$ to the eigenvectors of the same eigenvalues in $E'$, with independent signs. The four maps split into two pairs $`\{A,-A\}`$.

## At most one placement for the two opposite linear maps

With no four coplanar vertices every nonzero directed displacement occurs at most once. Two different edges with the same directed displacement would either share an endpoint and give three collinear vertices, or be opposite sides of a parallelogram with four distinct coplanar vertices.

For a fixed $A$, the directed displacement of the first edge therefore fixes its target endpoints $q_1,q_2$. The translation and the remaining vertex $q_3$ are then determined. If $-A$ were also realized, its first two vertices would be $q_2,q_1$, because they are the unique edge in the opposite direction of the same length. Its third vertex would be $q_1+q_2-q_3$. This is a fourth distinct vertex in the same plane, impossible. At most two maps are realized for each target plane direction, and at most eight ordered triangles have any given joint edge data with nonscalar compression.

The scalar plane directions are at most two. The scalar must equal the middle eigenvalue by intersecting the direction plane with each of the spans of the bottom and top two eigenvectors. Subtracting that eigenvalue times the Euclidean form leaves a rank-two indefinite form, whose zero set is the union of two planes. Each parallel slice of either plane direction contains at most three vertices. Thus these directions account for at most $4n$ ordered triples. All $n(n-1)(n-2)$ ordered triples of distinct vertices are noncollinear, and a scalar compression cannot match a nonscalar compression. There are at most $J^3$ possible data classes, so
```math
8J^3\ge n(n-1)(n-2)-4n.
```
For $n\ge5$ the right-hand side exceeds $8(\lfloor n/2\rfloor-1)^3$, giving the exact floor bound.

The triangle argument allows a more general estimate. Let $b$ be the number of unordered pairs whose displacement occurs on a different unordered pair, up to choosing signs, and let $M$ be the maximum number of vertices in any plane with a scalar direction. Retain only triples whose three edges have unique displacements. At most $6b(n-2)$ ordered triples are lost. For retained triples, the placement argument still works: the two opposite candidate maps would force a repeated displacement on the edge $q_1q_3$, because $q_1+q_2-q_3$ to $q_2$ is the same directed displacement. The total number of scalar triples is at most $2nM^2$ by summing over plane slices. Hence
```math
8J^3\ge n(n-1)(n-2)-6b(n-2)-2nM^2 .
```
In particular the asymptotic coefficient also holds if $b=o(n^2)$ and $M=o(n)$. In the case of a common quadratic invariant this conclusion persists when it fails on $o(n^2)$ edges. Delete the triangles using any of those edges and use only Euclidean length labels for the remaining joint data.

Under a fixed deficit and a common triaxial quadratic invariant, this forces either $b=\Omega_\varepsilon(n^2)$ or $M=\Omega_\varepsilon(n)$. Every repeated displacement is a side displacement of a parallelogram of vertices, so the first alternative asks for a positive fraction of all pairs to lie on such parallelograms. The second alternative concerns just the two scalar directions of the quadratic form.

## Refine the contribution from scalar planes

Continue with distinct eigenvalues. Subtract the middle eigenvalue times the Euclidean form and write the second coordinate of the joint label as $F(v)=\ell_1(v)\ell_2(v)$, with independent real linear forms. Its two scalar directions are $\ker\ell_1$ and $\ker\ell_2$. For any scalar plane containing $m$ vertices, $J\ge m-1$. Indeed, its intraplane lengths give at least $\lfloor m/2\rfloor$ labels with $F=0$ by Altman's theorem. From a vertex outside the plane, $\ell_1$ of the displacement to a target in a plane parallel to $\ker\ell_1$ is a fixed nonzero number. Thus the other factor is fixed by the label. At most two vertices lie on the resulting line in the plane, and at most two targets give $F=0$. The sum of the two disjoint counts is at least $m-1$. The other plane direction is handled by exchanging the factors. [Altman, *Some Theorems on Convex Polygons*, Theorem 3](https://doi.org/10.4153/CMB-1972-060-0).

If $J=O(n)$, each scalar direction has at most one parallel layer of occupancy that is a positive fraction of $n$, in the sense that its second largest layer has $o(n)$ vertices. To prove this, displacements between two fixed parallel layers have fixed nonzero $\ell_1$ value, so the joint label fixes $\ell_2$. The Euclidean squared length then determines the displacement up to at most two choices along the intersection of the two linear level planes. Hence two such layers $A,B$ have $|A-B|\le 2J$. If both have size bounded below by a positive multiple of $n$ on a subsequence, Ruzsa's triangle inequality gives $|A-A|\le |A-B|^2/|B|=O(n)$. This contradicts the [difference-set growth of sets with no three collinear](displacement-directions.md#convex-position-forces-a-large-difference-set).

Suppose $b=o(n^2)$ and $J=O(n)$. Let $M_1,M_2$ be the largest occupancies in the two scalar orientations and let $J_0$ count the joint labels with $F=0$. A triangle has scalar direction exactly when all three edges have $F=0$. For the converse, two independent sides and their difference in the zero set of $F$ force its restriction to vanish on their span by polarization. The number of scalar triples is now at most $M_1^3+M_2^3+o(n^3)$, since the other parallel layers have maximum size $o(n)$ in each orientation. The number of possible ordered nonscalar triangle data is at most $J^3-J_0^3$. Use the eight-placement bound for retained nonscalar triangles and $J_0\ge\max(\lfloor M_1/2\rfloor,\lfloor M_2/2\rfloor)$ to obtain
```math
8J^3\ge n^3-\min(M_1,M_2)^3-o(n^3).
```
Thus the asymptotic $n/2$ bound holds if at most one scalar orientation has a layer with a positive fraction of the vertices. The following count sharpens the bound when both of those layers exist.

Let $`A\subset\{\ell_1=a\}`$ and $`B\subset\{\ell_2=b\}`$ be those two layers, of sizes $m_1,m_2\gg n$. Use $w$ as orthonormal coordinate along the common direction of the two scalar planes. For a cross pair $p\in A,q\in B$, put $y=\ell_2(p)-b$ and $x=a-\ell_1(q)$. Then its $F$ value is $xy$. For fixed $x,y$, its squared Euclidean length is a fixed quadratic expression in $x,y$ plus $(w(p)-w(q))^2$. The latter follows because the common direction is perpendicular to the two coordinate directions defining $\ell_1,\ell_2$.

Let $X,Y$ be the sets of nonzero coordinates $x,y$ present, and $X_2,Y_2$ the coordinates with two preimages. No coordinate has more than two preimages by convex position. Discarding the zero coordinates loses at most four vertices. The elementary bound $|XY|\ge|X|+|Y|-2$ holds for nonzero real sets. For one sign it follows from the strictly increasing chain of sums of logarithms of absolute values. If both signs occur, combine the bounds for the two product signs using the larger sign component of one set when the other has both signs, or both sign components of that set if the other has one sign.

If both $X_2,Y_2$ are nonempty, every product in $X_2Y_2$ contributes at least two joint labels. Two different values of $w$ on both sides cannot yield just one squared difference across the four possibilities. If only $X_2$ is nonempty, for each $x\in X_2$ at most two $y$ values fail to give two joint labels. Failure requires the corresponding singleton from $A$ to have $w$ equal to the midpoint of the two $w$ coordinates for $x$, and at most two vertices of $A$ lie on that line in its plane. Choose one $y$ with at most $2|X_2|/|Y|=O(1)$ failures. The good $x$ then give different products, each contributing an additional label. The same argument applies with $X,Y$ exchanged. In all cases the number of nonzero cross labels is at least $|X|+|Y|+|X_2|+|Y_2|-O(1)=m_1+m_2-O(1)$.

Taking the largest two scalar layers and adding their zero labels gives $J\ge M_1+M_2+\max(M_1,M_2)/2-O(1)$ when both layers have sizes bounded below by positive multiples of $n$. In particular $\min(M_1,M_2)\le (2/5)J+O(1)$. Together with the triangle bound this proves $J\ge\bigl((8+8/125)^{-1/3}-o(1)\bigr)n$ under $b=o(n^2)$, including sequences with two large scalar layers. If the smaller layer is $o(n)$, the preceding $n/2-o(n)$ bound applies.

## Count triangles with exactly two zero edges separately

In fact large scalar layers impose no restriction on the asymptotic coefficient when repeated displacements with $F\ne0$ are sparse. Let $b_F$ count the unordered pairs with $F\ne0$ whose displacement is repeated up to sign. For sequences with $J=O(n)$,
```math
8J^3\ge n^3-6b_F n+3\max(M_1,M_2)^3-\min(M_1,M_2)^3-o(n^3).
```
Thus $b_F=o(n^2)$ implies $J\ge n/2-o(n)$. Conversely, a fixed deficit with a common triaxial invariant requires $\Omega_\varepsilon(n^2)$ repeated-displacement edges outside the zero set of $F$.

For both orientations all but the largest parallel layer have occupancy $o(n)$. Hence there are $o(n^2)$ zero edges outside the two largest layers. A triangle with exactly two zero edges must use a different scalar orientation for each zero edge. Otherwise the two edges would share a layer and their third edge would also have $F=0$. If both zero edges lie in the two largest layers, their common vertex lies on the intersection line of those planes, which contains at most two vertices. This accounts for $O(n^2)$ ordered triples. The triangles using a zero edge outside the two largest layers account for $o(n^3)$ more. In total only $o(n^3)$ triangles have exactly two zero edges.

Now retain triangles with at most one zero edge, deleting any triangle with a repeated displacement on a nonzero edge. This last operation costs at most $6b_F(n-2)$ ordered triples. The eight-placement argument still works for the surviving triangles. Choose a nonzero edge specified by the ordered data as the first edge in the placement argument. Its displacement is unique. If both opposite maps were realized, the resulting parallelogram would repeat the displacements of both other triangle edges, at least one of which has $F\ne0$. This contradicts retention of the triangle.

The retained data are among the $J^3-J_0^3-3J_0^2(J-J_0)$ choices with at most one zero entry. There were at most $M_1^3+M_2^3+o(n^3)$ scalar triangles and only $o(n^3)$ with exactly two zeros. Therefore
```math
8J^3\ge n^3-6b_F n-M_1^3-M_2^3+8J_0^3+24J_0^2(J-J_0)-o(n^3).
```
Put $`M_*=\max(M_1,M_2)`$. The largest plane gives $`J_0\ge\lfloor M_*/2\rfloor`$, and an outside pin gives $`J-J_0\ge\lceil(M_*-2)/2\rceil`$ by the disjoint cross-label argument. Thus the two positive terms are at least $`4M_*^3-O(n^2)`$ together, proving the first displayed inequality of this section.

There is a sharper way to express what remains when displacements repeat. On the ordered triangles with at most one zero edge, identify two triangles if their vertices differ by a common translation, possibly after central inversion. If $\Delta$ is the number of triangles minus the number of these classes, then
```math
8J^3\ge n^3-\Delta+3\max(M_1,M_2)^3-\min(M_1,M_2)^3-o(n^3).
```
Indeed, for any common joint data there are at most four target orientations and at most two linear maps up to an overall sign in each. Different placements of either opposite map belong to the same class. This recovers the eight-class bound without requiring unique displacements. Counting the classes and paying for scalar triangles as above gives the inequality. The preceding repeated-edge estimate follows also by retaining only triangles whose nonzero edges have unique displacements, which duplicates no class.

In particular a fixed deficit requires $\Delta=\Omega_\varepsilon(n^3)$. Let $`r_-(t)=|\{p\in P:p+t\in P\}|`$ and $`r_+(t)=|\{p\in P:t-p\in P\}|`$. The excess $\Delta$ is bounded by the number of nonidentity pairs of equivalent triangles, at most $\sum_{t\ne0}r_-(t)^3+\sum_t r_+(t)^3$. Since the first moments of these two representation functions over their full supports are each $n^2$, some nonzero translation or some central inversion must match $\Omega_\varepsilon(\sqrt n)$ vertices. The requirement on $\Delta$ concerns nonscalar triangles with at most one zero edge, and can be stronger than the existence of one such transformation.

## Concyclic subsets in scalar planes

If $J\le n/2$, a circle in a scalar plane contains only $O(\sqrt n)$ vertices, even for polyhedra whose vertices do not lie on a sphere. The plane containing the circle has at most $J+1$ vertices by the layer bound, leaving $\gg n$ targets outside it. Take the circle to be $(r\cos\theta,r\sin\theta,0)$ and use coordinates in which $F(x,y,z)=z(x+\beta z)$ up to a nonzero scalar. Let $h$ be the number of vertices on the circle. For an outside target $q=(x,y,z)$ with $\delta=-z\ne0$, the joint pair as the circle point varies is
```math
\begin{split}
X&=r^2+x^2+y^2+\delta^2-2r(x\cos\theta+y\sin\theta),
\\ Y&=\delta(-x+\beta\delta)+r\delta\cos\theta.
\end{split}
```
If $y\ne0$, this is a nondegenerate ellipse. Its interval of $Y$-values determines $|\delta|$ and then $x$ for each sign of $\delta$. The center of its interval of $X$-values fixes $y^2$. Thus at most four targets give the same ellipse.

For $y=0$, the curve is supported on a line with slope $-2k$ for $X$ as a function of $Y$, where $k=x/\delta$. Its intercept is $r^2+\delta^2(1-k^2+2\beta k)$. If the coefficient of $\delta^2$ is nonzero, the line fixes $\delta^2$ and accounts for at most two targets. If it vanishes, all those targets lie on the same spatial line $y=0$, $x=k\delta$, again at most two. Therefore the outside targets supply $\gg n$ distinct plane curves, each containing at least $h/2$ joint labels. Distinct curves intersect in at most four points. The [ellipse incidence count](spherical-two-quadratic-forms.md#circles-in-the-two-exceptional-orientations) now gives $h^2=O(J)=O(n)$.

## Repeated eigenvalue and thin layers

Subtracting a suitable scalar form from $H$ and rescaling makes the second coordinate of each joint label the square of the height difference along an eigenaxis. Let $m_i$ denote the occupancies of the planes perpendicular to this axis, and put $S=\sum_i\binom{m_i}{3}$. For every $1\le k\le n$,
```math
J\ge\frac12(n-k-2S/k).
```
To prove this, use the $k$ lowest vertices as candidate pins. For each candidate $p$ look only at vertices at or above its height, excluding $p$. There are at least $n-k$ of them. A common label determines height because the displacement is nonnegative in the vertical coordinate. Discard the excess above two targets for each label. A group of $r$ targets accounts for at most $\binom r3$ units of excess. Any triple from one plane can give equal distances at at most two candidate pins: its points are noncollinear, so the pin must project to their circumcenter and lies on a line perpendicular to the plane. At most two vertices lie on such a line. The sum of the excess over the candidate pins is therefore at most $2S$. Some pin has excess at most $2S/k$, proving the inequality.

With no four coplanar vertices, $S\le n/3$, so $k$ of order $\sqrt n$ gives the stated bound. For a general convex vertex set with maximum layer occupancy $m$, the bound gives the asymptotic coefficient whenever $m=o(\sqrt n)$, since $S=O(nm^2)$. These arguments leave arbitrary large coplanar layers and the case without a second quadratic form open.
