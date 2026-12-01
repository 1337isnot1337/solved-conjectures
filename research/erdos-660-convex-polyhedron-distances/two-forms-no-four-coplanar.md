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

## Repeated eigenvalue and thin layers

Subtracting a suitable scalar form from $H$ and rescaling makes the second coordinate of each joint label the square of the height difference along an eigenaxis. Let $m_i$ denote the occupancies of the planes perpendicular to this axis, and put $S=\sum_i\binom{m_i}{3}$. For every $1\le k\le n$,
```math
J\ge\frac12(n-k-2S/k).
```
To prove this, use the $k$ lowest vertices as candidate pins. For each candidate $p$ look only at vertices at or above its height, excluding $p$. There are at least $n-k$ of them. A common label determines height because the displacement is nonnegative in the vertical coordinate. Discard the excess above two targets for each label. A group of $r$ targets accounts for at most $\binom r3$ units of excess. Any triple from one plane can give equal distances at at most two candidate pins: its points are noncollinear, so the pin must project to their circumcenter and lies on a line perpendicular to the plane. At most two vertices lie on such a line. The sum of the excess over the candidate pins is therefore at most $2S$. Some pin has excess at most $2S/k$, proving the inequality.

With no four coplanar vertices, $S\le n/3$, so $k$ of order $\sqrt n$ gives the stated bound. For a general convex vertex set with maximum layer occupancy $m$, the bound gives the asymptotic coefficient whenever $m=o(\sqrt n)$, since $S=O(nm^2)$. These arguments leave arbitrary large coplanar layers and the case without a second quadratic form open.
