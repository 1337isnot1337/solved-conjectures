# Joint squared distances for two quadratic forms on a sphere

**Partial theorem for [Erdős #660](README.md).** Let $P$ be a set of $n$ points on a sphere in $\mathbb R^3$. For any real symmetric matrix $H$ independent of the identity, let $J(P,H)$ be the number of distinct ordered pairs
```math
\bigl(\lVert p-q\rVert^2,\ (p-q)^{\mathsf T}H(p-q)\bigr),
\qquad p,q\in P,\quad p\ne q .
```
Then $J(P,H)\ge n/2-O(n/\log n)$, with an absolute constant, even when $H$ varies with $P$. In particular a cospherical sequence whose Euclidean length labels preserve any additional quadratic form satisfies the conjectured asymptotic coefficient. This covers all spherical cases where the span of equal-length displacement matrix differences [has dimension at most four](displacement-directions.md). The proof uses no antipodal symmetry.

By translation and scaling take the sphere to be the unit sphere centered at the origin. If $H$ has a repeated eigenvalue, the second coordinate of the label after subtracting a scalar multiple of the first fixes the absolute height difference along the remaining eigenaxis. The [lowest nonpole pin argument](displacement-directions.md#some-configurations-with-one-additional-quadratic-invariant) gives $J\ge\lceil(n-2)/2\rceil$. Below, $H$ has three distinct eigenvalues. Write $M$ for the maximum occupancy of a circle. If $J\ge n/2$, the theorem already holds. In the case $J<n/2$, the number of distinct Euclidean distances is at most $J$. The [large-circle estimate](large-circle.md#apply-the-rank-bound-to-a-circle-with-arbitrary-angles) gives the stated conclusion if $M$ exceeds a sufficiently large constant times $n/\log n$. We can therefore assume $M=O(n/\log n)$.

## Circles in the two exceptional orientations

Call a plane orientation $E$ scalar if the restriction of $v^{\mathsf T}Hv$ to $E$ is a scalar multiple of $\lVert v\rVert^2$. That scalar has to be the middle eigenvalue $\lambda_2$. Indeed, intersect $E$ with the span of the bottom two eigenvectors and with the span of the top two, and use the Rayleigh quotient on each intersection. The quadratic form
```math
F(v)=v^{\mathsf T}(H-\lambda_2 I)v
```
has rank two with opposite nonzero signs. It factors into independent linear forms, so there are exactly two scalar plane orientations, the kernels of the factors. Replacing the original second coordinate of each joint label by $F$ leaves $J$ unchanged.

Every circle with a scalar plane orientation contains $O(\sqrt n)$ points of $P$. Fix such a circle with $h$ points of $P$ and take its plane to be $z=t$ in orthonormal coordinates, with the $x$ direction chosen along the projection of the other factor. Up to a nonzero constant, $F(x,y,z)=z(x+\beta z)$ for some real $\beta$. The circle is parametrized by $p=(r\cos\theta,r\sin\theta,t)$, with $r=\sqrt{1-t^2}\gt0$. For a target $q=(x,y,z)$ and $\delta=t-z$, the pair of labels as $p$ varies over the circle is
```math
\begin{split}
X&=2-2tz-2r(x\cos\theta+y\sin\theta),
\\ Y&=\delta(-x+\beta\delta)+r\delta\cos\theta.
\end{split}
```
If $\delta y\ne0$, this is a nondegenerate ellipse in the $(X,Y)$-plane, with distinct points for distinct parameters modulo $2\pi$. At most $2M+2$ targets are excluded by $z=t$ or $y=0$. An ellipse determines the center and width of its interval of $Y$-values, which give $\delta(-x+\beta\delta)$ and $r|\delta|$. Thus it comes from at most four targets. There are at most two choices for $\delta$, then $x,z$ are fixed and $y$ has at most two signs on the sphere.

Choose one target from each of the resulting $s\gg n$ distinct ellipses. Each contributes $h$ distinct points from the joint label set. Two distinct ellipses intersect at at most four points by the conic intersection bound. If $m_j$ counts ellipse incidences of joint label $j$, Cauchy–Schwarz gives
```math
(sh)^2/J\le\sum_j m_j^2\le sh+4s(s-1).
```
As $s\gg n$ and $J\lt n/2$, this gives $h=O(\sqrt n)$.

## Count congruent ordered triples by rotations

Let $T$ count ordered, linearly independent triples of points of $P$. There are $O(n^2)$ choices with a repeated or antipodal first pair. Every other first pair spans a plane through the origin, with at most $M$ choices for the third point that make the triple dependent. Hence $T=n^3-O(n^2(M+1))$.

Give each such triple the three ordered joint edge labels and the sign of its determinant. There are at most $2J^3$ possible data. Two triples with the same data have the same spherical Gram matrix and orientation, so a unique $g\in\mathrm{SO}(3)$ maps one to the other. Let $T_g$ count the triples mapped by $g$ to another triple with the same data. Cauchy–Schwarz shows
```math
\frac{T^2}{2J^3}\le\sum_g T_g .
```
The four rotations commuting with $H$, the diagonal sign matrices of determinant $1$ in its eigenbasis, contribute at most $4n^3$. We bound all other rotations with $T_g\gt0$.

For any triple counted at $g$, the quadratic form with matrix $B=H-g^{\mathsf T}Hg$ vanishes on its three edge vectors. The three points are affinely noncollinear. Polarization shows that the form vanishes on their two-dimensional direction plane. The block on that plane is zero, and $B$ is symmetric of trace zero, so $\det B=0$.

In the eigenbasis of $H$, represent $g$ by a nonzero real quaternion $(q_0,q_1,q_2,q_3)$ up to scale. Then
```math
\det(H-g^{\mathsf T}Hg)=0
\quad\Longleftrightarrow\quad q_0q_1q_2q_3=0.
```
For the proof, expand the determinant of the difference. The determinant terms cancel and the remaining terms are
```math
\mathop{\mathrm{tr}}\!\bigl(Hg^{\mathsf T}\mathop{\mathrm{adj}}(H)g\bigr)
-\mathop{\mathrm{tr}}\!\bigl(\mathop{\mathrm{adj}}(H)g^{\mathsf T}Hg\bigr).
```
The entries of $g$ are quadratic in the quaternion coordinates divided by $\lVert q\rVert^2$. Multiplying by $\lVert q\rVert^4$ gives a homogeneous quartic. It vanishes on $q_0=0$, where $g$ is a half-turn and conjugation by $g$ sends $B$ to $-B$. Left multiplication by any half-turn about an eigenaxis leaves $g^{\mathsf T}Hg$ unchanged and takes its corresponding coordinate hyperplane $q_i=0$ to the real-coordinate hyperplane. The quartic is therefore divisible by all four coordinates. It is nonzero, as a cyclic permutation of the three eigenvectors gives a diagonal $B$ with no zero entry. This proves the equivalence.

Consequently each noncommuting $g$ with $T_g\gt0$ has the form $g=C(2ee^{\mathsf T}-I)$ for one of the four commuting rotations $C$ and a unit direction $e$. Fix $C$ and put $P'=-C^{-1}P$. With $\rho_e=I-2ee^{\mathsf T}$ the reflection in $e^\perp$, the condition $gp\in P$ becomes $\rho_e p\in P'$. Write $b=He-(e^{\mathsf T}He)e$, which is nonzero for a noncommuting $g$. Then
```math
v^{\mathsf T}Hv-(\rho_e v)^{\mathsf T}H(\rho_e v)=4(e\cdot v)(b\cdot v).
```
The direction plane of any contributing triple is either $e^\perp$ or $b^\perp$, since the product vanishes identically on that plane. Thus the triple lies on a circle parallel to one of those planes. In all bounds below count the overlap for each reflection and circle separately. A reflection may contribute qualifying triples on more than one circle.

## Bound the noncommuting rotations

For use in both cases, the number of circles containing at least $k$ vertices of $P$, for $k$ above an absolute constant, is
```math
O\!\left(n^2/k^3+n^3/k^{11/2}+n/k\right).
```
Every such circle lies on the sphere. Project stereographically from a point outside the finitely many circles, then apply the point-circle incidence bound and use that each selected circle has at least $k$ incidences. It follows that summing the third power of occupancy over any such circle family above threshold $K$ costs
```math
O(n^2\log n+n^3/K^{5/2}+nM^2).
```
Here the sum is over dyadic occupancy ranges from $K$ to $M$. [Janzer–Janzer–Methuku–Tardos, Corollary 1.12](https://arxiv.org/abs/2411.07188).

For a circle parallel to $e^\perp$, a contributing triple has $e\cdot p=a$ for each point $p$ of the triple. If $a=0$, it is linearly dependent and was excluded. Otherwise $\rho_e p=p-2ae$ on the circle. The nonzero vector $v=2ae$ determines both the reflection and the circle plane. Write $`r(v)=|\{p\in P:p-v\in P'\}|`$. Each term with $r(v)\ge k$ gives a distinct circle with at least $k$ points of $P$, because $v\cdot p=\lVert v\rVert^2/2$ and the resulting plane determines $v$. The terms with $r(v)\lt K$ contribute at most $K^2\sum_v r(v)\le K^2 n^2$ to the sum of cubes. Using the previous dyadic bound for the remaining terms and taking $K=n^{1/10}$ gives $O(n^3/(\log n)^2)$ ordered triples of this first type.

Next consider a circle parallel to $E=b^\perp$. The direction $e$ lies in $E$ and is an eigenvector of the compression of $H$ to $E$, because $He$ is a multiple of $e$ plus $b$. If $E$ is not scalar, it admits at most two projective choices of $e$. Any reflection-circle pair that contributes a linearly independent triple has a nonfixed match $(p,\rho_e p)\in P\times P'$, since all fixed matches lie in $e^\perp$. Such a match determines $e$ up to sign and then determines the circle: its normal is $b$ up to sign and it passes through $p$. There are at most $n^2$ contributing reflection-circle pairs for this fixed $C$. Those with fewer than $K$ matched points contribute at most $n^2 K^3$. For the others, each circle occurs at most twice, so the same dyadic bound applies. Again the contribution is $O(n^3/(\log n)^2)$.

Finally consider either of the two scalar orientations $E=b^\perp$. Its parallel circles partition the sphere up to singleton pole slices. For one such circle let $x$ and $y$ be its occupancies in $P$ and $P'$. Both are $O(\sqrt n)$ by the ellipse argument, since the isometry taking $P$ to $P'$ commutes with $H$ and sends scalar orientations to scalar orientations. The reflection preserves each circle of this orientation at its own height. At most two points of the circle are fixed by it. Each nonfixed pair of points from the two sets on the circle determines at most one $e$ up to sign. Thus the sum of the number of nonfixed matches on that circle over all reflections is at most $xy$. Reflections counted for linearly independent triples have at least one nonfixed match, and their total matched occupancy is at most $\min(x,y)$. By charging its cube to the number of nonfixed matches, the total cube sum on that circle is $O(nxy)$. Summing over circles, $\sum xy\le (\max y)\sum x=O(n^{3/2})$, so these rotations contribute $O(n^{5/2})$.

There are only four possibilities for $C$. Combining the three bounds proves
```math
\sum_g T_g\le 4n^3+O(n^3/(\log n)^2).
```
Substituting $T=n^3-O(n^3/\log n)$ into the triangle lower bound yields $J\ge n/2-O(n/\log n)$.

## A fixed deficit rules out agreement on almost all edges

There is also a necessary condition that does apply when the collision span is five-dimensional. Fix $\varepsilon\gt0$ and suppose a cospherical set satisfies $D(P)\le(1/2-\varepsilon)n$. For every nonscalar symmetric $H$ and every function $f$ on the Euclidean squared length labels, there are $\Omega_\varepsilon(n^2)$ unordered pairs $`\{p,q\}`$ such that
```math
(p-q)^{\mathsf T}H(p-q)\ne f(\lVert p-q\rVert^2).
```
The estimate is uniform in $H$ and $f$. In the case of distinct eigenvalues the lower bound is $c\varepsilon n^2$ for sufficiently large $n$ depending on $\varepsilon$. In the repeated-eigenvalue case the argument gives $c\varepsilon^2 n^2$.

Call an edge good if the displayed equality holds, and write $\eta n^2$ for the number of bad unordered edges. In the repeated-eigenvalue case, pick a nonpole pin among the lowest $`\lceil\sqrt\eta\,n\rceil+1`$ nonpole vertices with a minimum number of bad neighbors. It has $`O(\sqrt\eta\,n)`$ bad neighbors by averaging. For $\eta$ bounded below the asserted estimate holds with a smaller absolute constant. For smaller $\eta$, delete the bad neighbors, the vertices below the pin, and the pin itself. From the pin every remaining positive length on a good edge fixes the nonnegative height difference and therefore has at most two preimages. This gives $`D(P)\ge n/2-O(\sqrt\eta\,n+1)`$.

For distinct eigenvalues fix one scalar plane orientation. In the ellipse argument for a latitude circle with $h$ vertices, each distinct ellipse can still account for at most four targets. There are at most $n$ ellipses, and the available joint labels of good edges number at most $D(P)$. The same Cauchy–Schwarz inequality applied to the total number $I$ of incidences between these labels and the distinct ellipses gives $I^2/D(P)\le I+4n^2$. Thus there are $O(n^{3/2})$ good ordered incidences from the latitude circle to generic targets. Nongeneric targets contribute at most $h(2M+2)$. Under the fixed deficit, the earlier circle bound gives $M=O(n/\log n)$ for sufficiently large $n$. Therefore any latitude with $h$ greater than a sufficiently large constant times $\sqrt n$ has at least $hn/2$ bad ordered incidences from its vertices. Latitudes of one orientation are disjoint, so the total size of all these large latitudes is at most $4\eta n$ per scalar orientation.

Discard the vertices of these latitudes for both orientations. At most $8\eta n$ vertices are lost, and every scalar latitude left has $O(\sqrt n)$ vertices. Use only ordered linearly independent triples of surviving vertices whose three edges are good. There are $n^3-O(\eta n^3+n^3/\log n)$ such triples. In their congruence count, equal Euclidean labels imply equal joint labels, so the number of data classes is at most $2D(P)^3$. The upper bound for the noncommuting rotations is unchanged. It used only the occupancy bound for all circles, the stronger bound for scalar latitudes, and preservation of the quadratic form on the three edges of each counted triangle. Thus the same Cauchy–Schwarz argument yields $D(P)\ge n/2-O(\eta n+n/\log n)$, which proves the claimed disagreement bound.

## Consequences and scope

The same argument covers points on an ellipsoid if ordinary Euclidean length labels fix the value of the ellipsoid's defining positive definite quadratic form on every displacement. Map the ellipsoid to a sphere by that form's positive square root. The two entries of the new joint label are the defining form and the original Euclidean squared length, so the joint palette has exactly the original number of lengths. For a nonspherical ellipsoid the two forms are independent. For a sphere the defining form is scalar and this ellipsoid consequence gives no extra assertion.

The unrestricted spherical problem with five-dimensional displacement collision span remains open, as does the full conjecture for convex polyhedra.
