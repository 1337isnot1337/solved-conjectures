# Fourteen colours in four-space

**Theorem.** On the unit three-sphere in $`\mathbb R^4`$, any nine Borel sets avoiding chord length one leave a set of positive surface measure uncovered. In particular

```math
 \chi_{\mathrm m}(S^3)\ge 10,\qquad
 \chi(\mathbb R^4)\ge 14 .
```

The second bound applies to arbitrary colourings. Indeed, by the spatial inequality of [Pokutta, Section 6.4](https://lemmata.iol.berlin/three-space-color-bounds), using [Davies, Theorem 1.1](https://arxiv.org/abs/2610.12301), the ordinary number for four-space is at least four plus the measurable number for its unit sphere. The sphere assertion is the part proved here.

The starting point is the [six-colour lower bound](four-space.md) on the two-sphere of radius $`\sqrt3/2`$. Applying the general spherical comparison to this alone gives nine on the three-sphere. We adapt [the localization of degrees in Euclidean three-space](ten.md) to obtain the extra colour. We give the changes in the analysis, the topology and the separating shell in detail.

## 1. Neighbour spheres

Write $`X=S^3`$ for the unit three-sphere, with uniform probability volume. Use chord distance throughout. Suppose $`A_1,\ldots,A_9`$ are pairwise disjoint independent Borel classes covering almost all of $`X`$, breaking ties in any proposed cover and retaining only points in the essential support of their own class. Denote the closed essential supports by $`V_i`$, and put $`V(x)=\{i:x\in V_i\}`$. Let

```math
 b=\frac12,\qquad \rho=\sqrt{1-b^2}=\frac{\sqrt3}2,\qquad
 \Sigma(p)=\{x\in X:p\cdot x=b\}.
```

Thus $`\Sigma(p)`$ is the sphere of unit neighbours of $`p`$. Write its points as $`z_p(u)=bp+\rho u`$, where $`u`$ is a unit vector in $`p^\perp`$. Use smooth local orthonormal frames to identify these directions with a common unit two-sphere with area probability $`\sigma`$. Unit chords on $`\Sigma(p)`$ correspond to direction pairs with dot product $`1/3`$.

There is a fixed $`\eta>0`$ such that five measurable marks separating almost every such chord with both endpoints in their domain have domain of area fraction at most $`1-\eta`$. This follows from the [small-sphere result](four-space.md) by the [compactness and small-rotation argument](consequences.md). The latitude operator at $`1/3`$ is compact by the very same Legendre bound. We need only one radius.


### Overlap

Let $`p_i^h`$ be radius-$`h`$ ball fractions on $`X`$, and $`g_i`$ the averages of $`1_{A_i}`$ over the spheres $`\Sigma(p)`$. These spheres are covered almost everywhere for almost every centre by invariance. The $`p_i^h`$ are $`O(1/h)`$-Lipschitz by the volume of a thin spherical shell. Moreover

```math
 d(x,y)=1\quad\Longrightarrow\quad p_i^h(x)+p_i^h(y)\le1 .
 \tag{1}
```

Indeed identify $`X`$ with the group of unit quaternions. Both left and right multiplication are isometries. Multiply $`x,y`$ on the left by the same uniform element of the radius-$`h`$ ball about the identity.

For clarity, the smoothing argument of [Pokutta, Section 6.4](https://lemmata.iol.berlin/three-space-color-bounds) gives in this setting

```math
 \int_X p_i^h g_i^2 = o(h^2).
 \tag{2}
```

Here are details for the ball kernel. The neighbour average maps $`L^2(X)`$ to $`H^1(X)`$. On degree-$`\ell`$ harmonics the multiplier at angle $`\alpha=\arccos b`$ is

```math
 \frac{\sin((\ell+1)\alpha)}{(\ell+1)\sin\alpha}.
```

Indeed the radial average of an eigenfunction about a point solves $`f''+2\cot(\alpha) f'+\ell(\ell+2) f=0`$ by the polar Laplacian, with initial value the function there. Multiplying by $`\sin\alpha`$ gives the stated sine solution. The multiplier bound and Laplace eigenvalues $`\ell(\ell+2)`$ give the assertion by harmonic expansion.

We have $`g_i=0`$ on $`A_i`$ by independence and $`\nabla g_i=0`$ almost everywhere there by Sobolev locality, also seen by absolute continuity on almost all coordinate lines. For a unit imaginary quaternion $`w`$, the quotient $`(g_i(e^{tw}x)-g_i(x))/t`$ tends in $`L^2`$ to the derivative in the corresponding unit vector field, uniformly in $`w`$. For smooth functions this follows by compactness. Approximate in $`H^1`$, using that the $`L^2`$ norm of the quotient is bounded by the gradient norm by integration along the isometric flow. Thus

```math
 \int_{A_i} g_i(e^{tw}x)^2\,dx=o(t^2)
```

uniformly. Average over the small quaternion ball, with $`|t|=O(h)`$, and use invariance under inversion to get (2).

Each group of four labels has total $`g_i`$-mass at least $`\eta`$ at almost every centre by the area gap. For any four labels $`I`$, multiply $`(\eta/4)^2`$ by the product of their ball fractions and bound by $`\sum_{i\in I}p_i^h g_i^2`$. Thus the product integral is $`o(h^2)`$. Define persistence, the complex $`K_p`$ and critical points just as in [the three-space proof](ten.md), using volume and balls on $`X`$. There is no persistent face of size four. Each persistent face admits a weak trace avoiding that face. In fact the sum of the $`g_i`$ over it must have essential infimum zero in every neighbourhood by the same product estimate. Take covered spheres with centres approaching $`p`$ and with this sum tending to zero, then a joint weak $`L^2`$ limit of their indicators in the smooth frames.

### Compatibility and the two sides

Take all weak traces at $`p`$ using covered spheres. As in [the spatial argument](closures.md) take the union of positive labels over a countable norm-dense subfamily to obtain $`P_p(u)`$, containing the positive labels of each trace almost everywhere. An open set missing $`V_i`$ excludes $`i`$ on the corresponding patch almost everywhere, by testing on compact subpatches. The palette escapes every persistent face almost everywhere.

For almost every unit chord on $`\Sigma(p)`$, the endpoint palettes are disjoint. Here is the two-limit argument. With centres $`q,r`$ close to $`p`$, put

```math
 F_{q,r}(u,v)=z_q(u)\cdot z_r(v)-b .
```

Integrate products on $`F_{q,r}=0`$ using the coarea measure, that is, hypersurface measure divided by the length of the full gradient, with the area normalizations of the two factors. At $`q=r=p`$ the equation is $`u\cdot v=1/3`$. Both partial spherical gradients are bounded away from zero on the zero set, also for all nearby parameters by compactness. Hence the operators from functions of $`v`$ to functions of $`u`$ and their adjoints have uniform $`L^2`$ bounds and depend strongly continuously on $`q,r`$. Indeed in finitely many charts with a partition of unity solve for a coordinate of $`v`$, integrating with a smooth bounded weight, and likewise exchanging $`u,v`$. This gives bounded marginal densities and continuous dependence for continuous functions. Cauchy–Schwarz gives the operator bounds, and density gives strong continuity.

The same-label product integral for the two actual spheres vanishes by independence. Hold the second sphere fixed and let the first tend to the trace, using strong continuity on the fixed input. Then let the second tend to its trace, using the adjoint on the fixed first limit. At coincidence the coarea measure is a positive multiple of the uniform chord law. This proves the disjointness.

For $`u`$ uniform and then $`y`$ uniform on $`\Sigma(z_p(u))`$, the colour of $`y`$ is almost surely outside $`P_p(u)`$. Indeed

```math
 p\cdot y=b^2+\rho^2 Z,\qquad Z\ \text{uniform on }[-1,1].
 \tag{3}
```

This follows by projecting $`p`$ to the tangent space at $`z_p(u)`$. The law of $`y`$ is invariant around $`p`$ and has a volume density. Rotations tending to the identity taking the frame of $`p`$ to nearby frames therefore change a fixed indicator at $`y`$ by $`o(1)`$ in $`L^2`$. This follows by truncating the density and using rotation continuity for volume. Pass to a trace in the product of indicators at the rotated $`z_p(u),y`$, and use the countable family. In particular $`|P_p(u)|\le3`$ almost everywhere by the area gap on the next neighbour sphere.

We also have nonempty inside and outside subpalettes almost everywhere. For example approach $`p`$ by covered centres from opposite tangent directions $`\pm d`$, and take two traces. At $`u`$ with $`u\cdot d>0`$, the first approaches $`z_p(u)`$ from the outside of $`\Sigma(p)`$ and the second from the inside, since

```math
 p\cdot z_q(u)-b=(p-q)\cdot z_q(u).
```

Interchange the roles when the dot product is negative. The approach is locally uniform off the equator for purposes of these signs. Thus the positive labels of the respective limits respect open one-sided spatial exclusions almost everywhere. This uses only countably many local tests. These facts give all the angular properties from [Section 1 of the closure proof](closures.md), with angle cosine $`1/3`$ for a chord on a neighbour sphere.

## 2. The critical set

A point is critical when a nonempty family of its persistent triangles repeats every used edge. At each such $`q`$, for every $`i`$ the $`i`$-coordinate $`H_{q,i}`$ of some trace has integral at least $`\eta`$. Indeed some triangle misses $`i`$ and its avoiding trace has only six labels. The coordinate vanishes off $`V_i`$ in the sense of Section 1. We have

```math
 H_{q,i}(u)1_{A_i}(y)=0
 \quad\text{almost surely for }u\sim\sigma,\quad y\sim\text{uniform on }\Sigma(z_q(u)).
 \tag{4}
```

The critical set is closed and has volume zero. For the latter, condition on $`\|y-q\|<r`$ with small $`r`$. The marginal of $`u`$ is still uniform. By (3) the law of $`\|y-q\|/r`$ has density $`2s`$ on $`0<s<1`$ and the tangent direction is uniform independently. Thus if $`q`$ were a density-one point of $`A_i`$, the conditional probability of $`A_i`$ would tend to one. Indeed outside any smaller concentric ball of fixed positive radius fraction the conditional law has bounded density relative to normalized ball volume, with a bound depending on the fraction. The small ball has probability the square of that fraction. This contradicts (4).

We claim the critical set is totally disconnected. Work in a smooth frame patch, reducing to a nontrivial compact continuum of critical points there by the component argument in [Section 1 of the three-space proof](ten.md). Allow all tuples $`0\le H_{q,i}\le1`$ satisfying the support condition, the integral bound and (4). Their graph is weakly closed by the rotation continuity following (3). Thus the nested Baire selection in that section gives compact continua $`C_n`$ shrinking to a point with diameter $`r_n>0`$, with the tuples uniformly norm-close on $`C_n`$ to one limiting tuple $`H_i`$ as $`n\to\infty`$.

Here are the details giving the **same plane slices** as in Euclidean space. Take $`p_n\in C_n`$ and use tangent coordinates

```math
 y_n(x)=\exp_{p_n}(r_n x)
       =p_n\cos(r_n\|x\|)+\frac{x}{\|x\|}\sin(r_n\|x\|)
```

where $`x`$ in the last term is written in the frame at $`p_n`$, with the continuous convention at zero. Pull back the continua in these coordinates by the local inverse. They lie in $`B(0,2)`$ eventually and have a subsequential compact connected limit $`D`$ of diameter one, by the uniform first-order metric approximation. Take local weak $`L^2`$ limits $`F_i`$ of $`1_{A_i}(y_n(x))`$ on $`B(0,3)`$, extending these limits by zero.

For $`a\in D`$ take $`a_n\to a`$ with $`q_n=y_n(a_n)\in C_n`$. Given $`y=y_n(x)`$ in (4) with centre $`q_n`$, write $`y=q_n\cos\theta+d_n\sin\theta`$ with $`d_n`$ unit tangent in the frame at $`q_n`$. The conditional distribution of $`u`$ is uniform on

```math
 u\cdot d_n=\frac b\rho\tan(\theta/2).
```

This follows from $`y\cdot z_{q_n}(u)=b`$ and rotational invariance. The law of $`y`$ has positive density throughout this small patch by (3), up to null sets. Hence the circle average of $`H_{q_n,i}`$ vanishes almost everywhere that $`1_{A_i}(y_n(x))=1`$.

This average converges strongly in $`L^2(B(0,3))`$ to the great-circle average of $`H_i`$ perpendicular to $`(x-a)/\|x-a\|`$. Indeed $`\theta=O(r_n)`$ and $`d_n`$ tends to this vector off $`x=a`$, by smoothness of the frames and the coordinate formula. This gives the result by dominated convergence for continuous functions. The operators are uniformly bounded from angular $`L^2`$. In polar coordinates about $`q_n`$, $`dx`$ in the rescaled chart is bounded by a constant times $`r_n^{-3}\sin^2\theta\,d\theta\,d\sigma(d_n)`$ over the range $`\theta=O(r_n)`$. Each latitude operator is a contraction, giving the bound. Now use continuous approximation and the strong control on the tuples.

By pairing with $`F_i`$ as in [Section 1 of the three-space proof](ten.md), its plane integrals through $`a`$ perpendicular to almost every $`u`$ with $`H_i(u)>0`$ vanish. In detail, the limiting product is zero, and multiplying it by $`1/\|x-a\|`$ and integrating gives the polar formula (3) of that proof. Its fixed-offset argument applies to these same Euclidean limits $`F_i`$ without change. Take countably many dense $`a`$ and use continuity of the projected densities. For each $`i`$ the projections vanish throughout $`u\cdot D`$ for almost every such $`u`$. Choosing directions separated from perpendicularity to a diameter by $`|u\cdot(a-b')|>\eta/2`$, where $`a,b'`$ realize the diameter, forces all nine $`F_i`$ to vanish almost everywhere on the same ball of radius $`\eta/4`$ about the midpoint. Their sum is one almost everywhere there, a contradiction.

## 3. From separated degrees to a single point

We now apply [Sections 2–6 of the three-space proof](ten.md). We give the changes of geometry and specifies the topological argument being applied.

### Construction of the degrees

Work on the whole compact $`X`$ in place of the large ball there. Its critical set $`C_*`$ is compact, totally disconnected and volume null by Section 2.

* The threshold-$`1/20`$ maps of the ball fractions have the same exceptional-ball estimate for any fixed finite patch list. Use the Lipschitz bound of Section 1, the $`o(h^2)`$ product integral for absent faces and volume comparable to $`h^3`$ for small balls. In packing and merging the exceptional balls use **geodesic** radii, comparable to chord radii at this scale. Two touching or overlapping balls can be covered by a ball with radius at most the sum of the radii, using a minimizing geodesic. Choose the sequences as in the cited Section 2, with summable total radii. Off the exceptional interiors the map lands in the full two-skeleton. Only balls approaching $`C_*`$ have nonzero mod-two boundary cycles, by the additional noncritical patch covers.
* Take countable dense lists of density-one anchors in the essential supports of the corresponding labels. Each anchor's neighbour sphere misses all sufficiently late exceptional balls, since a small ball of radius $`s`$ produces a unit-neighbour shell of volume $`O(s)`$. We also require that no critical point lie on cuts of three distinct labels. To impose these requirements, sample anchors with volume densities as in the cited Section 2. The bad triples of centres for the second requirement lie in the images of $`(q,u,v,w)\mapsto(z_q(u),z_q(v),z_q(w))`$ with $`q\in C_*`$. These images are null by smooth charts in dimension nine. Formula (1) ensures that marking each label by the sides of its first finitely many cuts gives a continuous map for all late stages, with fixed signs on each exceptional ball.
* Choose sufficiently long finite lists to force any two points of $`V_i`$ having the same weak signs for that label to be within chord distance $`11/10`$. As in the Euclidean case compactness suffices, since if two points are more than one apart, an anchor near the first separates them strictly.

**Outer degree on a closed manifold.** Fix $`N\in X`$. Use smooth separation as in the cited Section 2 to choose an open $`\Omega`$ containing $`\{x:N\cdot x\ge1/4\}`$ and with closure disjoint from $`\{x:N\cdot x\le-1/4\}`$. Require the boundary to miss $`C_*`$ and all sufficiently late exceptional balls. This is possible by clopen partition, smooth separation and regular levels on $`X`$ exactly as on the ball.

Let $`\Pi`$ be orthogonal projection to $`N^\perp`$. On $`\partial\Omega`$, $`\Pi x`$ has total mod-two degree one about zero. Indeed these are the boundary values of the projection on $`\Omega`$, with a unique transverse zero $`N`$. Represent a marked vertex by the projection of a point $`v\in V_i`$ with its weak signs, when possible, and arbitrarily otherwise. By compactness a vertex occurring at $`x\in\partial\Omega`$ has such a representative with $`\|v-x\|<6/5`$ for all large stages, for any fixed choices as above. Thus

```math
 (\Pi v)\cdot(\Pi x)\ge v\cdot x-|N\cdot x|
 >1-\tfrac12(6/5)^2-1/4=3/100.
```

Perturb the finitely many projected vertices slightly in the three-space $`N^\perp`$ so every triangle misses zero, maintaining strict positivity. The resulting affine realization after the marked map has the same degree by straight interpolation. The boundary sum of marked cycles in $`\Omega`$ is consequently nonzero.

### Localization and exclusions

Set $`C=C_*\cap\Omega`$. As in the cited Section 3 take the limiting mod-two degrees $`\mu_T`$ on clopens of $`C`$ times the full sign space of each triangle. Use nearest critical points for the locations of the nonzero cycles, and a diagonal subsequence. Both the edge identities (4) and the local vanishing rule (5) of that section apply. Their proofs use the boundary relation over the mod-two field on compact three-manifolds with boundary and smooth separation of clopen subsets, available here as well.

Write $`p\sim_i y`$ if $`p,y\in V_i\cap\overline\Omega`$ and they have a common weak sign word for label $`i`$. As before strict straddling of one excludes that label by the density of the anchors. If $`p\ne y`$, neither can be on any of the label's cuts. In the only tangency case to check, both are at distance one from the anchor $`z`$. The tangent projections of $`p,y`$ at $`z`$ then have the same positive length and are distinct, so scalar products with their difference have strictly opposite signs. A cone of displacements of $`z`$ gives strict straddling, contradicting density one.

Here are the changes in the cited Section 4.

1. For $`p\sim_i y`$ with $`p\ne y`$, use $`a(u)=z_p(u)\cdot y-b`$. It is nonzero almost everywhere, including if $`y=-p`$. Positive sign excludes $`i`$ on an outside neighbourhood of $`\Sigma(p)`$ at $`z_p(u)`$, and negative sign on an inside neighbourhood. Thus the same distinct pair cannot be related for four labels, by the two side choices and the five-mark gap.
2. For fixed $`\delta>0`$ only finitely many points have four labels admitting partners at distance at least $`\delta`$. Indeed in the contrary sequence $`p_j\to p`$ take convergent partners for the same four labels and $`(p_j-p)/\|p_j-p\|\to d\in p^\perp`$. The identity at the end of Section 1 places $`z_{p_j}(u)`$ outside $`\Sigma(p)`$ eventually when $`u\cdot d>0`$. Each positive limiting $`a(u)`$ gives a full spatial exclusion at $`z_{p_j}(u)`$ by the limiting pair. Each negative one gives an inside exclusion there by the current pair. Hence the inside choice avoids the four labels. For $`u\cdot d<0`$ use the outside choice. The good domains tend to full area, impossible.
3. On a nonempty relatively open part of the compact set $`M`$ carrying the degrees, at most two points can have a common word for any single label. Choose the functions in (4) within $`\eta/10`$ in each $`L^2`$ coordinate of one reference tuple by the same Baire argument. Take the patch sufficiently small about a point $`p`$. For three points $`x_j`$ in this patch the unit differences $`(x_k-x_j)/\|x_k-x_j\|`$ are uniformly close to their normalized projections into $`p^\perp`$, since the local graph over $`p^\perp`$ has arbitrarily small slope. Omit the bands of absolute dot product at most $`\eta/10`$ about perpendicularity to the three projected directions. Take $`x_j`$ with middle dot product with $`u`$ in the fixed tangent frame at $`p`$. Then

```math
 z_{x_j}(u)\cdot x_k-b
 =-\frac b2\|x_k-x_j\|^2+\rho\,u_j\cdot(x_k-x_j),
```

where $`u_j`$ is the direction in the moving frame. By smoothness the signs for the other two points are opposite when the patch is sufficiently small, uniformly even for very close pairs. A common word would force one of the three corresponding functions to vanish at almost every remaining direction. As in the cited Section 4 the discarded area and three integral errors sum to at most $`6\eta/10`$, below $`\eta`$.

The argument of [Section 5 of the three-space proof](ten.md) is now unchanged. For clarity, in the region of item 3 choose a clopen meeting $`M`$ and separate it from the remaining critical points by a smooth boundary. Take $`\delta`$ below the distance to that boundary. If $`M`$ has no isolated point, pass to a smaller clopen where only a fixed list of at most three labels can have partners at distance at least $`\delta`$, using item 2. A word in the support of a triangle degree projected from any clopen in this smaller piece, involving a label outside that list, must have a second realization in $`M`$ in the larger piece outside the test clopen by local vanishing. Projection onto an edge containing that label is then injective on the word support by item 3 and uniqueness of the signs for a distinct related pair. The edge equation forces another triangle on the very same pair of points, contradicting item 1. The sole possible remaining triple vanishes by the no-three-cuts condition and the three edge projections.

Thus $`M`$ has an isolated point $`p`$. We obtain a nonzero mod-two two-cycle there by [Sections 3 and 6 of the same proof](ten.md). For each participating triangle $`T`$ there is a compact set $`D_T`$ containing $`p`$ as a nonisolated point whose points have common signs for each label of $`T`$. Strict straddling excludes all three labels. In what follows we only require the straddling property and a limiting unit secant $`w_T\in p^\perp`$ at $`p`$.

## 4. The cycles and their exceptional points

This part also applies to the compact connected crossing sets obtained from a nonzero integral two-cycle by the annulus argument below, since we use only that each edge occurs in at least two participating triangles. For the larger cases we take the mod-two cycle of Section 3 with minimal nonempty support.

At $`z_p(u)`$, $`u\cdot w_T>0`$ excludes the three labels on an outside neighbourhood and $`u\cdot w_T<0`$ on an inside neighbourhood. Indeed $`z_p(u)\cdot w_T=\rho u\cdot w_T`$, so use a sufficiently short secant and straddling with $`p`$. In the graph of the triangles there is no four-clique, and no edge has three common neighbours by [Section 6 of the three-space proof](ten.md). To recall the second argument, on an edge with three common neighbours, any pair of side choices within the five vertices must consist of two of the three neighbours. These pairs intersect each other. This gives one mark besides the four unused labels. Therefore every edge has exactly two incident triangles, every link is two-regular with no three-cycle, and there are at least six vertices.

We need a sharper triangle count. Write $`m,t`$ for the vertex and triangle counts. The three vertex degrees of any triangle sum to at most $`m+6`$. Indeed no other vertex sees all three vertices and at most three others see two, at most one for each edge. Thus, since each vertex lies on as many triangles as its degree,

```math
 9t^2/m\le\sum_j d_j^2\le t(m+6),\qquad
 t\le m(m+6)/9\le15 .
```

Since $`3t`$ is twice the edge count, $`t\le14`$.

For $`v\in S^2\subset p^\perp`$ make the outside and inside lists of graph labels at $`z_p(v)`$, meaning those occurring in positive volume arbitrarily close on the respective sides of $`\Sigma(p)`$. If a triangle $`T`$ meets both lists, then

```math
 D_T\subset\Sigma(z_p(v)).
 \tag{5}
```

Indeed, an outside approach implies distance at least one to every point of $`D_T`$ by straddling with $`p`$. An inside approach gives the reverse inequalities.

**At most two directions per triangle.** If (5) holds at three distinct directions $`v_j`$, the three vectors $`bp+\rho v_j`$ are linearly independent. A relation must have coefficients summing to zero, and three distinct unit vectors are affinely independent. The three equations $`x\cdot z_p(v_j)=b`$ restrict $`x`$ to an affine line, meeting $`X`$ in at most two points. This contradicts nonisolation at $`p`$.

### Six vertices

As in [Section 6 of the closure proof](closures.md), the six-vertex case is the octahedron with all eight triangles. The three outside labels and the three opposite pairs give six marks by the two side choices. Each mark has positive area by the five-mark gap. The three pair marks give directions $`u_i`$, reversing them as needed, with

```math
 \mathop{\mathrm{sgn}}(u_i\cdot w_s)=s_i
```

for the secant $`w_s`$ of every face indexed by $`s\in\{-1,1\}^3`$, where $`s_i`$ indicates the vertex of pair $`i`$. The four secants on faces through any vertex span $`p^\perp`$ by [Section 1 of the shell proof](seven.md). Hence each label of the graph is excluded on at least one side about **every** point of $`\Sigma(p)`$.

Put in $`P`$ the directions at which the two lists have an edge between them. Each such edge belongs to two triangles meeting both lists. By (5) there are at most $`2\cdot8/2=8`$ points of $`P`$. At any other point one list is empty, or the lists are the two singletons of an opposite pair. These give patches of types A and B in [the shell proof](seven.md), with at most five physical labels in type B.

The three labels $`F`$ outside the graph cannot persist together at any point $`q=z_p(v)`$ of $`\Sigma(p)`$. To see this, take a trace on $`\Sigma(q)`$ avoiding them. The spheres $`\Sigma(q)`$ and $`\Sigma(p)`$ meet transversely, along the circle of points $`z_p(u)`$ with $`u\cdot v=1/3`$. Its physical radius is

```math
 \rho\sqrt{1-1/9}=\sqrt{2/3}.
```

Apart from the finitely many zeros of $`u\cdot w_s`$, there must be a possible graph label on each side. Otherwise the trace has no available label on an open patch. The two must be opposite, since every nonopposite pair shares a face and every vertex is on a face. Thus the signs have the form $`\pm s_i`$ as functions of $`s`$, specifying the ordered opposite pair.

The same count as in [Section 2 of the shell proof](seven.md) applies. On the four positions with $`s_1=1`$, a change of the ordered pair changes at least two signs. These four planes have at most eight incidences with the circle in total. There is a constant arc of angular length at least $`\pi/2`$, ignoring the isolated zeros. The unit step on this circle is $`\arccos(1/4)<\pi/2`$. Choose two regular points in the interior at that step. Moving to a nearby parallel circle in $`\Sigma(q)`$ on the outside of $`\Sigma(p)`$ keeps a unit chord between the two open patches with the same forced label. This contradicts almost sure chord disjointness, since the patches are open. Thus $`F`$ is not a persistent face anywhere on $`\Sigma(p)`$.

### Seven to nine vertices

Here $`|F|\le2`$. Put in $`P`$ the directions with at least three triangles meeting both lists. By (5) and the degree sum above,

```math
 |P|\le\lfloor 2t/3\rfloor\le9.
```

The list argument of [Section 7 of the three-space proof](ten.md) is purely combinatorial. Off $`P`$ the lists are disjoint, and if both are nonempty they omit at least three vertices of the graph between them. Indeed omission of at most two gives either a smaller subcycle or two triangles on a crossing edge whose two third vertices are precisely the omissions. Taking the boundary of the chain on one side then forces the edge between the omissions and a four-clique. Hence off $`P`$ we have patches of type A with one side using only $`F`$, or type B with every graph label restricted to one side and at most six physical labels.

## 5. The curved shell

We rule out the six-vertex case first. Only afterwards do we need the type B fillings on six available labels in the larger cases.

### Local fillings

On any compact patch with at most six labels in essential supports, critical points are finite. For this use [Sections 2–3 of the closure argument](closures.md). The combinatorial classification is unchanged since it uses the properties of $`P_p`$ from Section 1, including the five-mark gap and the three-label bound. In particular any sequence of critical points accumulating in such a patch has, on passage to a subsequence, two or three fixed groups covering its support labels. Each group occurs in the corresponding palette on area fraction at least $`\eta`$, and near the limit only labels in the union are used almost everywhere.

Here is the spherical transversality step. Take distinct nearby centres $`q_j`$ from the sequence and put $`a_j=z_{q_j}(u_j)`$, with each $`u_j`$ in the positive-area set for its group. The equations for a common unit neighbour $`x`$ are

```math
 x\cdot a_j=b,\qquad x\in X .
```

At coincident centres and $`x`$ equal to that centre, the tangent gradients are $`\rho u_j`$. As in the cited Section 3 choose a positive product measure of uniformly independent directions by discarding thin bands. The implicit function theorem on finitely many charts gives solutions uniformly close to the common limit, with independent gradients, using also a free coordinate for two groups. Discard tuples with $`q_k\cdot a_j=b`$ for $`k\ne j`$, a null set since the nearby centres are distinct. Thus $`x\ne q_j`$. The derivative in $`u_j`$ of its equation could vanish only for $`x`$ in the span of $`q_j,a_j`$. The two solutions there are $`q_j`$ and $`2b a_j-q_j`$, the latter far from $`q_j`$. Consequently the projections from the solution manifold to $`x`$ and to each individual incidence pair $`(u_j,x)`$ are submersions, by adjusting the other directions separately. The incidence measure of (4) in Section 2 is smooth and positive in these coordinates. Almost every parameter choice thus gives a covered point missing all the groups by the spatial exclusion in Section 1, a contradiction.

We can now use [Sections 3–4 of the shell proof](seven.md). We specify the local targets, the geometry of the repairs and the dependence between the two cases.

* In the octahedral case the target in type B is the two-skeleton on five labels with the open triangle $`F`$ deleted, and we keep the whole patch free of that persistent face by closedness. In the larger cases it is the full two-skeleton on the at most six available labels. These are simply connected by coning edge loops as in the cited proof. A noncritical boundary map can be filled in its own local complex since this complex collapses to a graph.
* Near an isolated critical point in type B, compare inner spheres shrinking to that point with outer spheres at a fixed small positive distance within the patch. The same finite covers and exceptional balls from [Section 3 of the shell proof](seven.md) apply by (2). All these balls and annuli are taken below the injectivity radius and the level spheres can miss the exceptional balls since each ball excludes at most its diameter of possible geodesic radii. If infinitely many inner boundary maps are unfillable, Hurewicz and collapse of the complement of each open triangle with nonzero integral coefficient give nonzero degrees on both boundaries. The separation argument of [Section 5 of the closure proof](closures.md) gives connected crossings of the respective barycentre fibres. It works on these spherical annuli since they are diffeomorphic to the Euclidean ones. Hausdorff limits satisfy strict straddling exclusion by summability of the unit-neighbour shells of the changed balls and (1).
* The resulting integral cycle has every edge repeated and the sign and graph restrictions of Section 4. On at most five vertices this is impossible. This suffices for the six-vertex configuration. After the latter is ruled out by the shell argument below, the same reasoning excludes a failure of filling on six available labels, since such a cycle forces the six-vertex octahedron.

### The separating set

For precision, in the shell about $`\Sigma(p)`$ use height $`r(x)=\|x-p\|-1`$ and direction $`u(x)`$ given by the normalized projection to $`p^\perp`$. These are smooth product coordinates there, with $`r`$ Lipschitz of constant one. Split the graph labels into outside and inside copies and leave $`F`$ unsplit. Smoothing by ball fractions with threshold $`1/20`$ still has positive denominator, since there are at most eighteen formal labels. In type B the split is a fixed renaming locally. In type A a repair can cone to a graph label on the allowed side, keeping just that side and avoiding the triple $`F`$ when it has size three.

The order of choices of [Section 4 of the shell proof](seven.md) applies. Use shrinking disjoint exception balls at $`z_p(P)`$, finite buffered patch covers of the compact complement with extra room, then thin shells and much smaller core balls at the finitely many type B critical points on the neighbour sphere. Other critical points in the closed type B patches stay off these thin shells. For each fixed such choice the annulus tests allow sufficiently small core fillings, and sufficiently small smoothing scales give disjoint exceptional balls of arbitrarily small total radii. In type A check only the forbidden triple $`F`$ when present, using nonpersistence for the corresponding estimate. Arrange summable total repair radii and choose the final shell widths $`t_n\to0`$ with unrepaired boundaries, by the Lipschitz bound on height. The final smoothing radius is less than $`t_n/10`$.

With $`U,W`$ the sums of the out and in coordinates, the function $`r+U-W`$ has opposite strict signs at the boundaries. On its zero set $`Z_n`$ the coordinates from $`F`$ and the out coordinates sum to at least $`(1-t_n)/2`$. Outside the exception balls at most two of these nine exceed $`1/20`$. Indeed, if only one side is used the graph mass is at most $`t_n`$ and at most two coordinates from $`F`$ are positive. If both sides are used, type B gives at most three positive coordinates before discarding the in coordinates.

Hence the same compactness and superlevel argument gives a neighbourhood cover of the nonexceptional part by connected open sets of multiplicity at most two, at threshold $`1/16`$. The diameter bound in that argument is $`1+o(1)`$ in physical chord distance. If two ends remained farther apart, move them off repairs with vanishing error by connectedness and the total diameter bound. Choose a density-one point of the physical label sufficiently near the first limit, whose neighbour sphere misses all late repairs. Connectedness gives a crossing at an unchanged point, contradicting (1).

### Area in direction space

All points in the shell are uniformly $`o(1)`$ from $`z_p(u(x))`$. Consequently the chord diameter of each component in **direction space** is at most $`1/\rho+o(1)`$. Apply the construction in [Section 5 of the shell proof](seven.md) with representatives in direction space. For each component and each nonempty intersection used, choose a representative from its directions, giving priority to a point of $`P`$ if its corresponding physical point is within twice the exception radius of the represented part. Subdivide nerve edges using the intersection representatives. Each half-edge now uses two points from a common component up to vanishing error. Interpolate on the collars of the exception balls to the respective directions of $`P`$. This gives a map on $`Z_n`$ with image in finitely many segments and in triangles on $`P`$ of side at most $`1/\rho+o(1)`$. Every vertex used at $`x`$ is that close to $`u(x)`$, so has dot product at least $`1/3-o(1)`$ with it.

The normalization is onto the direction sphere. As in the cited proof, if a direction were missed, extend continuously near $`Z_n`$ and take a smooth regular level separating the two boundary spheres there. Its total degree under $`u(x)`$ is one by the product coordinates. Positive dot product gives the same degree for the normalized extension, impossible. The projected segments have zero area. By closedness and finiteness it follows that triangles on $`P`$ with side at most $`1/\rho`$ cover the sphere under radial projection.

For convex coefficients $`c_j`$ on any such triangle with vertices $`v_j`$ we have

```math
 \left\|\sum_j c_j v_j\right\|^2
 \ge \frac13+\frac23\sum_j c_j^2\ge\frac59 .
```

Thus the convex hull of $`P`$ contains the ball of radius $`\sqrt5/3`$. Triangulate its boundary with no new vertices. There are at most $`2\cdot9-4=14`$ triangles by Euler's formula.

We need a slightly sharper area bound than at unit neighbour radius. For a face plane at distance $`h\ge\sqrt5/3`$, the circumcircle has squared radius $`1-h^2`$. At distance $`s`$ from its centre the radial area multiplier satisfies

```math
 \frac{h}{(h^2+s^2)^{3/2}}
 \le \frac{1}{h^2}\left(1-\frac{1-h^3}{1-h^2}s^2\right)
```

by convexity as a function of $`s^2`$ and interpolation between the centre and rim. As in [Section 6 of the shell proof](seven.md), the average of $`s^2`$ is at least $`(1-h^2)/4`$ and the planar area is at most $`3\sqrt3(1-h^2)/4`$. Therefore each projected triangle has area at most

```math
 \frac{3\sqrt3}{16}(h^{-2}-1)(3+h^3)
 \le \frac{3\sqrt3}{20}\left(3+\frac{5\sqrt5}{27}\right)
 <\frac{89}{100}.
```

Indeed the derivative of the product after the constant factor is $`-6h^{-3}+1-3h^2<0`$. The total is less than $`14\cdot89/100<4\pi`$, a contradiction. This finishes first the six-vertex case and then all the larger cases, proving the theorem.

## 6. Sources and author audit

12 December 2026. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1701). Partial result on the four-dimensional Hadwiger–Nelson problem with a written proof. The exact chromatic number remains open. The new arguments have author review only under the [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent review, external refereeing or Lean verification.

The [earlier four-space audit](four-sources.md) gives the published comparisons and the source of the bound of twelve. The [small-sphere argument](four-space.md) gives thirteen via the analytic comparison with the neighbour sphere. The [three-space proof](ten.md) and [its audit](ten-sources.md) supply the localization method. The additional theorem here excludes nine measurable colours on the three-sphere itself. [Pokutta, Section 6.4](https://lemmata.iol.berlin/three-space-color-bounds), states the analytic inequalities in the text and takes them as explicit hypotheses in the formal deduction. We use the spatial inequality for dimension four and the [transfer of Davies](https://arxiv.org/abs/2610.12301) only at squared distance one. The two-sphere input at radius $`\sqrt3/2`$ applies to Borel covers up to zero area. No transfer for an arbitrary colouring of a sphere is assumed.

I checked the following points in the adaptation.

* The quaternion smoothing translates both endpoints by the same isometry. The mean-square estimate needs the little-oh remainder, obtained by vanishing of the weak gradient on the class. For two traces the chord equation has both partial gradients nonzero uniformly near the limiting parameters. The two limits are taken in sequence to avoid multiplying two merely weak limits.
* In the conditional circle formula the height tends to zero. The change of volume to rescaled coordinates has the factor $`r_n^{-3}`$, offset by the integral of the polar volume element on the small patch. This yields strong convergence for the circle averages. The fixed-offset slice argument takes place entirely in the resulting three-dimensional flat space.
* The outer projection has one zero inside and the other outside. Its margin against perturbing the representatives is $`3/100`$. The two-point argument uses normalized projected differences, so the estimates remain uniform for pairs whose separation is much smaller than the patch size.
* The second solution of the single-incidence tangency equations has chord distance $`\sqrt3`$ from the centre. Thus the same submersion argument works locally. In the last shell argument we first use only patches with five available labels to exclude the octahedron. After that the same exclusion applies within the local fillings for the larger configurations.
* Three distinct directions give three independent sphere centres, because their common component along $`p`$ is nonzero. Counting incidences in (5) yields at most eight exceptional points for the octahedron and nine for the larger configurations. The latter require the stronger projected-area estimate.

Run `python3 -I -O -B check_ten.py` in this directory. In addition to the [graph enumeration and ordered splits](ten-sources.md), it checks the projection margin, the small circle step, the bound of fourteen triangles and the area comparison using rational inequalities. Upper bounds $`26/15`$ and $`9/4`$ for $`\sqrt3`$ and $`\sqrt5`$ give a face bound of $`533/600`$. The final comparison uses $`\pi>24\sin(\pi/24)`$. The script does not certify the analytic or topological proof.

**Earlier-result search.** I compared the two permanent branches, claims, open and closed issues and PRs, including the related three-space lower bound and the distinct [simplex covering](https://github.com/1337isnot1337/solved-conjectures/issues/1590) and [multiple-distance](https://github.com/1337isnot1337/solved-conjectures/issues/1540) questions. The renewed screen included three-sphere, four-space, unit chord, fourteen, density, author names and identifiers in the earlier audit, including variants and Russian terms. In particular the [Truth Mines density estimate](https://github.com/tomato414941/truth-mines/tree/main/TruthMines/UnitDistanceDensity4D) would need to be below $`1/13`$ to give this result by density alone. I checked the source papers and Lemmata updates, arXiv, DataCite including Zenodo, figshare and ResearchGate, Hexagon, Palomar, the OpenAI index, Leaps in Bounds, the related planar Erdős records, Omega issues and dev problem tree, Principia, Lee Marshall, Formal Conjectures, Open Math Agents, the Justin Sun tracker and personal repositories. Searches covering the other listed AI and graph catalogues, aiXiv, mathdiscoveries, Wikipedia and X are limited by indexing. Access limits on the forward-citation APIs persist. I found no earlier checkable proof of this bound in the search. This is not a priority guarantee.
