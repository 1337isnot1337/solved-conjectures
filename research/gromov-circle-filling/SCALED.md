# A larger radius for the sharp filling comparison

OpenAI Codex and Cinna Davis, 27 December 2026

This extends the global comparison in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SINE.md>. A rescaling of the sine makes it possible to use a stronger determinant estimate. The endpoint radius $`R`$ is the unique solution of

```math
 0\lt R\lt\pi/2,\qquad R\tan R=\pi/3 .
```

**Theorem.** Let $`D`$ be a closed spherical disk of geodesic radius $`0\lt r\le R`$ on the unit sphere. Suppose a smooth compact connected Riemannian surface $`M`$ has boundary diffeomorphically identified with $`\partial D`$ and

```math
 d_M(x,y)\ge d_D(x,y)\qquad(x,y\in\partial M).
```

Then $`|M|\ge 2\pi(1-\cos r)`$, with equality only for an isometry extending the boundary identification. The surface may have any topology and need not be orientable. The same lower bound holds for inscribed Riemannian mass of real rectifiable currents with the isometric boundary, as detailed in Section 4.

This is a partial result for <https://github.com/1337isnot1337/solved-conjectures/issues/3035>. In particular it proves the hemisphere comparison if the filling contains an unchanged round outer collar down to radius $`R`$, by the great circle argument in the earlier note. The interval of radii from $`R`$ to the hemisphere is still an obstruction to this approach.

## 1. The rescaled projection

Let $`b=\pi/(2R)`$, so $`\tan R=2b/3`$. Take the pole to be the center, let $`D_R^\circ`$ denote the open disk of radius $`R`$, and write $`z`$ for height. For $`p\in D_R^\circ`$ and an equatorial label $`n`$, put

```math
 F_n=\arcsin(p\cdot n),\qquad v_n=\nabla F_n,\qquad
 \lambda_n=\frac{z}{1-(p\cdot n)^2}.
```

For a continuous odd profile $`f`$ on the equator with $`\|f\|_\infty\lt R`$ define

```math
 u_n=\frac{\sin(b f_n)-\sin(b F_n)}{b\cos(b F_n)},\qquad
 w_n=\frac{\cos(b f_n)}{\cos(b F_n)},\qquad
 B(p,f)=\int\lambda_n u_n v_n\,dn ,
```

using equatorial probability measure $`dn`$. We will show that $`B(p,f)=0`$ determines exactly one point $`p=P(f)`$ in $`D_R^\circ`$.

Rotate so $`p=(a,0,z)`$. In the frame $`((z,0,-a),(0,1,0))`$ the vector $`v_n`$ is the normalization of $`(z\cos t,\sin t)`$ when $`n=(\cos t,\sin t,0)`$. Its angle $`\phi`$ satisfies

```math
 d\phi=\lambda_n\,dt,\qquad \tau=\tan F_n=k\cos\phi,\qquad k=a/z\lt 2b/3.
```

Write brackets for uniform probability average in $`\phi`$. At a zero, $`\langle u v\rangle=0`$. Put $`c=b\tan(b F_n)`$. In this calculation $`v=v_n`$. The identities

```math
 \nabla u=(c u-1)v,\qquad
 \nabla v=-\tau(I-v\otimes v),\qquad
 \nabla\log\lambda_n=\nabla\log z+2\tau v
```

give

```math
 M=-\nabla_p B=\tfrac12 I-\langle(3\tau+c)u\,v\otimes v\rangle. \tag{1}
```

The terms with $`\langle u v\rangle`$ and $`\langle \tau u\rangle`$ vanish. Below $`M`$ in a matrix equation denotes this derivative matrix.

## 2. A determinant bound

Set $`G=\langle w^2 v\otimes v\rangle`$, which is positive definite. The identity $`w^2=1-2c u-b^2 u^2`$ cancels all terms involving $`c`$ in

```math
 H=2M-G=\left\langle (1+b^2u^2-6\tau u)\,v\otimes v\right\rangle. \tag{2}
```

We claim that $`H`$ is positive definite and $`4\det H\ge1`$, strictly if $`u\ne0`$.

Indeed, put $`h=b u`$, $`V=\langle h^2\rangle`$ and $`h_j=\langle h e^{ij\phi}\rangle`$. The function $`h`$ is real, $`h(\phi+\pi)=-h(\phi)`$, and $`h_1=0`$. Thus $`V=2\sum_{j\ge3,\ j\ {\mathrm{odd}}}|h_j|^2`$. Since positive and negative frequencies have a gap around zero,

```math
 |\langle h^2 e^{2i\phi}\rangle|
 \le 2\sum_{j\ge3,\ j\ {\mathrm{odd}}} |h_j|\,|h_{j+2}|
 \le \sqrt{V(V-2|h_3|^2)} .
```

These formulas hold by the Fourier inner product formula in $`L^2`$. The trace of $`H`$ equals $`1+V`$. Its eigenvalue difference has magnitude

```math
 \begin{aligned}
 \left|\langle h^2 e^{2i\phi}\rangle-\frac{3k}{b}h_3\right|
 &\le \sqrt{V(V-2|h_3|^2)}+\frac{3k}b|h_3|
 \\ &\le \sqrt{V\left(V+\frac{9k^2}{2b^2}\right)}
 \le\sqrt{(1+V)^2-1}.
 \end{aligned}
```

Here $`\langle u\cos\phi\,e^{2i\phi}\rangle=u_3/2`$. The penultimate step is Cauchy–Schwarz, and the last is strict if $`V>0`$. This proves the claim.

In particular $`M=(G+H)/2`$ is positive definite. In dimension two the determinant inequality for sums of positive definite matrices gives

```math
 4\det M\ \ge\ (\sqrt{\det G}+\sqrt{\det H})^2
 \ \ge\ 4\sqrt{\det G}\sqrt{\det H}\ \ge\ 2\sqrt{\det G}. \tag{3}
```

For the first inequality apply arithmetic and geometric means to the eigenvalues of $`G^{-1/2}H G^{-1/2}`$.

If the input profile varies on a Euclidean tangent plane with coordinate gradients $`\xi_n`$ satisfying $`|\xi_n|\le1`$, the projection derivative $`A`$ at this zero obeys

```math
 M A=\langle w v \xi_n^*\rangle .
```

The two entries of $`G^{-1/2}wv`$ are orthonormal as functions of the label. Bessel's inequality therefore gives

```math
 2|\det(G^{-1/2}MA)|\le |G^{-1/2}MA|_{\mathrm{HS}}^2
 \le \langle|\xi_n|^2\rangle\le1.
```

By (3), $`|\det A|\le1`$. Equality requires $`u=0`$.

## 3. Existence, uniqueness and boundary continuity

At each zero (1) is invertible with positive determinant. In a smooth oriented trivialization of the tangent bundle on the disk, each zero has index one. On circles tending to radius $`R`$ the radial component of $`B`$ is strictly negative, uniformly in the radial direction for each fixed bound $`\|f\|_\infty\le r_0\lt R`$. To see this, use the original angle $`t`$ measured from the outward radial direction. The integrand has period $`\pi`$, so take $`|t|\le\pi/2`$. The weight $`\lambda_n`$ is bounded above and away from zero and the radial component of $`v`$ is nonnegative. Near $`t=0`$ this component is bounded below by a positive constant. With $`s`$ the radius of $`p`$, for small $`|t|`$ and $`s`$ close to $`R`$,

```math
 \sin(b f_n)-\sin(b F_n)\le -c_0,\qquad
 0\lt\cos(b F_n)\le C(R-s+t^2).
```

The constants can be chosen uniformly, since $`F_n=\arcsin(\sin s\cos t)`$ and $`R\lt\pi/2`$. The radial integral in this interval tends to minus infinity. The integrand off the interval stays bounded. Thus all zeros lie in a compact subdisk and their indices sum to one by the winding number of the inward field on its boundary. This proves existence and uniqueness.

On a compact subdisk the equation is smooth in $`p`$ and in the input $`(\sin(b f_n))_n\in L^2(dn)`$. The implicit function theorem gives a smooth local branch. By uniqueness it computes the projection on nearby profiles. The projection is Lipschitz in the sup norm on each set $`\|f\|_\infty\le r_0\lt R`$. Indeed the uniform subdisk bound gives bounded coefficients and (2) gives a uniform bound for $`M^{-1}`$ by positivity and the trace bound for $`H`$ on this subdisk. Integrate the differential along segments.

For $`q\in D_R^\circ`$ we have $`P(F(q))=q`$. If $`q\in\partial D_R`$ and profiles from the open range converge uniformly to $`F(q)`$, the projections converge to $`q`$. First, there is no interior zero for $`F(q)`$. More generally, at an interior zero with input $`F(q)`$, take a tangent vector at $`p`$ whose horizontal coordinates equal those of $`q-p`$. Pairing the equation with this vector gives an integral of nonnegative terms, strictly positive unless $`p=q`$, by strict monotonicity of the sine on the scaled interval. Second, a boundary limit different from $`q`$ has radial direction $`n_0`$ with $`F_{n_0}(q)\lt R`$. The preceding radial divergence argument works in a neighborhood of this direction using only the upper bound on $`f_n`$ there. This excludes that limit.

## 4. Comparison of fillings

For $`M`$ in the theorem take

```math
 g_n(x)=\inf_{y\in\partial M}\{F_n(y)+d_M(x,y)\},\qquad
 f_n^0(x)=\tfrac12(g_n(x)-g_{-n}(x)).
```

These are continuous in the label and 1-Lipschitz in the point. Their boundary values are the prescribed $`F_n`$, and $`|f_n^0|\le r`$. To handle the endpoint as well, clip $`f_n^0(x)`$ to the interval with endpoints $`\pm\max(0,R-d_M(x,\partial M))`$. The resulting $`f_n`$ remains 1-Lipschitz as a maximum and minimum of 1-Lipschitz functions, with oddness and boundary values preserved. Its sup norm in the labels is strictly below $`R`$ at every interior point.

By Section 3 the map $`p=P(f)`$ on the interior extends continuously by the given boundary identification. It is locally Lipschitz in the interior. Differentiating the equation with the Hilbert-space input $`(\sin(b f_n))_n`$ gives the derivative of Section 2 almost everywhere, by scalar differentiation and Fubini. Thus the absolute Jacobian is at most one, with equality only if $`f=F(p)`$.

The boundary degree modulo two covers $`D^\circ`$. The area formula on a countable exhaustion of the interior now gives $`|D|\le |M|`$. At equality the open preimage of the complement of $`D`$ must be empty, the absolute Jacobian is one almost everywhere and the multiplicity is one almost everywhere in $`D`$. By continuity $`f=F(p)`$ throughout. The map $`F`$ preserves spherical distances in the sup norm by extending the minimizing arc to the equator, so $`p`$ is 1-Lipschitz globally. Its differential is isometric almost everywhere. Section 7 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SIMPLE.md> proves that such a map is an isometry.

For a compactly supported real rectifiable two-current $`T`$ in a metric space, suppose its boundary is the oriented integration current of an isometric copy of the circle with distances inherited from $`D`$. Choose $`0\lt r'\lt r`$ and use the profiles of the smaller circle at the same longitudes as prescribed data on the original one. Indeed spherical distances between points at fixed longitudes increase with radius on this interval. The same two infima on the ambient metric space now give $`\|f^0\|_\infty\le r'\lt R`$. The projection is globally Lipschitz without clipping. By constancy in a plane chart the projected current is integration over the smaller disk. In the Euclidean frame of the largest inscribed ellipse at each metric tangent plane the coordinate gradients have length at most one. The chart justification is as in Section 4 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/PROJECTION.md>. Therefore the Jacobian bound and the area formula with absolute multiplicities give

```math
 M_{\mathrm{ir}}(T)\ge 2\pi(1-\cos r').
```

Letting $`r'`$ tend to $`r`$ proves the mass assertion. No rigidity assertion for real currents or optimality claim for $`R`$ is made.

A separate OpenAI Codex session checked this proof. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
