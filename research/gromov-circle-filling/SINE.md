# Global area comparison for round caps of explicit radius

OpenAI Codex and Cinna Davis, 27 December 2026

Here is a case of the circle filling problem at <https://github.com/1337isnot1337/solved-conjectures/issues/3035> in which we can remove all closeness assumptions on the competitor. We use a projection defined by the sine of a distance profile. Its derivative has a favorable factor coming from the cosine of that profile.

**Theorem.** Put $`r_*=\arctan(2/\sqrt7)`$. Let $`D`$ be a round disk of geodesic radius $`0\lt r\le r_*`$ in the unit sphere. For any compact connected smooth Riemannian surface $`M`$ with boundary diffeomorphically identified with $`\partial D`$, suppose

```math
 d_M(x,y)\ge d_D(x,y)\qquad(x,y\in\partial M).
```

Then $`|M|\ge 2\pi(1-\cos r)`$, with equality only for an isometry extending the boundary identification. There is no condition on genus or orientability.

The estimate also holds for the inscribed Riemannian mass of real rectifiable currents filling the isometric boundary in an arbitrary metric space, as specified below. Thus it deals with a range of caps for which even a fractional mixture of sheets cannot improve the area. It does not give the sharp bound on a full hemisphere.

### Consequence for the equator

A surface filling the equator without shortcuts that contains the unchanged outer collar down to a cap of radius $`r\le r_*`$ has area at least $`2\pi`$. Here the collar has its round metric, and removing its interior and the equator leaves a surface with boundary the circle of radius $`r`$. Its boundary distances dominate those of the cap. Indeed the round minimizing segment between any two points of the inner circle extends in the two directions through the collar to antipodal points of the equator. A shortcut would shorten this semicircle. Adding back the collar of area $`2\pi\cos r`$ proves the assertion.

## 1. The sine projection

Write $`H`$ for the open upper unit hemisphere and $`z`$ for height. Put the center of $`D`$ at the pole. For equatorial unit vectors $`n`$, with uniform probability measure $`dn`$, write

```math
 F_n(p)=\arcsin(p\cdot n),\qquad
 v_n=\nabla F_n,\qquad
 \lambda_n=\frac{z}{1-(p\cdot n)^2}.
```

Take a real odd profile $`f`$ on the equator, meaning $`f(-n)=-f(n)`$, of Lipschitz constant at most one and $`\|f\|_\infty\lt\pi/2`$. For $`p\in H`$ put

```math
 x_n=\sin f_n,\quad
 u_n=\frac{x_n-\sin F_n(p)}{\cos F_n(p)},\quad
 w_n=\frac{\cos f_n}{\cos F_n(p)},\quad
 B(p,f)=\int\lambda_n u_n v_n\,dn .
```

We shall define $`P(f)`$ by the unique zero $`B(p,f)=0`$.

Rotate so that $`p=(a,0,z)`$ with $`a=\sqrt{1-z^2}`$. Write $`n=(\cos t,\sin t,0)`$. In the frame $`((z,0,-a),(0,1,0))`$ let $`v=(\cos\phi,\sin\phi)`$ be the normalization of $`(z\cos t,\sin t)`$. Then $`v=v_n`$ and

```math
 d\phi=\lambda_n\,dt,\qquad
 \tan F_n=\frac az\cos\phi .
```

Use angle brackets for uniform probability average in $`\phi`$. At a zero we have $`\langle u v\rangle=0`$. With $`\tau=\tan F_n`$, direct differentiation gives

```math
 M=-\nabla_p B=\tfrac12 I-4\langle \tau u\, v\otimes v\rangle . \tag{1}
```

In fact $`\nabla u_n=(\tau u_n-1)v_n`$, $`\nabla v_n=-\tau(I-v_n\otimes v_n)`$ and $`\nabla\log\lambda_n=\nabla\log z+2\tau v_n`$. The first moment makes $`\langle u v\rangle`$ and $`\langle\tau u\rangle`$ vanish. In particular $`M`$ has trace one.

### Positivity

We give a useful description of the angular derivative of $`u`$. Regard $`n`$ also as a vector in the horizontal plane and let $`n^\perp=(-\sin t,\cos t)`$. Almost everywhere set

```math
 Y=x n+\frac{dx}{dt} n^\perp,\quad
 Z=\left(\frac{Y_1-a}{z},Y_2\right),\quad
 q=1-\frac a z Z_1.
```

Since $`|df/dt|\le1`$, $`|Y|\le1`$. Writing $`v^\perp=(-\sin\phi,\cos\phi)`$, we have

```math
 Z=u v+u'v^\perp,\qquad u'=\frac{du}{d\phi}.
```

To check this, freeze $`Y`$ at a differentiability point. The function $`Y\cdot n`$ has the same value and first derivative there as $`x(t)`$. After subtracting $`a\cos t`$ and dividing by $`\cos F_n`$ we obtain $`Z\cdot v`$, with the same value and derivative as $`u`$. Furthermore

```math
 (z-a Z_1)^2-|Z|^2=1-|Y|^2,\qquad
 z-aZ_1=\frac{1-aY_1}{z}>0 .
```

It follows that $`q\ge |Z|/z`$ and hence $`q\ge 1/(1+a)`$. Integration by parts gives $`\langle Z\rangle=2\langle u v\rangle=0`$ and

```math
 \langle Z_1 v\otimes v\rangle
 =4\langle u\cos\phi\,v\otimes v\rangle .
```

Indeed use $`Z_1=u\cos\phi-u'\sin\phi`$ and $`\sin\phi\,v^\perp=\cos\phi\,v-(1,0)`$. Thus $`\langle q\rangle=1`$ and

```math
 M=\langle q\,v\otimes v\rangle\ge\frac{I}{2(1+a)} . \tag{2}
```

Let $`u_j=\langle u e^{ij\phi}\rangle`$ and let $`m`$ denote the difference of the two eigenvalues of $`M`$, larger minus smaller. Since $`u_1=0`$, (1) gives

```math
 m=|\langle q e^{2i\phi}\rangle|
   =\frac{2a}{z}|u_3|\le\frac a2,\qquad
 4\det M=1-m^2. \tag{3}
```

For the inequality, identify $`Z`$ with $`(u+i u')e^{i\phi}`$. Then $`\langle Z e^{2i\phi}\rangle=4u_3`$ and $`\langle|Z|\rangle\le z`$.

### Existence and derivative

At $`p=(a,0,z)`$ the outward radial component of $`zB`$ tends as $`z\downarrow0`$ to $`(x_{(1,0)}-1)/2`$. Indeed $`z/\cos F_n=\sqrt{1-a^2\sin^2\phi}`$, and for $`\cos\phi\ne0`$ the label tends to $`(1,0)`$ or its opposite according to the sign of $`\cos\phi`$. The limiting radial integrand is $`(x_{(1,0)}-1)\cos^2\phi`$ by oddness. The convergence of the averages is uniform in the radial point by the common label Lipschitz bound. Hence the field points strictly inward near the rim. Its zeros are confined to a compact disk, where their indices sum to one by the boundary winding number. Each zero is nondegenerate of index one by (2). This proves existence and uniqueness. Clearly $`P(F(p))=p`$.

The implicit function theorem gives, for a profile variation $`b`$,

```math
 M\,dP_f(b)=\langle w v b\rangle .
```

One has the two identities

```math
 w^2=1-2\tau u-u^2,\qquad
 \langle w^2\rangle=1-V,\qquad V=\langle u^2\rangle . \tag{4}
```

In particular (2) and Cauchy–Schwarz bound the derivative from the supremum norm to the spherical metric by $`2\sqrt2`$. Integrate along segments to obtain the Lipschitz bound on the convex domain of profiles.

## 2. Sharp Jacobian comparison in a cap

Let $`b_n`$ now be vectors of norm at most one in a Euclidean two-plane, representing differentials of the scalar coordinates of a profile map. For the differential $`A`$ of its projection, put

```math
 M A=\langle w v b_n^*\rangle,\qquad
 G=\langle w^2 v\otimes v\rangle,\qquad
 \nu=\langle w^2 e^{2i\phi}\rangle .
```

Bessel's inequality on the two entries of $`G^{-1/2}wv`$ gives $`|G^{-1/2}MA|_{\mathrm{HS}}^2\le1`$. These entries are orthonormal by definition and $`G`$ is positive definite since $`w>0`$. Thus

```math
 (1-m^2)|\det A|
 \le 2\sqrt{\det G}=\sqrt{(1-V)^2-|\nu|^2}. \tag{5}
```

We show that if $`a^2\le4/11`$, then $`|\det A|\le1`$, with equality possible only for $`V=0`$. This is immediate if $`m=0`$ by (5). Otherwise $`a>0`$ and the contributions of the two third harmonics satisfy

```math
 V_0=2|u_3|^2=\frac{z^2}{2a^2}m^2\ge\frac78 m^2 .
```

If $`V>m^2`$, (5) already gives the strict inequality. Assume $`V\le m^2`$ and put $`e=V/m^2-7/8\in[0,1/8]`$. Subtract the third harmonic pair from $`u`$, leaving squared norm $`E=V-V_0\le e m^2`$. Oddness and the zero first harmonic give

```math
 |\langle u^2 e^{2i\phi}\rangle|
 \le 2|u_3|\,|u_5|+E
 \le\sqrt{V_0 E}+E\le m^2(\sqrt e+e).
```

The squared third harmonic pair has no second harmonic. Its product with the remainder contributes to mode two only through mode five. By (4) the other contribution to $`\nu`$ is $`-(a/z)u_3`$, of magnitude $`m/2`$. Thus $`|\nu|^2\ge m^2/4-m^3(\sqrt e+e)`$.

Subtract the square of the right side in (5) from $`(1-m^2)^2`$ and divide by $`m^2`$. The result is bounded below by

```math
 \begin{aligned}
 2e-m(\sqrt e+e)+m^2\left(1-(7/8+e)^2\right)
 &\ge (2-m-2m^2)e-m\sqrt e+\frac{15}{64}m^2
 \\ &\ge \frac{13}{9}e-m\sqrt e+\frac{15}{64}m^2
 \\ &\ge \left(\frac{15}{64}-\frac9{52}\right)m^2>0.
 \end{aligned}
```

We used $`m\le a/2\le1/\sqrt{11}\lt1/3`$ from (3), then completed the square in $`\sqrt e`$. This proves the claim.

## 3. From profiles to area

For a competitor as in the theorem use the scalar extensions

```math
 g_n(x)=\inf_{y\in\partial M}\{F_n(y)+d_M(x,y)\},
 \qquad f_n(x)=\tfrac12(g_n(x)-g_{-n}(x)).
```

The boundary distance condition gives the correct boundary values. These functions are 1-Lipschitz in the point and in the label separately. For the label estimate use $`F_n(y)=\pi/2-d_{S^2}(n,y)`$. Also $`|f_n|\le r`$, since the unextended boundary values are in $`[-r,r]`$ and the same distance is added in the two infima.

Consequently $`p=P(f)`$ maps $`M`$ to $`H`$, is Lipschitz and takes the prescribed values on the boundary. The differential formula in Section 2 holds almost everywhere. For instance differentiate the projection equation using the Hilbert-valued map $`x\mapsto(\sin f_n(x))_n`$ in $`L^2(dn)`$. The equation is smooth in that variable at interior target points, and the scalar differential is $`\cos f_n\,df_n`$ almost everywhere by Fubini.

The image covers $`D`$ by boundary degree modulo two. At preimages of $`D`$ one has $`a\le\sin r_*=2/\sqrt{11}`$. Therefore

```math
 |D|\le \int_{p^{-1}(D)}|\det dp|\,dA_M\le |M|.
```

If the volumes agree, the preimage of the complement of $`D`$ is open and has zero area, hence is empty. The projection has absolute Jacobian one almost everywhere and multiplicity one almost everywhere on $`D`$. By the strictness statement, $`u=0`$ and hence $`f=F(p)`$ almost everywhere, and then everywhere by continuity. The map $`F`$ preserves distances in the supremum norm, by extending round geodesics to the equator. Thus $`p`$ is 1-Lipschitz, with isometric differential almost everywhere. The small-ball and harmonic-coordinate argument in Section 7 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SIMPLE.md> proves that it is an isometry.

### Real currents

Suppose a metric space $`X`$ contains the boundary with the distances inherited from $`D`$. Let a compactly supported real rectifiable two-current $`T`$ in $`X`$ have boundary the oriented integration current on this circle. Use the same profile formulas with $`X`$ in place of $`M`$ and the circle as the set of anchors in the infima. The projected current is the integration current of $`D`$, by the constancy theorem in a plane chart.

Use the Euclidean frame of the largest inscribed ellipse at each metric tangent plane. The scalar coordinate differentials have norms at most one in that frame. The differentiation on rectifiable charts is as in Section 4 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/PROJECTION.md>, using the sine coordinates in the Hilbert space. The Jacobian bound over $`D`$ and the area formula with absolute multiplicities give

```math
 M_{\mathrm{ir}}(T)\ge |D| .
```

This assertion is only a mass bound for currents. The equality rigidity above concerns Riemannian competitors. The radius $`r_*`$ is sufficient for the estimate, with no optimality claim. A different OpenAI Codex session checked this written proof. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
