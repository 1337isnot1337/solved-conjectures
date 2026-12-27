# A global projection and the quadratic filling estimate

This note extends the projection used in the spherical cap proof to the whole injective hull of the circle. It gives the exponent two in the mass inequality of Züst's Theorem 1.2 at <https://arxiv.org/abs/2104.04498v2>. Peng and Wu identify this endpoint as undecided by their rational-chain construction at <https://doi.org/10.5281/zenodo.25225595>. Their examples rule out a smaller order of error in general.

This is an auxiliary question for <https://github.com/1337isnot1337/solved-conjectures/issues/3035>. A quadratic error still permits fillings with area below the hemisphere. The argument uses a new comparison map and does not estimate the comass of Züst's particular two-form.

## Result

Write $`H`$ for the closed upper unit hemisphere, $`\Gamma`$ for its equator, and $`z`$ for the height coordinate. Let a metric space $`X`$ contain an isometric copy of $`H`$ carrying its oriented integration current $`S`$. Let $`T`$ be a compactly supported real rectifiable two-current in $`X`$ with $`\partial T=\partial S`$. Write $`M_{\mathrm{ir}}`$ for inscribed Riemannian mass. Put

```math
 h=\sup_{x\in\mathop{\mathrm{spt}}T}d_X(x,H),\qquad
 L=\frac{8}{\pi},\qquad k=\frac{3}{\pi}(1+L).
```

Suppose $`T`$ agrees with $`S`$ on the part of $`H`$ with $`z\lt c`$, for $`0\le c\lt 1`$. Agreement means equality of the current restrictions to that Borel set. In particular $`c=0`$ requires no agreement. Then

```math
 M_{\mathrm{ir}}(T)\ \ge\
 2\pi\left[1-\int_c^1(1-z^2)
   \min\left\{\frac14,\frac{k^2h^2}{z^2}\right\}\,dz\right]. \qquad (1)
```

With a fixed collar of spherical width $`r\in(0,\pi/2)`$, take $`c=\sin r`$. This gives

```math
 M_{\mathrm{ir}}(T)\ \ge\ 2\pi-
 2\pi k^2\frac{(1-c)^2}{c}\,h^2. \qquad (2)
```

Without a collar we get $`M_{\mathrm{ir}}(T)\ge 2\pi(1-kh)`$, since
$`\int_0^\infty\min\{1/4,k^2h^2/z^2\}\,dz=kh`$.

## 1. The projection equation

For each equatorial unit vector $`n`$ use the centered profile $`F_n(p)=\arcsin(p\cdot n)`$ of $`p\in H`$. Put

```math
 E=\{f:\Gamma\to\mathbb R:
     \mathop{\mathrm{Lip}} f\le1,\ f(-n)=-f(n)\}
```

with the supremum metric. Here the circle has its intrinsic metric. This is the centered model of the injective hull. The map $`F:H\to E`$ preserves distances because a great-circle segment inside the hemisphere extends to a semicircle with equatorial endpoints. The same statement on the rim follows from its circle distance.

Every $`f\in E`$ has $`|f|\le\pi/2`$. Equality at any label forces the function to be the corresponding equatorial profile, up to sign, by the Lipschitz bounds from two antipodes. In particular $`E_*=\{f\in E:\|f\|_\infty\lt\pi/2\}`$ is the complement of $`F(\Gamma)`$.

Let $`dn`$ be probability arclength. At an interior point $`p`$ put

```math
 v_n=\nabla F_n(p),\qquad \lambda_n=\frac{z}{1-(p\cdot n)^2},\qquad
 B(p,f)=\int \lambda_n(f_n-F_n(p))v_n\,dn.
```

We will solve $`B(p,f)=0`$ uniquely for $`f\in E_*`$. As in the fixed-cap argument, the measure $`\lambda_n\,dn`$ becomes uniform measure on the unit tangent directions $`v_n`$. In particular the second moment of the directions is $`I/2`$.

At a zero write $`u_n=f_n-F_n(p)`$ and define

```math
 M=-\nabla_p B=\frac12 I-C,\qquad
 C=\int u_n\nabla(\lambda_n v_n)\,dn
   =3\int \lambda_n u_n\tan(F_n)\,v_n\otimes v_n\,dn. \qquad (3)
```

In fact $`\nabla v_n=-\tan(F_n)(I-v_n\otimes v_n)`$ and
$`\nabla\log\lambda_n=\nabla\log z+2\tan(F_n)v_n`$. The terms containing $`\int\lambda_n u_nv_n\,dn`$ vanish. So does the term proportional to $`I`$, since $`\tan F_n=-\langle\nabla\log z,v_n\rangle`$. In particular $`C`$ is symmetric and trace free.

## 2. Positivity at every zero

Rotate so that $`p=(a,0,z)`$ with $`a=\sqrt{1-z^2}`$. Write $`n=(\cos t,\sin t,0)`$. In the frame $`((z,0,-a),(0,1,0))`$ let $`v=(\cos\phi,\sin\phi)`$ be the normalization of $`(z\cos t,\sin t)`$. Denote uniform averaging in $`\phi`$ by angle brackets. Then

```math
 \frac{dt}{d\phi}=\frac{z}{1-a^2\sin^2\phi},\qquad
 \frac{dF_n}{dt}=-a\sin\phi,\qquad
 \tan F_n=\frac{a}{z}\cos\phi.
```

Regard $`u`$ as a function of $`\phi`$. We have $`\langle u v\rangle=0`$, and almost everywhere

```math
 D=\frac{u'}z=\frac{f'(t)+a\sin\phi}{1-a^2\sin^2\phi},
 \qquad
 q=1+a\sin\phi\,D
   =\frac{1+a\sin\phi\, f'(t)}{1-a^2\sin^2\phi}.
```

Because $`|f'(t)|\le1`$, we have $`q\ge |D|`$ and $`q\ge 1/(1+a|\sin\phi|)\ge1/2`$. Integration by parts gives $`\langle q\rangle=1`$ and

```math
 M=\langle q\, v\otimes v\rangle . \qquad (4)
```

Indeed, in the derivative of $`\sin\phi\,v\otimes v`$ substitute
$`\sin\phi\,v'=\cos\phi\,v-(1,0)`$. After averaging against $`u`$ only $`3\cos\phi\,v\otimes v`$ remains, giving (3). Thus $`M\ge I/4`$.

Define $`m=|\langle q e^{2i\phi}\rangle|`$. By (4) the eigenvalues of $`M`$ are $`(1\pm m)/2`$. Since $`\langle D e^{i\phi}\rangle=0`$,

```math
 m=\frac a2|\langle D e^{3i\phi}\rangle|
  =\frac{3a}{2z}|\langle u e^{3i\phi}\rangle|
  \le a\min\left\{\frac12,\frac{3}{\pi z}\|u\|_\infty\right\}. \qquad (5)
```

The first bound uses $`\langle|D|\rangle\le1`$. For the second, choose the phase of a real cosine so that the absolute Fourier coefficient is its pairing with $`u`$, and use the mean $`2/\pi`$ of the absolute cosine.

## 3. Existence and the global Lipschitz bound

For fixed $`f\in E_*`$, the vector field $`B`$ points inward close to the equator. At $`p=(a,0,z)`$ the outward radial component is $`\langle u\cos\phi\rangle`$. As $`z\downarrow0`$ this tends to

```math
 \frac2\pi\left(f(1,0,0)-\frac\pi2\right)\lt0 .
```

For almost every fixed $`\phi`$, the label tends to the equatorial radial point or its negative according to the sign of $`\cos\phi`$, and $`F_n`$ tends to the corresponding signed value $`\pi/2`$. Dominated convergence is uniform in the radial point by the common Lipschitz bound. Thus all zeros lie in a compact interior disk with strictly inward field on its boundary. The sum of the indices is one, by the winding number of the inward field in a plane chart. Every zero has index one by (4), so there is exactly one. Call it $`P(f)`$.

The implicit function theorem gives a smooth local solution in the ambient space of continuous functions at each such input. At a solution,

```math
 dP_f(b)=M^{-1}\int\lambda_n b_n v_n\,dn .
```

The last integral has norm at most $`(2/\pi)\|b\|_\infty`$ by testing each unit direction. Thus $`\|dP_f\|\le L`$. Integrate on segments in the convex set $`E_*`$ and extend by continuity to $`E`$. This gives an $`L`$-Lipschitz map to $`H`$. It satisfies $`P(F(p))=p`$, first in the interior by uniqueness and then on the equator by continuity.

## 4. Area distortion

Map $`X`$ to $`E`$ by

```math
 f_n(x)=\tfrac12\big(d_X(x,-n)-d_X(x,n)\big).
```

This is 1-Lipschitz in the supremum metric and equals $`F`$ on $`H`$. Put $`p=P\circ f`$, a retraction onto $`H`$. For $`x\in\mathop{\mathrm{spt}}T`$ choose $`y\in H`$ at distance at most $`h`$ from $`x`$. Since $`F`$ is isometric,

```math
 \|f(x)-F(p(x))\|_\infty \le (1+L)h. \qquad (6)
```

At an approximate tangent plane of the rectifiable current use the inner product whose unit disk is the maximum-area ellipse inside the metric unit ball. Its area is the inscribed Riemannian normalization. In this frame each coordinate differential $`b_n=df_n`$ has norm at most one, because the metric norm is no larger than this Euclidean norm. At almost every point mapping into the open hemisphere, $`A=dp`$ satisfies

```math
 M A=\int\lambda_n v_n b_n^*\,dn .
```

For precision, work on a bi-Lipschitz parametrization of the rectifiable set by a measurable subset of the plane. At density points the scalar coordinate maps have approximate differentials bounded by the metric differential, simultaneously for almost every label by Fubini. The projection equation may be differentiated there using the Hilbert-valued map to $`L^2(dn)`$. The local implicit function theorem works on that space as well, since the equation tests only smooth label functions on interior caps. Coordinatewise McShane extensions in the parametrizing plane, taken over a countable dense set of chart points for joint measurability and with a common Lipschitz constant, give an $`L^2`$-valued Lipschitz extension. Its differential has the scalar differentials as components almost everywhere, by testing against label functions and using Fubini. Restriction to density points gives the claimed identity. This avoids assuming differentiability of a map into the supremum norm.

The two components of $`\sqrt2 v_n`$ are orthonormal in $`L^2(\lambda_n\,dn)`$. Bessel's inequality and the two-dimensional determinant bound give

```math
 |\det(MA)|\le\tfrac12|MA|_{\mathrm{HS}}^2
  \le\tfrac14\int\lambda_n |b_n|^2\,dn\le\tfrac14 .
```

Since $`4\det M=1-m^2`$, (5) and (6) imply

```math
 \omega(z)|\det A|\le1,\qquad
 \omega(z)=1-(1-z^2)\min\left\{\tfrac14,k^2h^2/z^2\right\}. \qquad (7)
```

The two-dimensional Jacobian vanishes almost everywhere on the inverse image of the rim, by the area formula. The value assigned to the weight at zero is immaterial.

## 5. Passing to currents

Remove the common collar by subtracting its oriented integration current from both $`T`$ and $`S`$, obtaining $`T'`$ and $`S'`$. The former is the restriction of $`T`$ to the complement of the collar, so the mass of the removed part is exactly $`2\pi c`$ and $`\mathop{\mathrm{spt}}T'\subseteq\mathop{\mathrm{spt}}T`$. This argument also works when the agreement is specified only on the collar inside $`H`$. Extra sheets of $`T`$ close to the collar in $`X`$ cause no problem.

We have $`p_\# T'=S'`$. Indeed their difference is a two-cycle in a closed hemisphere, hence zero by the constancy theorem in a plane chart, or after stereographic projection of the closed hemisphere into the plane. By the area formula with absolute multiplicities, (7) implies

```math
 M_{\mathrm{ir}}(T')\ \ge\
 \int_H \omega(z)\,d\|p_\# T'\|
 =2\pi\int_c^1\omega(z)\,dz .
```

Here the target mass is ordinary Riemannian area with absolute multiplicities. The inequality follows chart by chart by integrating the weighted absolute Jacobian against the source multiplicity in the inscribed normalization. Cancellation after pushforward can only decrease the target mass. Adding the collar gives (1), and integrating $`z^{-2}-1`$ gives (2).

## References and status

The real-current hypotheses and the inscribed area convention are those of Roger Züst, Theorem 1.2 and Section 2.1, <https://arxiv.org/pdf/2104.04498v2>. The construction of Qian Peng and Peiwei Wu, <https://doi.org/10.5281/zenodo.25225595>, rules out any uniform error of order $`o(h^2)`$ for the general fixed-collar statement. No assertion about their construction is needed for the lower bound above.

OpenAI Codex developed this proof for Cinna Davis. A second OpenAI Codex session independently checked the argument on 27 December 2026. The review covers (1) and (2) and the projection construction. It does not certify priority or the Peng–Wu examples.
