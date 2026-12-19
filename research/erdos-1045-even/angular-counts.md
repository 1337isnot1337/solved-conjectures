# Arc counts from the excess in logarithmic energy

**Lemma.** Suppose $`n\ge100000`$, the points $`z_i`$ are on the boundary of their convex hull $`K`$, the diameter is at most two, and their ordered product of distances is at least $`n^n`$. There is a choice of origin for which

```math
(1-0.009)\mathbb D\subseteq K\subseteq(1+0.009)\mathbb D,\qquad
\left|\frac{\#\{i:\arg z_i\in J\}}n-\frac{|J|}{2\pi}\right|\le0.0105
```

for every circular arc $`J`$ with any choice of endpoint conventions. Here $`\mathbb D`$ is the closed unit disk.

We give details to keep the constants independent of any unspecified large-order qualifier. The circular smoothing and square root of the exterior derivative come from [Hu, `2, especially Lemmas 2.2–2.3](https://github.com/Rogerhu12/Erdos1045/blob/main/paper/Erdos1045.pdf). The quantitative steps below use a coefficient estimate and an angular test for the energy difference.

## 1. Comparing two probability measures

Write $`I(\rho)=\iint\log|z-w|\,d\rho(z)d\rho(w)`$. Put $`t=1/n`$ and $`E=K+t\mathbb D`$. Let $`\mu`$ be the average of the uniform probability measures on the circles of radius $`t`$ centered at the $`z_i`$. The circle-mean formula gives self-energy $`\log t`$ on each circle and mutual energy at least $`\log |z_i-z_j|`$ for distinct circles, also when they intersect. Therefore $`I(\mu)\ge0`$.

Take the conformal map from the exterior of the unit disk onto the exterior of $`E`$, normalized at infinity as

```math
\Phi(w)=cw+b_0+f(w),\qquad c\gt0,\qquad f(\infty)=0 .
```

It extends continuously and bijectively on the boundary by the Jordan boundary theorem. For $`r\gt1`$ let $`\nu_r`$ be the image of uniform angular probability on $`|w|=r`$. Its logarithmic potential is $`\log(cr)`$ throughout the bounded region enclosed by this image curve, including the curve. Indeed for an interior point $`z`$ apply the mean-value formula to the log modulus of $`\zeta(\Phi(r/\zeta)-z)`$, analytic and nonzero on the closed unit disk with value $`cr`$ at zero. Boundary values follow by continuity of the log potential of a smooth curve with smooth density.

We use the zero-mass Dirichlet estimate

```math
\left|\int U\,d\sigma\right|^2
\le -I(\sigma)\,\frac1{2\pi}\int_{\mathbb R^2}|\nabla U|^2 ,
\qquad \sigma=\mu-\nu_r. \tag{1}
```

To see it, for smooth compactly supported signed densities of mass zero, set $`V=\log|\cdot|*\sigma`$. Then $`\Delta V=2\pi\sigma`$, $`V=O(|z|^{-1})`$ and $`\nabla V=O(|z|^{-2})`$ at infinity. Integration by parts gives $`\int |\nabla V|^2=-2\pi I(\sigma)`$ and the result by Cauchy–Schwarz. This argument applies to the bounded continuous finite-energy tests below, which are piecewise smooth with harmonic extensions and have a constant limit at infinity. Equivalently, subtract that constant, cut off at large radius and approximate in the Dirichlet norm. Mollify the signed measure to pass to the stated case. Its potential is continuous, so the double mollification of that potential converges uniformly on the compact support and the energies converge. In particular $`I(\sigma)\le0`$.

By the constant potential,
$`I(\sigma)=I(\mu)-\log(cr)`$. Thus $`c\ge1`$ on letting $`r\downarrow1`$. Put $`\nu=\Phi_*(d\theta/(2\pi))`$ on the boundary (the pushforward under $`\theta\mapsto\Phi(e^{i\theta})`$). Taking the limit in (1) bounds the square of the discrepancy of any such test between $`\mu`$ and $`\nu`$ by $`\log c`$ times its normalized Dirichlet integral.

## 2. A uniform estimate for the boundary map

Let $`P`$ be the perimeter of $`E`$, at most $`2\pi(1+1/n)`$ by the width formula. Expand the analytic square root at infinity as

```math
\sqrt{\Phi'(w)/c}=1+g(w),\qquad g(w)=\sum_{j\ge2}g_j w^{-j}.
```

There is no term of degree $`-1`$ since the derivative of the Laurent series has none. The square root exists because the exterior including infinity is simply connected and the derivative does not vanish. By Parseval,

```math
1+\sum_{j\ge2}|g_j|^2 r^{-2j}
=\frac{\mathrm{length}(\Phi(r e^{i\theta}))}{2\pi c r}.
```

The numerator has upper limit at most $`P`$ as $`r\downarrow1`$. Indeed $`\Phi(re^{i\theta})`$ equals the Poisson average at radius $`1/r`$ of the boundary values plus $`c(r-r^{-1})e^{i\theta}`$, by its Fourier modes. The average has variation at most $`P`$. Thus $`1\le c\le1+1/n`$ and $`\sum |g_j|^2\le1/n`$.

Integrate $`f'=c(2g+g^2)`$ term by term. Uniformly for $`|w|\ge1`$ this gives

```math
|f(w)|\le c\left(\frac{2\pi}{\sqrt{6n}}+\frac{\pi}{n}\right).
```

The linear term uses Cauchy–Schwarz and $`\sum_{k\ge1}k^{-2}=\pi^2/6`$. The quadratic term is bounded by $`c\sum_{i,j\ge2}|g_i g_j|/(i+j-1)`$. For clarity, put $`p=i-1,q=j-1`$, bound the kernel by $`1/(p+q)`$, and use

```math
2|g_i g_j|\le |g_i|^2\sqrt{p/q}+|g_j|^2\sqrt{q/p},
\qquad
\sum_{q\ge1}\frac{\sqrt{p/q}}{p+q}
\le\int_0^\infty\frac{\sqrt{p/x}}{p+x}\,dx=\pi.
```

This gives absolute convergence also on the boundary. Use $`b_0`$ as origin from now on. The boundary displacement from $`e^{i\theta}`$ is bounded by

```math
(c-1)+\|f\|_\infty\lt 0.0082 .
```

Comparison of support functions now bounds $`E`$ between concentric disks of radii $`1\pm0.0082`$. Subtract $`1/n`$ from the supports to bound $`K`$. The points lie on its boundary, so their radii, all circles of $`\mu`$, and the support of $`\nu`$ lie in the annulus $`1-0.009\le |z|\le1+0.009`$. The angular displacement of a point on the image curve from its parameter is at most $`\arcsin(0.0082)\lt0.009`$. The angular displacement on a small circle from its center is at most $`\arcsin(1/(0.991n))\lt0.00002`$.

## 3. An explicit test on an arc

Write $`a=0.006`$, $`\beta=0.00002`$. Enlarge the arc $`J`$ at each end by $`\beta`$. Use an angular function $`F`$ equal to one there, descending linearly to zero over a further $`a`$ on each side, and zero elsewhere. If the enlarged arc with both ramps is longer than the full circle, the desired upper bound follows just from total mass. On the annulus put $`U(z)=F(\arg z)`$, extending harmonically into the inner disk and the exterior, bounded at infinity. This test majorizes all the small circles whose centers have arguments in $`J`$ in the sense that it is identically one on them and nonnegative everywhere.

If $`F_k`$ are the complex Fourier coefficients, the normalized Dirichlet energy of the two harmonic extensions together is $`4\sum_{k\ge1}k |F_k|^2`$, by the individual disk modes and inversion. Integration of the two ramps gives

```math
|F_k|\le\frac1{\pi k}\min\left(1,\frac{2}{ka}\right).
```

The annulus contributes $`\log(1.009/0.991)/(\pi a)`$ because $`\int_0^{2\pi}|F'|^2=2/a`$. Splitting the Fourier sum at $`m=334`$, we obtain the upper bound

```math
\frac4{\pi^2}\left(1+\log m+\frac2{a^2m^2}\right)
+\frac{\log(1.009/0.991)}{\pi a}\lt4.
```

Each positive superlevel arc of $`F`$ has its uniform probability increased by at most $`0.009/\pi`$ when evaluated on $`\nu`$, by the angular displacement. Integrating over the levels and applying (1) in the limit gives

```math
\frac{\#\{i:\arg z_i\in J\}}n
\le\int U\,d\mu
\le\frac{|J|}{2\pi}+\frac{\beta+a/2+0.009}{\pi}
+\frac{2}{\sqrt n}
\lt\frac{|J|}{2\pi}+0.0105 .
```

Here $`\log c\le 1/n`$. Apply the upper bound to the complement for the reverse inequality. Open and closed ends can also be obtained by one-sided limits. This proves the lemma.

[Return to the second variation](tree-instability.md).
