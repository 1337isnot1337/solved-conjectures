# How close can two points of a distance-product maximizer be?

This gives an explicit lower bound of the kind requested in
[Eren, Problem 9.6](https://doi.org/10.5281/zenodo.23730135). It is a
partial result toward [Erdős 1045](https://www.erdosproblems.com/1045).
We do not assume that the polygon is regular or that its diameter graph
has a prescribed form. The estimates work for both parities.

## The bounds

Let $`n\ge3`$ and $`m=n-1`$. Maximize the product of all pair distances
of $`n`$ planar points of diameter at most two. From any one of the maximizing
points, list the distances to the others as
$`d_1\le\cdots\le d_m`$, with multiplicities. Then

```math
d_k\ge\frac{k}{8m}\qquad(1\le k\le m).
\tag{1}
```

For $`k\le m/2`$ the following is an additional bound,

```math
d_k\ge (4-4/\sqrt3)\frac{s}{1+s},
\qquad
s=\left(\frac{\pi k}{2e m}\right)^{4/3}.
\tag{2}
```

In particular every side at order 17 exceeds $`0.0199`$. The order
$`1/n`$ in (1) for the nearest neighbor is sharp up to constants, since
the perimeter is at most $`2\pi`$.

For any inclusion-maximal diameter-two completion $`K`$ of the points,
every boundary point of $`K`$ is within $`80/m`$ of a maximizing point.
Thus the upper and lower bounds on the scale of the spacing have the
same dependence on $`n`$. The constants are quite far apart.

The argument has three parts. Every vertex is the tip of an inscribed
lens. A change of variable sends the other tip to infinity and makes
the exterior into a sector. Jensen's formula in that variable counts
how many zeros of a Lagrange polynomial can be close to the vertex.
Finally an area estimate makes the sector angle approach $`\pi`$ quickly
enough to get (1).

## An inscribed lens

Write $`b=2-2/\sqrt3`$ and $`L=2b`$. Consider any compact convex set
containing the disk of radius $`b`$ centered at zero, with radial function
$`r`$ satisfying

```math
|\log r(\theta)-\log r(\phi)|\le a|\theta-\phi|,\qquad a>0.
```

After rotation, take the boundary point $`v=r(0)>0`$. The set contains

```math
\mathcal L=\{v-x+iy:x^2+y^2\le L(x-a|y|)\}.
\tag{3}
```

To prove this, take a point of (3) in polar coordinates of radius
$`\rho`$ and absolute angle $`\theta\in[0,\pi]`$. The lens lies in the disk
with diameter $`[v-L,v]`$, so $`\rho\le v`$. If $`\theta\ge\pi/2`$ then
$`\rho^2\le v(L-v)\le b^2`$ by the equation of this disk. We may therefore
assume $`\rho>b`$ and $`0\le\theta\lt\pi/2`$.

Put $`u=v/\rho\ge1`$, $`X=u-\cos\theta`$. Except at the tip, the
quantity $`X-a\sin\theta`$ is positive by (3). Since $`L/\rho\lt2`$,
the lens inequality gives

```math
F(u,\theta):= X^2+\sin^2\theta-2X+2a\sin\theta\lt0 .
```

For fixed $`u\ge1`$ the derivative in $`\theta`$ is
$`2((u-1)\sin\theta+a\cos\theta)\ge0`$ on this interval.
Along $`u=e^{a\theta}`$ the derivative is

```math
2\big((u-1)\sin\theta+a(u-1)(u-\cos\theta)\big)\ge0.
```

As $`F(1,0)=0`$, we cannot have $`\theta\ge(\log u)/a`$. Hence
$`\rho\lt v e^{-a\theta}\le r(\theta)`$, and the same comparison holds
at the negative angle. The tip belongs by hypothesis. This proves (3).

## Counting neighbors from the tip

Let the set just considered be $`K`$, a maximal diameter-two completion
of a maximizing configuration. Such a completion exists, every point
of the configuration is on its boundary, and each has a partner at
distance two, as in [Section 1 of the area argument](large-orders.md).
For any vertex $`v`$ the polynomial

```math
p(z)=\prod_{z_j\ne v}\frac{z-z_j}{v-z_j}
```

has $`p(v)=1`$ and $`|p|\le1`$ throughout $`K`$. Indeed we could replace $`v`$
by any point in $`K`$ without violating the diameter constraint.

Rotate about the chosen center as before. Use the variable

```math
\zeta=\frac{z-v}{z-v+L},\qquad
f(\zeta)=p\left(v+\frac{L\zeta}{1-\zeta}\right),
\qquad
\gamma=1+\frac{2}{\pi}\arctan a,\qquad \kappa=1/\gamma .
```

The lens maps to $`\mathop{\mathrm{Re}}\zeta\le-a|\mathop{\mathrm{Im}}\zeta|`$
on the Riemann sphere, by direct substitution, with $`v-L`$ going to
infinity. The complementary sector is $`|\arg\zeta|\lt\pi/(2\kappa)`$.
In the sector the branch $`w=\zeta^\kappa`$ taking positive values on
the positive ray maps onto the right half-plane. There we have

```math
\log |f(\zeta)|\le m\log\left|\frac{1+w}{1-w}\right|.
\tag{4}
```

Indeed $`f(\zeta)((1-w)/(1+w))^m`$ has a removable singularity at
$`\zeta=1`$. Its boundary modulus is at most one, including the limits
at zero and infinity. Apply the maximum modulus principle. On the
remaining angles simply use $`\log |f|\le0`$.

For $`0\lt t\lt1`$, expand the logarithms in (4) at $`|\zeta|=t`$ and
integrate over the sector. With the normalization of a full circular
mean this gives

```math
\begin{aligned}
\frac{1}{2\pi}\int_{-\pi}^{\pi}\log |f(te^{i\phi})|\,d\phi
&\le\frac{2m}{\pi\kappa}\sum_{j\ge0}
   \frac{(-1)^j t^{(2j+1)\kappa}}{(2j+1)^2}
\\ &\le\frac{2m}{\pi\kappa}t^\kappa .
\end{aligned}
\tag{5}
```

Here $`f`$ is holomorphic in the unit disk and $`f(0)=1`$.
By Jensen's formula the left side is the sum of $`\log(t/|\zeta_j|)`$
over zeros with $`|\zeta_j|\lt t`$. Zeros on the circle can be treated
by continuity. When $`d_k\lt L`$, at least $`k`$ of the zeros satisfy
$`|\zeta_j|\le d_k/(L-d_k)`$. The sum is therefore at least
$`k\log(t(L-d_k)/d_k)`$, also when this last expression is negative.
For $`1\le k\le m/2`$ take $`t^\kappa=\pi k/(2m)`$. We obtain

```math
d_k\ge L\,\frac{s_\gamma}{1+s_\gamma},
\qquad s_\gamma=\left(\frac{\pi k}{2e m}\right)^\gamma .
\tag{6}
```

This is automatic when $`d_k\ge L`$. The [circumcenter argument](proof.md)
gives the hypotheses of (3) with $`a=1/\sqrt3`$ for any such $`K`$,
so $`\gamma=4/3`$ proves (2).

## Using a wider lens at large orders

For $`m\ge272`$ the hypotheses of (3) can be met with

```math
a=\frac{1}{\sqrt3}\left(\frac{272}{m}\right)^{1/3}.
\tag{7}
```

Here we give the constants and explain why parity is immaterial.
Use [Sections 1–2 of the area argument](large-orders.md), taking $`P`$ to
be the convex hull. The comparison needed for the circular regularization
is only that the ordered product is at least $`n^n`$. This is true at every
order by comparison with roots of unity. The perimeter bound $`L(P)\le 2\pi`$ also holds at every order. In particular the leading coefficient
of the exterior map of $`P+n^{-1}\mathbb D`$ lies between $`1`$ and
$`1+1/n`$. The same coefficient estimate and parallel area formula give

```math
n\left(1-\frac{\mathop{\mathrm{area}}(P)}{\pi}\right)
\le \left(2\sqrt{1+1/n}+1/\sqrt n\right)^2+2+1/n
\lt 6.27 .
```

Use the center with zero first harmonic in the support function
$`1+F`$ of $`K`$. Write $`d\sigma=d\theta/(2\pi)`$. Since $`K`$ contains
$`P`$, the support area identity and the absence of frequencies of
absolute value below three in $`F`$ give

```math
\int |F'|^2\,d\sigma\le\frac{9}{8}\frac{6.27}{n},\qquad
\|F\|_\infty\le\sqrt{\frac{6.27}{2n}}\lt0.108,
\qquad \|F''\|_\infty\le 1.108 .
```

The last estimate uses $`0\le 1+F+F''\le 2`$. At antipodal extrema of
$`F'`$ the Lipschitz bound supplies two disjoint triangular lower bounds
for $`|F'|`$, as in the area argument. Thus

```math
\|F'\|_\infty^3\le\frac{3\pi}{2}(1.108)\frac{9}{8}\frac{6.27}{n}.
```

The inradius about this center is at least $`0.892>b`$. The absolute
logarithmic slope of the radial function is at most
$`\|F'\|_\infty/0.892`$, since the normal and tangential coordinates of
the contact point in its support frame are $`1+F`$ and $`F'`$. This applies
at differentiable radial angles, which suffices by Lipschitz continuity.
Now

```math
\frac{3\pi}{2}(1.108)\frac{9}{8}\frac{6.27}{0.892^3}
\lt\frac{272}{3\sqrt3},
```

so (7) follows.

## A constant independent of the order

Take $`C=2e/\pi`$ and $`x=k/m\le1/2`$. From (6),

```math
\frac{Lx}{d_k}\le C^\gamma x^{1-\gamma}+x .
\tag{8}
```

For $`m\le272`$ put $`\gamma=4/3`$. For larger $`m`$ take $`\gamma`$
from (7) and the sector formula. The right side of (8) is convex in $`x`$.
If $`1/272\le x\le1/2`$ it is largest for $`\gamma=4/3`$ and bounded
by its maximum at these two endpoints, which is below $`13.52`$.

For $`m>272`$ it therefore suffices to check the endpoint $`x=1/m`$
as well. Here $`C^\gamma m^{\gamma-1}`$ decreases with $`m`$.
Indeed the derivative of $`(\arctan a)\log(Cm)`$ with respect to $`\log m`$
is

```math
\arctan a-\frac{a\log(Cm)}{3(1+a^2)}\lt0
```

since $`a^2\le1/3`$ and $`\log(Cm)>4`$. This handles the last endpoint
by comparison at $`m=272`$. Since $`8L>13.52`$, (1) follows for
$`k\le m/2`$. For larger $`k`$ use (2) at $`\lfloor m/2\rfloor`$, whose
ratio to $`m`$ is at least $`1/3`$. This gives $`d_k>1/8`$.

## Covering the boundary

Take any $`z\in\partial K`$, let $`D`$ be its distance to the closest node,
and assume $`D>0`$. Order the node distances to $`z`$ as $`r_0\le\cdots\le r_m`$.
Use a nearest node as the reference vertex in (1). The triangle inequality
gives $`r_j\ge\max(D,j/(8m)-D)`$, since at least $`j`$ other nodes are
within $`r_j+D`$ of that vertex.

There is a partner $`w\in K`$ at distance two from $`z`$. As in the
[gap estimate by interpolation](thousand.md), take $`q=1+\lfloor m/7\rfloor`$
and

```math
\xi(u)=\frac{u-w}{z-w},\qquad
p_*(u)=\left(\frac{1+\xi(u)+\cdots+\xi(u)^{q-1}}{q}\right)^7 .
```

This polynomial has degree at most $`m`$, is one at $`z`$ and satisfies
$`|p_*(u)|\le (4/(q|u-z|))^7`$ elsewhere on $`K`$ by geometric summation.
Interpolate at all nodes using the Lagrange bounds above. With $`y=mD`$
we obtain

```math
\begin{aligned}
1&\le\sum_{j=0}^m\left(\frac{4}{q r_j}\right)^7
\\ &\le\left(\frac{28}{y}\right)^7
\left(1+\int_0^\infty \max(1,t/(8y)-1)^{-7}\,dt\right)
=\left(\frac{28}{y}\right)^7(1+52y/3).
\end{aligned}
```

The last expression decreases and is below one at $`y=80`$, as claimed.
The [rational check](check_separation.py) verifies the numerical
inequalities in this proof.
