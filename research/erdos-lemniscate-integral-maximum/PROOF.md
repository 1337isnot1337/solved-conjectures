# The maximum of Erdős’s area integral on a polynomial lemniscate

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the answer

For a monic complex polynomial $`P`$ of degree $`n\ge1`$, put

```math
E(P)=\{z\in\mathbb C:|P(z)|\le1\},\qquad
I(P)=\int_{E(P)} |P(z)|\,dA(z),
```

where $`dA`$ denotes planar area. In §5 of *Extremal problems on polynomials* (1976), P. Erdős asks when $`I(P)`$ is largest and smallest among polynomials of fixed degree with $`E(P)`$ connected. He suggests $`z^n`$ for the maximum. See the definition on p. 347, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=1>, and the question across pp. 351–352, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=5> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=6>.

**Theorem 1.** For every $`n\ge2`$ there is a unique radius $`a_n\in(0,1)`$ such that the complete list of maximizers is

```math
\boxed{P(z)=(z-c)^n+b,\qquad c,b\in\mathbb C,\quad |b|=a_n.}
```

The maximum and all equality cases are unchanged if we drop connectedness. In degree one every monic polynomial gives $`2\pi/3`$. The general minimum with connectedness remains open here.

For the exact value, write $`q=1/n`$, $`\alpha=2q`$, $`D=\{u:|u|\le1\}`$ and $`\Phi(u)=q|u|^{\alpha-2}`$. For real $`a\ge0`$ define

```math
\begin{aligned}
A(a)&=\frac1\pi\int_D \Phi(u-a)\,dA(u),
\\ J(a)&=\frac1\pi\int_D |u|\,\Phi(u-a)\,dA(u),
\\ B(a)&=\frac1\pi\int_0^{2\pi}\Phi(e^{i\theta}-a)\,d\theta\qquad(a\ne1).
\end{aligned}
```

Then $`a_n`$ is the unique solution in $`(0,1)`$ of $`(1+\alpha)J(a)=B(a)`$, and

```math
\max I(P)=\pi J(a_n)
=\frac1{n+2}\int_0^{2\pi}|e^{i\theta}-a_n|^{2/n-2}\,d\theta .
\tag{1}
```

The roots form a regular $`n`$-gon of radius $`a_n^{1/n}`$. The center and orientation are arbitrary. We first show directly why moving the roots apart improves on the monomial. The main step in passing from regular polygons to arbitrary roots is a representation of the image of planar area as a probability mixture.

## 2. A counterexample in every degree

Take $`n\ge2`$ and $`P_a(z)=z^n-a`$ with $`0<a<1`$. Every segment from 0 to a point of $`E(P_a)`$ lies in that set, since $`P_a(tz)=(1-t^n)(-a)+t^nP_a(z)`$ for $`0\le t\le1`$.

Under $`z\mapsto z^n`$ the $`n`$ inverse Jacobians at $`u\ne0`$ add up to $`\Phi(u)`$. Thus $`I(P_a)=\pi J(a)`$ by reflection, and polar integration gives $`A(0)=1`$, $`J(0)=2/(n+2)`$. Define the area loss at height $`t>0`$ by

```math
L_a(t)=t^\alpha-\frac{|\{z:|P_a(z)|\le t\}|}{\pi}
=t^\alpha\big(1-A(a/t)\big).
```

Here $`|\cdot|`$ on a planar set means area. Among disks of a given radius the one centered at 0 has the largest integral of $`\Phi`$. Moving it removes and adds pieces of equal area, and the removed piece has larger density. Thus $`L_a(t)\ge0`$ at every height.

To compare different heights we need just the signs of the coefficients in $`1-A(a)`$. In the integral for $`A(a)`$, translate the disk to $`D-a`$, leaving $`\Phi`$ fixed. For $`0<a<1`$ a neighborhood of the singularity stays inside the disk. Only the boundary contributes to the derivative, with outward normal speed $`-\cos\theta`$. Hence

```math
h(a):=-A'(a)=\frac q\pi\int_0^{2\pi}
  \cos\theta\,|e^{i\theta}-a|^{2q-2}\,d\theta.
```

Equivalently one may first replace $`\Phi`$ near 0 by a smooth function, since this changes the integral by a constant for all nearby shifts. Put $`c_0=1`$, $`c_j=\prod_{k=1}^j(1-q/k)`$. Multiply the absolutely convergent series $`(1-ae^{i\theta})^{q-1}=\sum_{j\ge0}c_j a^j e^{ij\theta}`$ by its conjugate. The first and constant Fourier modes give

```math
h(a)=2q\sum_{j\ge1}c_{j-1}c_j a^{2j-1},\qquad
B(a)=2q\sum_{j\ge0}c_j^2 a^{2j}.
\tag{2}
```

Integrating the first series gives, for $`t>a`$,

```math
L_a(t)=q\sum_{j\ge1}\frac{c_{j-1}c_j}{j}a^{2j}t^{\alpha-2j}.
\tag{3}
```

The coefficient $`q c_{j-1}c_j/j`$ equals $`(nj-1)\binom{1/n}{j}^2`$. The corresponding unweighted area series at the petal level $`a=t=1`$ appears in A. Rehouma, equations (34)–(36), <https://arxiv.org/pdf/2506.00663#page=8> and <https://arxiv.org/pdf/2506.00663#page=9>. We use (3) only for $`a<t`$.

All terms in (3) are positive, and $`\alpha-2j\le-1`$. Thus $`L_a(t)\ge L_a(1)/t`$ for $`a<t\le1`$. Integrating $`1-|P|=\int_{|P|}^1dt`$ on $`E(P)`$ now gives

```math
J(a)-J(0)=\int_0^1 L_a(t)\,dt-L_a(1)
\ge \big(\log(1/a)-1\big)L_a(1).
\tag{4}
```

In particular $`z^n-1/4`$ beats $`z^n`$ by at least $`\pi(\log4-1)(n-1)/(16n^2)`$ in Erdős’s integral. Every $`0<a<e^{-1}`$ works, so the monomial fails even to be a local maximum.

## 3. Choosing the shift

Both $`A`$ and $`J`$ are continuous, including at 1, by local integrability and continuity of translations in local $`L^1`$. They decrease strictly on $`[1,\infty)`$ by pointwise comparison of distances to the disk and tend to 0 at infinity.

For $`0<a<1`$, integrating $`|u|\Phi(u-a)/\pi`$ over $`|u|\le R`$ gives $`R^{1+\alpha}J(a/R)`$. The derivative at $`R=1`$ is $`B(a)`$ by polar integration. The moving circle stays away from $`a`$, so this identity also gives smoothness of $`J`$ near $`a`$. We obtain

```math
aJ'(a)=(1+\alpha)J(a)-B(a),\qquad
\left(\frac{J'(a)}{a^\alpha}\right)'=-\frac{B'(a)}{a^{1+\alpha}}<0
\tag{5}
```

by (2). The mean value theorem and (4) give a point with $`J'>0`$. As $`a\uparrow1`$, Fatou’s lemma gives $`B(a)\to\infty`$, since the limiting integrand behaves near 0 like a positive constant times $`|\theta|^{\alpha-2}`$. This includes the logarithmic divergence for $`n=2`$. Thus $`J'`$ changes sign exactly once, from positive to negative. This proves uniqueness of the shift and (1) within the family.

When $`n=2`$, the first identity in (5) and the equation for its stationary point are the disk potential equations of J.-M. Huré and F. Hersant, (20)–(21) and (31), <https://arxiv.org/pdf/astro-ph/0703603#page=2> and <https://arxiv.org/pdf/astro-ph/0703603#page=3>. Take $`s=1`$, $`\Delta=0`$ and $`\widetilde\psi=2J`$ in their notation.

An equivalent equation in terms of area alone is

```math
a_n^{-\alpha}h(a_n)=\int_{a_n}^\infty h(v)v^{-1-\alpha}\,dv.
\tag{6}
```

Indeed set $`h=-A'`$ also on $`(1,\infty)`$. Integrate the sublevel areas as in (4). For $`a>0`$ substitution of $`v=a/t`$ gives

```math
J(a)=A(a)-\int_0^1 t^\alpha A(a/t)\,dt
=A(a)-a^{1+\alpha}\int_a^\infty A(v)v^{-2-\alpha}\,dv.
```

Differentiate for $`0<a<1`$ and integrate by parts on either side of 1. The terms at 1 cancel by continuity, and $`h`$ is integrable there by monotonicity on both sides. This gives $`J'(a)/a^\alpha=\int_a^\infty h(v)v^{-1-\alpha}\,dv-a^{-\alpha}h(a)`$, proving (6).

## 4. From all polynomials to one family

**Theorem 2 (positive mixture).** Let $`P`$ be any monic complex polynomial of degree $`n\ge2`$. There is a probability measure $`\sigma_P`$ on $`\mathbb C`$ such that for every nonnegative Borel function $`g`$,

```math
\int_{\mathbb C}g(P(z))\,dA(z)
=\int_{\mathbb C}\left(\int_{\mathbb C}g(z^n+b)\,dA(z)\right)d\sigma_P(b).
\tag{7}
```

For $`P(z)=(z-c)^n+b`$ take the unit mass at $`b`$. In every other case the measure is absolutely continuous with respect to area.

**Deduction of Theorem 1.** Use $`g(u)=|u|\mathbf 1_D(u)`$ in (7). Rotation gives

```math
\frac{I(P)}\pi=\int_{\mathbb C} J(|b|)\,d\sigma_P(b)\le J(a_n).
```

By §3 equality requires full mass on the circle $`|b|=a_n`$. This circle has area zero, so only the point mass case can give equality. Conversely every polynomial in Theorem 1 gives that value and has both closed and open unit sublevels star-shaped about $`c`$. Indeed

```math
P(c+t(z-c))=(1-t^n)b+t^nP(z)\qquad(0\le t\le1)
```

and $`|b|<1`$. For $`n=1`$ translation and polar integration give the stated value. It remains to prove Theorem 2.

### The density to be represented

Off the finite set $`S`$ of critical values of $`P`$ put

```math
W(u)=\sum_{P(z)=u}\frac{1}{|P'(z)|^2}.
```

Change of variables on the inverse branches gives $`\int g(P(z))\,dA(z)=\int g(u)W(u)\,dA(u)`$. The omitted fibers are finite, and $`W`$ is locally integrable since compact sets have compact preimages. For $`z^n+b`$ this density is $`\Phi(u-b)`$. Thus our goal is

```math
W(u)=\int_{\mathbb C}\Phi(u-b)\,d\sigma_P(b)\qquad(u\notin S).
\tag{8}
```

Translation proves the point mass case. From now on exclude polynomials of that form. In particular $`n\ge3`$ by completing the square, so $`0<\alpha<1`$.

Consider the truncated singular integral

```math
\mathcal L_\delta f(u)=\int_{|v-u|>\delta}
       \frac{f(u)-f(v)}{|u-v|^{2+\alpha}}\,dA(v).
```

We will show that $`\mathcal L_\delta W`$ tends to a nonnegative function $`\ell`$ off $`S`$. The reason for choosing this operator is that $`\mathcal L_\delta\Phi`$ concentrates at 0 as $`\delta\downarrow0`$. This will recover (8) with a density proportional to $`\ell`$.

## 5. Why the density is nonnegative

Fix $`u\notin S`$, write $`Q=P-u`$, and denote its distinct roots by $`z_1,\ldots,z_n`$. Changing variables in the second term of the operator gives

```math
\mathcal L_\delta W(u)=\pi n W(u)\delta^{-\alpha}-I_\delta,\qquad
I_\delta=\int_{|Q(z)|>\delta}|Q(z)|^{-2-\alpha}\,dA(z).
\tag{9}
```

Here $`2\pi/\alpha=\pi n`$. To compare the two diverging terms, we write $`I_\delta`$ as the integral of a squared differential. Its poles will account for the entire first term of (9).

### A surface and a differential

Complete the curve $`t^n=Q(z)`$ to a compact Riemann surface $`X`$. At each $`z_j`$ there is a single point with local coordinate $`t`$, since $`Q'(z_j)\ne0`$. Near infinity use $`s=1/z`$, $`y=st`$. The equation $`y^n=s^nQ(1/s)=1+O(s)`$ gives $`n`$ distinct points with coordinate $`s`$. Elsewhere projection to $`z`$ gives $`n`$ ordinary sheets. One circuit around a simple root permutes the sheets in a single cycle, so the surface is connected.

Let $`\zeta=e^{2\pi i/n}`$ and $`T(z,t)=(z,\zeta t)`$. The differential

```math
\omega=\frac{dz}{t^{n+1}},\qquad T^*\omega=\zeta^{-1}\omega
```

is regular at infinity, where it equals $`-s^{n-1}y^{-n-1}\,ds`$. At the point over $`z_j`$,

```math
\omega=\frac{n}{P'(z)}\frac{dt}{t^2}
       =\big(C_j t^{-2}+O(t^{n-2})\big)\,dt,\qquad C_j=\frac n{P'(z_j)}.
```

Indeed $`z`$ is analytic in $`t^n`$ there. In particular there is a local primitive $`F_j=-C_j/t+O(t^{n-1})`$ with zero constant term. Every exponent in it is congruent to $`-1`$ modulo $`n`$.

Choose disjoint coordinate disks about these poles and smooth radial cutoffs $`\chi_j`$ supported in them, equal to 1 near their centers. Set $`F=\sum_j\chi_j F_j`$ off the poles, extending each summand by zero outside its disk. The closed form

```math
\eta=\omega-dF
```

vanishes near the poles, extends smoothly to $`X`$ and satisfies $`T^*\eta=\zeta^{-1}\eta`$.

### Removing the divergent term

Set $`\varepsilon=\delta^{1/n}`$ and $`X_\varepsilon=\{|t|\ge\varepsilon\}`$ in $`X`$, including the points at infinity. For small $`\varepsilon`$ the holes are exactly the coordinate disks $`|t|<\varepsilon`$ around the poles. Projection to $`z`$ gives

```math
\frac i2\int_{X_\varepsilon}\omega\wedge\bar\omega=nI_\delta
```

because $`|t|^{-2n-2}=|Q(z)|^{-2-\alpha}`$ on each of the $`n`$ sheets. Now

```math
\omega\wedge\bar\omega-\eta\wedge\bar\eta
=d(F\bar\omega-\bar F\eta).
```

On the clockwise boundary of each hole only $`F_j\bar\omega`$ remains. Its leading term $`-|C_j|^2t^{-1}\bar t^{-2}d\bar t`$ integrates to $`-2\pi i|C_j|^2\varepsilon^{-2}`$. Products of a pole and a regular term have nonzero angular frequency. The two regular factors give $`O(\varepsilon^{2n-2})`$ after integration. As $`\sum_j |C_j|^2=n^2 W(u)`$, Stokes’ theorem yields

```math
n I_\delta-\pi n^2 W(u)\delta^{-\alpha}
=\frac i2\int_X\eta\wedge\bar\eta+o(1).
```

In particular the limit exists and

```math
\ell(u):=\lim_{\delta\downarrow0}\mathcal L_\delta W(u)
=-\frac1n\,\frac i2\int_X\eta\wedge\bar\eta .
\tag{10}
```

### The sign from periods

We show directly that $`\eta`$ has the same periods as an antiholomorphic differential. A triangulation of the sphere with the $`z_j`$ among its vertices lifts with $`n`$ copies of each face and edge. Each branch vertex has one lift instead of $`n`$. Thus $`\chi(X)=2n-n(n-1)`$ and the first Betti number of this closed connected orientable surface is $`2-\chi(X)=(n-1)(n-2)`$.

The differentials

```math
\frac{z^j\,dz}{t^k},\qquad 2\le k\le n-1,\qquad 0\le j\le k-2,
```

are holomorphic. Their orders are at least $`n-1-k`$ at the branch points and $`k-j-2`$ at infinity. They are independent by their distinct eigenvalues $`\zeta^{-k}`$ for different $`k`$, and by polynomial independence for fixed $`k`$.

Together with their conjugates these forms give a basis of the complex linear functionals on first homology by integration. Their number is the first Betti number just computed. For independence, suppose $`\rho+\bar\nu`$ has zero periods, with $`\rho,\nu`$ holomorphic linear combinations from the list. It is exact by path integration. Wedge with $`\bar\rho`$ and integrate. Stokes’ theorem and $`\bar\nu\wedge\bar\rho=0`$ give $`(i/2)\int_X\rho\wedge\bar\rho=0`$, so $`\rho=0`$. Pairing with $`\nu`$ gives $`\nu=0`$ as well.

No holomorphic member of the list has eigenvalue $`\zeta^{-1}`$. Since integration of $`T^*`$ of a form along a cycle equals integration of the form along its image, the period functional of $`\eta`$ lies in the span of conjugates alone. Hence $`\eta=\bar\nu+df`$ for some holomorphic $`\nu`$ and smooth function $`f`$ on $`X`$. Exact terms drop out of the integral in (10) by Stokes’ theorem on $`X`$. Consequently

```math
\ell(u)=\frac1n\,\frac i2\int_X\nu\wedge\bar\nu\ge0 .
```

This period count is the case $`d=n`$, $`k=1`$ of the signature in C. T. McMullen, *Braid groups and Hodge theory*, Corollary 3.2, <https://people.math.harvard.edu/~ctm/papers/home/text/papers/bn/bn.pdf#page=16>.

## 6. Controlling the critical values and infinity

A sign off $`S`$ alone cannot give (8). For example the density of $`z^n`$ will give limit zero off 0, although the representing measure has mass one there. We need bounds uniform in the truncation.

Let $`v_0\in S`$, let $`d`$ be the largest local degree over $`v_0`$, and put $`\lambda=2/d`$. We have $`d<n`$ since a zero of order $`n`$ of $`P-v_0`$ would give the excluded form. Thus $`\lambda>\alpha`$. For $`0<r=|u-v_0|`$ sufficiently small,

```math
|\nabla^j W(u)|\le C r^{\lambda-2-j}\qquad(j=0,1,2).
```

Indeed near any point of local degree $`m`$ over $`v_0`$ choose a holomorphic coordinate $`w`$ with $`P-v_0=w^m`$, by taking a local root of the nonvanishing factor. If $`z=Z(w)`$, each inverse Jacobian is $`m^{-2}r^{2/m-2}|Z'(w)|^2`$. Differentiating on small sectors costs at most a factor $`O(r^{-1})`$ per derivative since $`|dw/du|=r^{1/m-1}/m`$. Sum over the finitely many branches.

At infinity the map $`z\mapsto z(P(z)/z^n)^{1/n}`$, choosing the root near 1, has an analytic inverse near infinity of the form $`G(w)=w+c+O(1/w)`$. Hence

```math
W(u)=\frac{|u|^{\alpha-2}}{n^2}\sum_{w^n=u}|G'(w)|^2
\sim\Phi(u),\qquad
|\nabla^j W(u)|=O(|u|^{\alpha-2-j})\quad(j=0,1,2).
```

These estimates follow by differentiating the convergent Laurent series and are uniform in angle. In particular $`\int_{|u|\le R}W(u)\,dA(u)\sim\pi R^\alpha`$ as $`R\to\infty`$.

We claim the following bounds, with constants independent of $`\delta>0`$,

```math
|\mathcal L_\delta W(u)|\le
\begin{cases}
 C |u-v_0|^{\lambda-2-\alpha} & \text{near } v_0\in S,
 \\ C |u|^{-2} & \text{for large } |u|.
\end{cases}
\tag{11}
```

There is also a uniform bound on every compact subset of $`\mathbb C\setminus S`$.

Near $`v_0`$, split the integral at $`|v-u|=r/2`$. In the inner annulus the linear Taylor term cancels by symmetry. The remainder costs at most $`C r^{\lambda-4}\int_0^{r/2}s^{1-\alpha}\,ds`$. In the outer part the constant $`W(u)`$ costs $`O(r^{\lambda-2-\alpha})`$. For the $`W(v)`$ term, the region $`|v-v_0|\le2r`$ costs $`O(r^{-2-\alpha}r^\lambda)`$. From $`2r`$ to a fixed small radius $`r_0`$ the bound is $`C\int_{2r}^{r_0}s^{\lambda-3-\alpha}\,ds`$. The remainder is bounded by local integrability and decay. This proves the first bound, locally integrable because $`\lambda>\alpha`$.

For $`r=|u|`$ large, the inner estimate and the constant term now use $`\alpha`$ in place of $`\lambda`$. The outer $`W(v)`$ term on $`|v|\le2r`$ costs $`O(r^{-2-\alpha}r^\alpha)`$, and beyond $`2r`$ it costs $`O(\int_{2r}^\infty s^{-3}\,ds)`$. This proves the second bound. On compact regular sets one can use a fixed small inner radius throughout.

## 7. Inversion in a circle

We finish the proof of (8) by integrating $`\mathcal L_\delta W`$ against a translate of $`\Phi`$. First we compute what the truncated operator does to $`\Phi`$ itself.

### A positive kernel concentrating at zero

Write $`k=\mathcal L_1\Phi`$. For $`x\ne0`$, put $`r=|x|`$ and invert $`y`$ in the circle through $`x`$ centered at 0, by $`U(y)=r^2y/|y|^2`$. Then $`|x-U(y)|=r|x-y|/|y|`$, and the absolute Jacobian is $`(r/|y|)^4`$. Direct substitution gives

```math
\frac{\Phi(x)-\Phi(U(y))}{|x-U(y)|^{2+\alpha}}
\left(\frac r{|y|}\right)^4
=-\frac{\Phi(x)-\Phi(y)}{|x-y|^{2+\alpha}}.
```

The inside of the circle therefore cancels the part of the outside with $`|x-y|>|y|/r`$. What remains is

```math
k(x)=
\int_{\substack{|y|>r\\1<|x-y|\le |y|/r}}
\frac{\Phi(x)-\Phi(y)}{|x-y|^{2+\alpha}}\,dA(y)>0 .
\tag{12}
```

Indeed the region contains a neighborhood of $`x+s x/r`$ for $`s>1`$ sufficiently close to 1. Dropping $`\Phi(y)`$ gives $`k(x)=O(r^{\alpha-2})`$ near 0. For $`r\ge2`$ the region lies in the annulus $`1<|x-y|\le 1+1/(r-1)`$ since $`|y|\le r+|x-y|`$. Its area is $`O(1/r)`$ and the numerator is $`O(r^{\alpha-3})`$ by the radial derivative bound. Thus $`k(x)=O(r^{\alpha-4})`$ at infinity. We have proved

```math
0\lt C_*=\int_{\mathbb C} k\,dA<\infty,\qquad
k_\delta(x):=\mathcal L_\delta\Phi(x)=\delta^{-2}k(x/\delta),
\tag{13}
```

where the scaling follows from homogeneity.

### Transferring the operator

Fix $`x\notin S`$. Symmetry of the truncated kernel gives

```math
\int_{\mathbb C}\Phi(x-v)\mathcal L_\delta W(v)\,dA(v)
=\int_{\mathbb C}W(v)k_\delta(x-v)\,dA(v).
\tag{14}
```

For absolute convergence, $`\Phi(x-v)W(v)`$ is locally integrable because $`x`$ is regular. At infinity it is $`O(|v|^{2\alpha-4})`$, integrable since $`\alpha<1`$. For the double integral put $`K_\delta(y)=\mathbf1_{\{|y|>\delta\}}|y|^{-2-\alpha}`$. By (12)–(13),

```math
0\le K_\delta*\Phi=\|K_\delta\|_1\Phi-k_\delta
\le\|K_\delta\|_1\Phi
```

away from zero. Thus Tonelli’s theorem bounds the cross term by $`\|K_\delta\|_1\int W(v)\Phi(x-v)\,dA(v)`$, proving (14).

On the left of (14) we may pass to the limit by (11). Near $`x`$ the only singularity in the majorant is the integrable $`\Phi(x-v)`$, and at infinity the product is $`O(|v|^{\alpha-4})`$. On the right, (13) and continuity of $`W`$ at $`x`$ give the limit $`C_*W(x)`$ from a fixed small disk about $`x`$ disjoint from $`S`$. Indeed substitute $`v=x-\delta y`$ and use boundedness of $`W`$ there. Outside radius $`\rho>0`$, for $`\delta<\rho/2`$, use

```math
k_\delta(x-v)\le C\delta^{2-\alpha}|x-v|^{\alpha-4}.
```

The power on the right is integrable against $`W(v)\,dA(v)`$ on this outer region, so that contribution tends to zero. This proves (8) with $`d\sigma_P=C_*^{-1}\ell\,dA`$, assigning $`\ell`$ any nonnegative finite value on $`S`$.

### Total mass

For $`R>0`$ put

```math
M_R(b)=\frac1{\pi R^\alpha}\int_{|u|\le R}\Phi(u-b)\,dA(u).
```

The disk comparison of §2 gives $`0\le M_R\le1`$. For fixed $`b`$ and $`R>|b|`$ the shifted disk contains the disk of radius $`R-|b|`$ about 0, so $`M_R(b)\to1`$. By Tonelli’s theorem, (8) and the growth estimate of §6,

```math
\int M_R\,d\sigma_P
=\frac1{\pi R^\alpha}\int_{|u|\le R}W(u)\,dA(u)\longrightarrow1.
```

Fatou’s lemma gives $`\sigma_P(\mathbb C)\le1`$. Dominated convergence now gives equality. Finally integrate (8) against $`g`$ and use Tonelli’s theorem and the inverse Jacobian formula of §2. This proves (7), including when the integrals are infinite, and completes both theorems.

## Appendix. The first correction for large degrees

Keep $`q=1/n`$ and write $`L=\log n`$. We prove

```math
\begin{aligned}
\frac{\max I(P)}{\pi}
 &=1-\frac{\log n+3(1-\log2)}{n}
   +O\left(\frac{\log^2 n}{n^2}\right),
\\ a_n&=1-\frac1n+\frac{\log(2n)-3/2}{n^2}
   +O\left(\frac{\log^2 n}{n^3}\right).
\end{aligned}
\tag{15}
```

We first estimate the scalar functions uniformly for $`a=1-qx`$, $`1/2\le x\le2`$. Put $`T=1-a^2`$ and $`d=|e^{i\theta}-a|`$. Then $`qx\le d\le2`$, so $`d^{2q}=1+O(qL)`$. The angular mean of $`d^{-2}`$ is $`1/T`$ by the geometric series. It follows that

```math
B(a)=\frac{2q}{T}\big(1+O(qL)\big).
\tag{16}
```

Let $`R(\theta)`$ be the distance from $`a`$ to the unit circle in direction $`e^{i\theta}`$. The quadratic equation for intersection gives $`R(\theta)R(\theta+\pi)=T`$. In polar coordinates centered at $`a`$, $`A(a)`$ is the angular mean of $`R^{2q}`$. Since $`qx\le R\le2`$ and the mean of $`\log R`$ is $`\tfrac12\log T`$, Taylor expansion gives

```math
A(a)=1+q\log T+O(q^2L^2).
\tag{17}
```

The difference between $`J(a)`$ and $`aA(a)`$ contributes to the constant. Write

```math
J(a)=aA(a)-qK(q,a),\qquad
K(q,a)=\frac1\pi\int_D(a-|u|)|u-a|^{2q-2}\,dA(u).
```

Since $`|a-|u||\le |u-a|`$, the integral at $`q=0`$ converges absolutely. Replacing $`|u-a|^{2q}`$ by 1 changes $`K`$ by at most $`Cq\int_0^2|\log r|\,dr`$. For $`r\ne a`$ the angular mean of $`|re^{i\theta}-a|^{-2}`$ is $`1/|r^2-a^2|`$. Consequently

```math
\begin{aligned}
K(0,a)&=2\int_0^1\frac{r\,\mathop{\mathrm{sgn}}(a-r)}{a+r}\,dr
 \\ &=4a(1-\log2)-2+2a\log((1+a)/a)
 \\ &=2(1-\log2)+O(q).
\end{aligned}
```

Thus $`J(a)=1+O(qL)`$ throughout the stated range. At $`x=2`$ and $`x=1/2`$, respectively, $`B(a)`$ tends to $`1/2`$ and 2. By (5) the derivative is positive at the first point and negative at the second for large $`n`$. This places $`a_n`$ within the range where the estimates hold.

Now take $`a=a_n`$. By (16) and $`B(a)=(1+2q)J(a)`$ we have $`T=2q(1+O(qL))`$, so $`x=1+O(qL)`$. Substituting in (17) and the formula for $`J`$ gives

```math
J(a_n)=1+q\big(\log(2q)-3+2\log2\big)+O(q^2L^2),
```

which is the first line of (15).

For the second line average the expansion $`d^{2q}=1+2q\log d+O(q^2L^2)`$ with weight $`T/d^2`$. This weight is the Poisson kernel at $`a`$. The harmonic function $`\log|1-az|`$ has boundary values $`\log d`$ and value $`\log T`$ at $`z=a`$. Hence

```math
\begin{aligned}
B(a)&=\frac{2q}{T}\big(1+2q\log T+O(q^2L^2)\big)
 \\ &=1-(x-1)+q/2+2q\log(2q)+O(q^2L^2),
\end{aligned}
```

using $`T=2qx-q^2x^2`$. Equating this with $`(1+2q)J(a_n)`$ gives $`x-1=q(3/2-\log(2n))+O(q^2L^2)`$. Since $`a_n=1-qx`$, this proves (15).
