# Complex moment bounds for the Domb families

This proves the estimate away from the positive point used in the [coefficient theorem](BULK.md). All estimates allow the order of the minor and every row and column index to vary.

Use $`b=1/2`$ for little Domb and $b=1$ for Domb. Write $`h_n(y)=4^{-n}H_n(1+y)`$ with $H=L$ or $D$ respectively as in [the original problem](BULK.md#theorem). With $`a^2=1+y`$, the moments are the constant terms of $T^n$ in the independent circle variables $z_j$, where

```math
 U=\sum_j c_j z_j,\quad V=\sum_j c_j/z_j,\quad T=UV,\qquad
 c=(a/2,a/2,1/2)\ \text{or}\ (a/2,a/2,1/2,1/2).
```

For the lists $I,J$ let $`P(u)=\det[u_j^i]_{i\in I}\det[u_j^i]_{i\in J}=\sum_\nu d_\nu P_\nu(u)`$, where

```math
 P_\nu(u)=\prod_{i\lt j}(u_j-u_i)^2\prod_i u_i^{\nu_i},\quad
 M_\nu=\max_{[0,1]^m}P_\nu,\qquad N=m(m-1)+\sum_i\nu_i.
```

The $`d_\nu`$ are nonnegative by the Schur expansion. Set $`C(r)=(\sqrt{1+r}+b)^2`$. For $r$ in a compact subset of $`(0,\infty)`$ and $`0\lt\eta\le|\theta|\le\pi`$, we claim that for some $`\epsilon\gt0`$ and sufficiently large $N$,

```math
 \big|\det[h_{i+j}(r e^{i\theta})]\big|
 \le \frac{C(r)^N e^{-\epsilon N}}{m!}\sum_\nu d_\nu M_\nu . \tag{1}
```

## Moving the moment contour

For fixed $a$, take a compact connected set $K$ containing zero and all the signed values $`(\sum_j\pm c_j)^2`$. We will use finite unions of simple arcs. In any open neighborhood of $K$ there is a finite oriented contour $\Gamma$ and a constant $B$ such that, for all parameters close enough to $a$, the moments are those of a complex measure on $\Gamma$ of total variation at most $B$.

To see this, one may fill bounded complementary components when selecting the outer contour. Take a simple polygon close to $K$ surrounding it, for example the outer boundary of a sufficiently fine connected union of slightly enlarged mesh squares, rounding any corners as needed. At large $w$ the germ

```math
 G(w)=\sum_{n\ge0}h_n(y)w^{-n-1}
     =\int_{|z_j|=1}\frac{1}{w-T}\prod_j\frac{dz_j}{2\pi i z_j}
```

continues along every path of finite piecewise smooth length avoiding the listed values. Here are details controlling the noncompact torus. Omit zero weights. In the complete flat metric of the logarithmic coordinates the derivatives of $T$ are $`c_j(z_j V-U/z_j)`$. Over each compact set avoiding the listed values their norm is bounded below by a positive number. Otherwise, setting $`\zeta_j=z_j V/\sqrt{T}`$ gives $`\zeta_j-\zeta_j^{-1}\to0`$ for every $j$. On a subsequence they tend to signs, and $`\sqrt{T}=\sum c_j\zeta_j`$ contradicts avoidance.

Move the level $`T=w(t)`$ by lifting the path velocity with the conjugate derivative vector divided by its squared norm. Multiply by a smooth cutoff in the $T$ plane equal to one near $w(t)$ and supported away from the listed values. This is a bounded time-dependent vector field in the complete metric, with bound a constant times the speed of the path. Its flow takes the initial level onto the moving level by uniqueness in both time directions. Moving the integration cycle by the same flow keeps it disjoint from the pole. Nearby cycles give the same germ on their overlap by homotopy and closedness of the holomorphic top form. This proves continuation, including at $a=0$ by omitting its two terms.

The exterior of the polygon on the sphere is simply connected, and the initial germ is regular at infinity. Thus continuation is single valued there and across its boundary. The integral of $`w^nG(w)\,dw/(2\pi i)`$ about the polygon gives $h_n$ by deformation from a large circle. The construction is stable for nearby parameters. Indeed one can take a finite chain of small continuation disks and compact cycles along any of the paths just used, with positive separation from the pole on smaller closed disks. Their deformations on the overlaps still avoid the pole for nearby parameters. Use finitely many such chains to cover the contour. The same signed values stay inside it and the measures on the contour are locally bounded. Equivalently apply the derivative argument at each nearby parameter and use single valuedness to identify those chains. Expanding the determinants now bounds the left side of (1) by

```math
 \frac{B^m}{m!}\sum_\nu d_\nu\max_{\Gamma^m}|P_\nu|.
```

## From ordinary to weighted capacity

Write $`E(\mu,\lambda)=\iint\log|u-v|\,d\mu(u)d\lambda(v)`$ and $`E(\mu)=E(\mu,\mu)`$. We will construct $K$ and a number $`A\lt C(r)`$ with

```math
 E(\sigma)\le\log(A/4)\qquad\text{for every probability on }K. \tag{2}
```

Then for every $`A'\gt A`$ some fixed neighborhood of $K$ has $`|P_\nu|\le M_\nu(A')^N`$ on its $m$-fold product for all sufficiently large $N$. In particular (1) follows by taking $`A'\lt C(r)`$, using $`m=O(\sqrt N)`$ and a finite subcover of the compact parameter set.

For the assertion about neighborhoods, suppose it fails along shrinking closed neighborhoods and $`N\to\infty`$. Divide $K$ and all coordinates by $R$, the maximum modulus on $K$, using the corresponding maximum on each neighborhood for its own coordinates. These maxima tend to $R$. Apply [Lemma 1 and inequality (4) of the weighted comparison](https://github.com/1337isnot1337/solved-conjectures/blob/325a0b03ef52e45cad9acc9aed2b7643b4817600/research/sokal-boros-moll/weighted-comparison.md) to the scaled configurations $z$ in the unit disk. Passing to subsequences, let $\lambda$ be the weak limit of their counting measures divided by $`\sqrt N`$, and $\tau$ its image by modulus. Let $\rho$ be the corresponding limit for real maximizers of $P_\nu$. We have

```math
 d\rho(u)\le d\alpha(u)=\frac{du}{\pi\sqrt{u(1-u)}},\qquad
 \limsup\frac1N\log\frac{|P_\nu(z)|}{M_\nu}
 \le E(\lambda)+E(\rho)-2E(\tau,\rho).
```

Here and below $\alpha$ denotes the arcsine probability. The only modification needed for a curved cut is to lift the positive measure $`\alpha-\rho`$ to $K/R$ preserving moduli. This is possible since $K$ is connected and contains zero. For instance, take the first hitting times of the radii on a continuous path in $K/R$ from zero to a point of modulus one. Those times are monotone. Call the lift $\beta$. Then $`\lambda+\beta`$ is a probability supported on $K/R$. The reverse triangle inequality and the constant potential $`-\log 4`$ of $\alpha$ on the unit interval give

```math
 \begin{aligned}
 \log(A/(4R))&\ge E(\lambda+\beta)
 \\ &\ge E(\lambda)+2E(\tau,\alpha-\rho)+E(\alpha-\rho)
 \\ &= E(\lambda)+E(\rho)-2E(\tau,\rho)-\log4.
 \end{aligned}
```

All cross terms on the interval are finite by domination by $\alpha$. If $`E(\lambda)=-\infty`$, the comparison already contradicts failure of the bound. Scaling back now proves the assertion.

## Rules for constructing the cut

For a segment of length $l$, (2) holds with $A=l$. Normalize its ends to 0 and 1 by a similarity. The exterior map to the exterior unit disk is the exterior inverse of

```math
 J(u)=\frac{2+u+1/u}{4}.
```

In general suppose the exterior map $\Phi$ of our cut has leading coefficient of modulus $4/A$ at infinity. To include an additional point $w$ off the cut, put $`\Phi(w)=d e^{i\psi}`$ and add the inverse image of the radial slit $`[1,d]e^{i\psi}`$. Apply $`J(e^{-i\psi}\Phi)`$, divide by $J(d)$ and apply the exterior inverse of $J$. This gives the new map and multiplies $A$ by $J(d)$. For a normalized segment the multiplier is

```math
 h(w)=\frac{1+|w|+|1-w|}{2}.
```

An already included point costs a factor of one. When the exterior has been mapped to the exterior of $[0,1]$ use $h$ on the mapped point.

We also use the product of two separate costs from the **same** original cut. For the two extensions with exterior maps $`\Phi_1,\Phi_2`$, the function $`F=\Phi_1\Phi_2/\Phi`$ is holomorphic off the union except for a simple pole at infinity. Its boundary modulus is at most one. Indeed each $`|\Phi_i|\le|\Phi|`$ off its cut by the maximum principle for the ratio, including the removable point at infinity, and one numerator factor tends to modulus one on each new slit. The modulus of the leading coefficient of $F$ is $4$ divided by the original $A$ times the reciprocal of both multipliers.

For clarity, any such function proves (2) for the corresponding union. The polynomial part at infinity of $F^j$, divided by its leading coefficient, is monic of degree $j$ and has modulus at most $`C_\epsilon((1+\epsilon)A/4)^j`$ on the cut. Integrate $`F(w)^j/(w-z)`$ on an enclosing contour near the boundary to obtain this bound. The explicit slit maps above have modulus tending continuously to one on their own cuts. Evaluate the monic polynomials of degrees $0$ through $n-1$ at independent points of law $\sigma$. Their determinant is the Vandermonde. Hadamard's inequality and expectation of its logarithm give

```math
 \binom n2 E(\sigma)\le n\log(C_\epsilon\sqrt n)
                   +\binom n2\log((1+\epsilon)A/4).
```

Take $`n\to\infty`$ and then $`\epsilon\downarrow0`$. Each cut used below is a finite union of rectifiable arcs since the maps and their inverses are algebraic with at most integrable branching at finite endpoints.

## The little Domb cut

Take $`a=v e^{i\phi}`$, using conjugation and sign to arrange $`0\le\phi\le\pi/2`$. Put $`s=\sqrt{1+r}`$, so $`r=|a^2-1|`$. Off the positive point $`v\lt s`$. If $a$ is real the interval of length $`(v+b)^2`$ suffices for either family. Otherwise write $`c=\cos\phi`$, $`q=\sin^2\phi`$. We have

```math
 (s^2-v^2)(r+v^2-1)=4v^2q,\qquad s^2-v^2\ge2q. \tag{3}
```

For this paragraph multiply all points by four. We must join $`0,1,z_-,z_+`$ with $`z_\pm=(2a\pm1)^2`$. Use the segment $`[0,z_+]`$, of length $`Z=|z_+|`$, with separate slits for the other two points. The first cost gives

```math
 Z h(z_-/z_+)=\frac{|z_+|+|z_-|+8v}{2}=(2v+1)^2.
```

The second satisfies

```math
 h(1/z_+)-1
 =\frac{2v q}{Z(|a+1|+v+c)}\le\frac qZ .
```

Since $`(2v+1)^2/Z\le2`$, the combined bound is at most $`(2v+1)^2+2q\lt(2s+1)^2`$ by (3). Undo the scaling to obtain (2) with $`A\lt C(r)`$.

## The Domb cut

The required points are now $`0,1,a^2,z_-,z_+`$ with $`z_\pm=(a\pm1)^2`$. Write $`Z=|z_+|`$ and $`P=(v+1)^2`$ in this section. The available increase over $P$ is at least

```math
 (s+1)^2-P\ge 2q(1+2/(s+v)),\qquad s\le\sqrt{v^2+2}. \tag{4}
```

### Starting from zero

First use the segment from 0 to $z_+$ with three separate slits. The product rule holds for three extensions as well, using the product of the three maps divided by the square of the initial map. We have $`Z h(z_-/z_+)=P`$. Write the remaining two factors as

```math
 h(1/z_+)=1+qU/Z,\qquad h(a^2/z_+)=1+qV/Z,\qquad
 U=\frac{2v}{|a+2|+v+2c},\quad V=\frac{2v^2}{|2a+1|+1+2vc}.
```

Thus the excess over $P$ divided by $q$ is at most $`(P/Z)(U+V+qUV/Z)`$.

* For $`0\lt v\le1`$, $`P/Z\le2`$, $`U\le2v/(2+v)\le2/3`$, $`V\le 2v^2/(1+\max(1,2v))\le2/3`$, and $`V/Z\le1/3`$. For the last inequality, $`6v^2\le(1+v^2)(1+2v)`$ on this interval since the difference is $`(1-v)(1+3v-2v^2)`$. The excess divided by $q$ is at most $28/9$, strictly below (4) divided by $q$.
* For $`1\le v\le5/2`$ and $`\phi\le\pi/4`$, use $`c\ge7/10`$. Then $`P/Z\le20/17`$, $`Z\ge17/5`$, $`q\le1/2`$, $`U\le v/(v+2c)\le25/39`$ and $`V\le v^2/(1+2vc)\le25/18`$. The excess divided by $q$ is at most
  $`(20/17)(25/39+25/18+(5/34)(25/39)(25/18))\lt 8/3`$.
  In (4), $`s+v\lt 6`$.

### Starting from the two outer signed sums

For $`v\gt1`$ take the segment $`[z_-,z_+]`$. One extension includes $a^2$ and has multiplier

```math
 h_3=h(1/2-1/(4a))
 =1+\frac{|2a+1|+|2a-1|-4v}{8v}
 \le1+\frac{q}{4(4v^2-1)}. \tag{5}
```

Indeed, $`|2a\pm1|\le2v\pm c+q/(2(2v\pm c))`$.

A second extension of that same segment will include **both** 0 and 1. Map the exterior to $`|u|\gt1`$ via

```math
 \frac{a^2+1-z}{a} = u+1/u .
```

Zero maps to $u=a$. Its radial slit multiplies the segment length $4v$ by $J(v)$ to give $P$. After this slit the exterior maps to the exterior of $[0,1]$ via $`J(u e^{-i\phi})/J(v)`$. At $z=1$ the resulting point is

```math
 \xi=\frac{2+t+1/t}{2+v+1/v},\qquad
 t+e^{-2i\phi}/t=v,\qquad t=\rho e^{i\delta},\quad \rho\gt1.
```

For $`\phi\gt0`$ this point in the original plane is off the segment. If it is on the added slit we take the limiting value on $[0,1]$. The sector under consideration actually gives $`\delta\gt0`$ except at $`\phi=\pi/2`$. Equating imaginary parts gives

```math
 \tan\delta=\frac{\sin(2\phi)}{\rho^2-\cos(2\phi)},
 \qquad 0\le\delta\le\pi/2-\phi.
```

Here $`\Re t\gt0`$ follows from $`\Re t\ge v-1/\rho`$. The angle bound follows by comparing the tangent with $`\cot\phi`$. Set $`\omega=1-\xi`$. Directly,

```math
 P\omega=v(v-t)(1-1/(vt))
    =e^{-2i\phi}\left(1+\frac{e^{-2i\phi}-1}{t^2}\right).
```

Consequently

```math
 P^2|\omega|^2
 =1-4\rho^{-2}\sin\phi\sin(\phi+2\delta)+4\rho^{-4}q\le1, \tag{6}
```

using $`\phi\le\phi+2\delta\le\pi-\phi`$. The combined bound for the two extensions is $`P h(\xi)h_3`$. By (5), (6) and $`h(\xi)\le1+|\omega|`$, its excess over $P$ is at most

```math
 P(h(\xi)-1)+q\,\frac{P+1}{4(4v^2-1)}. \tag{7}
```

The rational factor is decreasing for $v\ge1$.

For $`1\lt v\le5/2`$ with $`\phi\ge\pi/4`$, the first term in (7) is at most $`1\le2q`$. The second is at most $5q/12$. This fits strictly in (4).

For $`v\ge5/2`$ we have $`\rho\ge(v+\sqrt{v^2-4})/2\ge2`$ since $`v\le\rho+1/\rho`$. The argument of $`1-1/(vt)`$ lies between zero and $\delta$ since $`v\rho\ge5`$. Thus an argument of $\omega$ lies between $`-2\phi-\delta`$ and $`-2\phi`$. Also $`\delta\le2\sin\phi/(\rho^2-1)`$. We deduce

```math
 \begin{aligned}
 P(h(\xi)-1)
 &=P\frac{|\omega|-\Re\omega}{|1-\omega|+1-|\omega|}
 \\ &\le \frac{P}{P-1}\sin^2(\arg(\omega)/2)
 \le q\,\frac{P}{P-1}\left(1+\frac1{\rho^2-1}\right)^2 .
 \end{aligned}
```

For $`5/2\le v\le3`$ the right side of (7) divided by $q$ is at most $`(49/45)(4/3)^2+53/384\lt5/2`$, whereas $`s+v\lt8`$. For $`v\ge3`$ we have $`\rho\ge5/2`$ and the corresponding bound is $`(16/15)(25/21)^2+17/140\lt2`$. This proves strict inequality in (4) throughout, finishing the construction and (1).
