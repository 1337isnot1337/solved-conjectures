# A comparison for squared Vandermondes with arbitrary powers

This note proves the estimates used on the [lower side of the Boros–Moll coefficient range](lower-half.md). They allow all the row and column indices to vary. The main point is that positive powers of different sizes cannot make a maximizing configuration denser than the arcsine law when one normalizes by the square root of the **total** degree.

For nonnegative integers $`b_1,\ldots,b_m`$ set

```math
 P_b(u)=\prod_{i\lt j}(u_j-u_i)^2\prod_i u_i^{b_i},
 \qquad N=m(m-1)+\sum_i b_i,\qquad
 M_b=\max_{[0,1]^m}P_b.
```

All limits allow $m$ and the powers to vary with $`N\to\infty`$. Write $`d\alpha(t)=dt/(\pi\sqrt{t(1-t)})`$ on $[0,1]$ and use the logarithmic energy convention

```math
 E(\mu,\nu)=\iint\log|u-v|\,d\mu(u)d\nu(v),\qquad E(\mu)=E(\mu,\mu).
```

## Maximizers on the real interval

**Lemma 1.** If $`P_b(u)\ge M_b e^{-o(N)}`$ on the real cube, every weak limit of $`N^{-1/2}\sum_i\delta_{u_i}`$ is dominated as a measure by $\alpha$.

First take exact maximizers $a$. By pairing larger powers with larger coordinates we may assume that the $`b_i`$ are in the same order as the $`a_i`$. Define measures and their Cauchy transforms by

```math
 \rho_N=\frac1{\sqrt N}\sum_i\delta_{a_i},\qquad
 \nu_N=\frac1N\sum_i b_i\delta_{a_i},\qquad
 G_N(z)=\int\frac{d\rho_N(t)}{z-t},\qquad
 H_N(z)=\int\frac{d\nu_N(t)}{z-t}.
```

Pass to weak limits $\rho,\nu$ and denote the corresponding transforms by $G,H$. Their masses are bounded since $`N\ge m(m-1)`$. The measure $\rho$ has finite logarithmic energy. Indeed, $`\log M_b\ge-O(N)`$ by averaging the logarithm at independent uniform points in $[1/2,1]$. The powers contribute nonpositively. In passing to the limit of the normalized off-diagonal log sums, truncate the logarithm from below at $-A$, pass to the weak limit, then send $`A\to\infty`$. The discarded diagonal for fixed $A$ costs $`Am/N=o(1)`$. In particular $\rho$ has no atoms.

For $`z\notin[0,1]`$ displace the points in the direction $`f(t)=t(1-t)/(z-t)`$, taking real and imaginary parts separately. Both endpoints are fixed. The logarithmic first variation vanishes. Use

```math
 \frac{f(s)-f(t)}{s-t}=1-\frac{z(z-1)}{(z-s)(z-t)},\qquad
 \frac{f(t)}{t}=1-\frac{z-1}{z-t}.
```

A zero coordinate necessarily has power zero. Dividing by $N$ and omitting a diagonal term of order $`O_z(m/N)`$ gives in the limit

```math
 zG(z)^2+H(z)=\frac1{z-1}.
 \tag{1}
```

Write $`z=x+i\eta`$, $`\eta\gt0`$, $`G=A-iD`$. Assume $\rho$ is nonzero, so $D\gt0$. The order of the powers gives

```math
 \Re H\le \frac{-\Im H}{D}\, A.
 \tag{2}
```

Indeed, apply the opposite-order covariance inequality to $`b_i/\sqrt N`$ and $`x-a_i`$ with weights $`|z-a_i|^{-2}`$, then pass to the limit. Substitution of (1) in (2) yields

```math
 T |G|^2\le\frac{1-T}{|z-1|^2},\qquad
 T=x-\eta A/D
   =\frac{\int t|z-t|^{-2}\,d\rho(t)}{\int |z-t|^{-2}\,d\rho(t)}.
 \tag{3}
```

For clarity, the imaginary part gives $`-\Im H=\eta/|z-1|^2+\eta(A^2-D^2)-2xAD`$. Inserting this in the real-part inequality gives (3).

By Cauchy–Schwarz $`|\eta A/D|\le\sqrt{\eta\,\rho([0,1])/D}`$. On any compact subinterval of $(0,1)$, when $`D\ge1`$ we therefore have $`T=x+o(1)`$ uniformly as $`\eta\downarrow0`$. It follows from (3) that $`D\le1/\sqrt{x(1-x)}+o(1)`$ there, which also holds if $`D\lt1`$. Since $`D\,dx/\pi`$ converges weakly to $\rho$ by the Poisson kernel, $`\rho\le\alpha`$ on the interior, and hence everywhere by absence of endpoint atoms.

## Comparison with competitors

For any $`z_i`$ in the closed unit disk put $`t_i=|z_i|`$. Along a common subsequence write $\lambda$ for the limit of $`N^{-1/2}\sum_i\delta_{z_i}`$ and $\tau$ for its image by modulus. We claim

```math
 \limsup\frac1N\log\frac{|P_b(z)|}{M_b}
 \le E(\lambda)+E(\rho)-2E(\tau,\rho).
 \tag{4}
```

In particular this does not require convergence of the powers individually. To see it, move only coordinate $a_i$ of the maximizer to $s$ in the real interval. Maximality gives

```math
 b_i\log s+2\sum_{j\ne i}\log|s-a_j|
 \le b_i\log a_i+2\sum_{j\ne i}\log|a_i-a_j|.
```

A zero power contributes zero even at the origin. Average $s$ uniformly over the interval $`[(1-h)t_i,(1-h)t_i+h]`$ for fixed $`0\lt h\lt1`$. Then $`\log s\ge\log t_i+\log(1-h)`$. Sum these inequalities to bound the change of the powers. On adding the change of the squared Vandermonde, the two off-diagonal log sums left with positive sign are those for $z$ and $a$. After division by $N$ their upper limits are bounded by their respective energies by truncation. In the negative cross term the averaged kernel is continuous and bounded for fixed $h$ and the missing diagonal costs $`o(1)`$. Thus we may take the weak limit there. Finally $`\int\log|s-v|\,d\rho(v)`$ is continuous for $`s\in[0,1]`$, since $`\rho\le\alpha`$ and the arcsine mass of an interval of length $l$ is $`O(\sqrt l)`$. The local logarithmic tails are uniformly integrable by summing on dyadic intervals. Let $h$ decrease to zero. The cost from the powers is at most $`-\log(1-h)`$. This proves (4).

For a near maximizer on the real interval, $`\lambda=\tau`$ and (4) gives $`E(\lambda-\rho)\ge0`$. This forces $`\lambda=\rho`$ and proves Lemma 1. Indeed, for a finite signed measure $\omega$ of mass zero on $[0,1]$ with finite absolute logarithmic integral, write $`u=(1+\cos\phi)/2`$. Then

```math
 E(\omega)=-2\sum_{j\ge1}\frac1j
    \left(\int\cos(j\phi)\,d\omega(u)\right)^2.
```

This follows by expanding $`\log|1-r e^{i(\phi\pm\psi)}|`$ for $`r\lt1`$ and letting $`r\uparrow1`$. The sum of the two boundary logarithms minus $`\log4`$ is $`\log|u-v|`$. Dominated convergence follows from $`|1-r e^{i\theta}|^2\ge r|1-e^{i\theta}|^2`$ and the upper bound 2 for the modulus. Vanishing of all the cosine moments gives equality by polynomial approximation. Here the absolute integrability follows from (4), the finite cross integral and the finite energy of $\rho$. The same expansion gives $`\int\log|u-v|\,d\alpha(v)=-\log4`$ for every $`u\in[0,1]`$.

## A path through a prescribed complex point

**Lemma 2.** For $`w\notin[0,1]`$ with $`|w|\le1`$, there is a tree $K$ of rectifiable arcs containing $0,1,w$ in the closed unit disk such that

```math
 \max_{z_i\in K}|P_b(z)|
 \le M_b\left(\frac{1+|w|+|1-w|}{2}\right)^N e^{o(N)}.
 \tag{5}
```

The bound is uniform on compact subsets of this range. For $`w\in[0,1]`$ just take the interval.

Use the map $`J(v)=(2+v+1/v)/4`$, a conformal bijection from the exterior disk to the complement of $[0,1]$ on the sphere. Write $`w=J(e^{s+i\phi})`$, $`s\gt0`$. Take $K$ to be the interval together with $`J(e^{t+i\phi})`$, $`0\le t\le s`$. The modulus along the added arc is $`(\cosh t+\cos\phi)/2`$, so the disk condition holds. Also $`\cosh s=|w|+|1-w|`$.

The exterior of $K$ maps conformally to the exterior disk by applying in order the exterior inverse of $J$, rotation by $`-\phi`$, the map $J$, division by $`H=(1+\cosh s)/2`$ and the exterior inverse of $J$ again. In fact the radial slit from 1 to $`e^s`$ extends the omitted interval for the second $J$ to $[0,H]$. The resulting map $\Phi$ has leading coefficient of modulus $`4/H`$ at infinity.

Every probability $\sigma$ on $K$ has $`E(\sigma)\le\log(H/4)`$. Here is a proof to specify the normalization. For fixed $`R\gt1`$, the polynomial part at infinity of $`\Phi^j`$, divided by its leading coefficient, is monic of degree $j$ and bounded on $K$ by $`C_R(RH/4)^j`$. Indeed the polynomial part evaluated at $`u\in K`$ is the contour integral of $`\Phi(z)^j/(z-u)`$ on $`|\Phi|=R`$ divided by $`2\pi i`$. The contour has finite length and positive distance from $K$. Evaluate the monic polynomials of degrees 0 through $n-1$ at $n$ independent points of law $\sigma$. The determinant is the Vandermonde. Hadamard's inequality and expectation of the logarithm give

```math
 \binom n2 E(\sigma)\le n\log(C_R\sqrt n)+\binom n2\log(RH/4).
```

Take $`n\to\infty`$ then $`R\downarrow1`$.

To obtain (5), pass to limits as in (4). If $w$ varies, pass also to limits of $w$ and its exterior preimage, so $\lambda$ is supported on the limiting tree. Now $`\sigma=\lambda+\alpha-\rho`$ is a **positive probability** on that tree by Lemma 1 and equality of the masses of $\lambda$ and $\rho$. The added measure $`\alpha-\rho`$ is on the real interval. For $`v\in[0,1]`$ we have $`|z-v|\ge\bigl||z|-v\bigr|`$. Consequently

```math
 \begin{aligned}
 E(\sigma)&\ge E(\lambda)+E(\alpha-\rho)+2E(\tau,\alpha-\rho)
 \\ &=E(\lambda)+E(\rho)-2E(\tau,\rho)-\log4 .
 \end{aligned}
```

The last equality uses the constant potential of $\alpha$. The upper bound on $`E(\sigma)`$ and (4) prove (5). This argument transfers an unweighted estimate to arbitrary nonnegative powers without a loss exponential in the degree.

## A bound for a moving interior point

Fix $`0\lt p\lt1`$, put $`q=1-p`$, and define the continuous piecewise linear function

```math
 f_p(u)=
 \begin{cases}
 u/p & (u\le p),
 \\ (1-u)/q & (u\ge p).
 \end{cases}
```

Write $`d_f(u,v)=(f(u)-f(v))/(u-v)`$. For a near maximizer as in Lemma 1, define

```math
 S_f=2\sum_{i\lt j} d_f(u_i,u_j)+\sum_i b_i f(u_i)/u_i,
 \qquad
 Q_f=2\sum_{i\lt j} d_f(u_i,u_j)^2+\sum_i b_i(f(u_i)/u_i)^2.
```

As before, zero-power terms are omitted. These are the first and negative second derivatives of the logarithm of $`P_b(u+h f(u))`$ at zero.

**Lemma 3.** Uniformly for $p$ in a compact subinterval of $(0,1)$, for $`f=f_p`$,

```math
 S_f=o(N),\qquad Q_f\le \frac{1-4/\pi^2}{pq}N+o(N).
 \tag{6}
```

For any uniformly Lipschitz family fixing both endpoints at zero, $`S_f=o(N)`$. Indeed both signs of a small real displacement are admissible and the change of the log is $`h S_f+O(N h^2)`$ uniformly. A first derivative of order $N$ would contradict near maximality by choosing a fixed small $h$ of the right sign.

Apply this also to $`g(u)=f(u)^2/u`$, extended by zero at zero. Direct subtraction gives

```math
 Q_f-S_g=2\sum_{i\lt j} u_i u_j
 \left(\frac{f(u_i)/u_i-f(u_j)/u_j}{u_i-u_j}\right)^2.
 \tag{7}
```

In this expression use the continuous value of $`f(u)/u`$ at zero. The kernel is nonnegative and bounded, and off the diagonal it is continuous even when $p$ varies. By Lemma 1, after division by $N$ the upper limit is bounded by its integral against $`\alpha\otimes\alpha`$. This follows along every subsequence on which $p$ converges, since the limiting measure has no atoms.

For any Lipschitz $g$ with $`g(0)=g(1)=0`$,

```math
 \iint d_g(u,v)\,d\alpha(u)d\alpha(v)=0.
```

In fact the point sampled uniformly between two independent arcsine points has uniform law on $[0,1]$. For $z\gt1$ the expectation of $`(z-t)^{-2}`$ at the sampled point is the square of the arcsine Cauchy transform, $`1/(z(z-1))`$, as for the uniform law. The transform follows by the cosine substitution, and expansion at infinity determines all moments. Average $g'$ to get the assertion. Thus the integral on the right of (7) after normalization equals the arcsine integral of $`d_f^2`$.

Let $h$ be the fraction of the interval between the two points lying above $p$. Then $`\mathbb E h=q`$, $`d_f=(q-h)/(pq)`$ and

```math
 \mathbb E[h(1-h)]
 =\frac2{\pi^2}\int_0^p\int_p^1
 \frac{(p-u)(v-p)}{(v-u)^2}
 \frac{dv\,du}{\sqrt{u(1-u)v(1-v)}}=\frac{4pq}{\pi^2}.
```

For the last equality substitute $`u/(1-u)=pa/q`$ and $`v/(1-v)=p/(qb)`$. The double integral without the prefactor becomes

```math
 pq\int_0^1\int_0^1\frac{(1-a)(1-b)}{\sqrt{ab}(1-ab)^2}\,da\,db
 =pq\sum_{n\ge0}\frac{n+1}{(n+1/2)^2(n+3/2)^2}=2pq.
```

The positive series telescopes by taking half the difference of the two reciprocal squares. This gives $`\mathbb E d_f^2=(1-4/\pi^2)/(pq)`$ and completes the proof.
