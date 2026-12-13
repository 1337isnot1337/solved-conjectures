# Positivity above the midpoint for Boros–Moll determinants

**Partial theorem, 12 December 2026.** Fix $`\epsilon\gt0`$. For all sufficiently large $N$, uniformly in the order and the two index lists, the coefficient of $`y^k`$ in $`D(1+y)`$ is strictly positive if

```math
 (1/2+\epsilon)N\le k\le N,\qquad
 D(x)=\det[B_{i+j}(x)]_{i\in I,j\in J},\qquad
 N=\sum_{i\in I}i+\sum_{j\in J}j.
```

Here $I,J$ are strictly increasing lists of $m$ nonnegative integers and $`B_n`$ has [the normalization of Sokal's P1.6](README.md#full-target-and-sources). The bound $`N\ge m(m-1)`$ allows the order to grow as fast as the square root of the degree. This extends the [upper layers](upper-layers.md) to every fixed proportion above the midpoint. The [lower-half theorem](lower-half.md) covers the other side. The transition and possible finite exceptions in [the conjecture](https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html) remain open.

The proof has two parts. Near the positive saddle on the coefficient circle, the determinant is an average against a positive measure, with a small phase change for each of its $m$ variables. On the rest of the circle the moments can be integrated along a shorter path. We need an estimate near the start of that path when the circle grows.

## The alternants and the moment paths

Put

```math
 P(u)=\det[u_b^i]_{i\in I,\,1\le b\le m}
       \det[u_b^j]_{j\in J,\,1\le b\le m},
 \qquad d\sigma(t)=\frac{dt}{\pi\sqrt{t(1-t)}},\qquad
 Z=\frac1{m!}\int_{[0,1]^m}P(u)\prod_b d\sigma(u_b).
```

The polynomial $P$ is homogeneous of degree $N$ and is the squared Vandermonde times two Schur polynomials. In particular $Z\gt0$. For a rectifiable path $z(u)$ starting at zero, parametrized by normalized arclength, of total length $L$,

```math
 |P(z(u_1),\ldots,z(u_m))|\le L^N P(u).
 \tag{1}
```

Indeed, each pairwise distance is bounded by $`L|u_i-u_j|`$ and each modulus by $`Lu_i`$. The Schur factors have nonnegative coefficients. Given any complex measure on this path with moments $`B_n(x)`$, expanding the two determinants gives $D(x)$ as the integral of $P$ against the product measure divided by $m!$.

Write $`B=4x`$, $`C=16/(4-x)`$ when $`x\ne4`$. The [generating function](README.md#generating-function) yields the transform at infinity

```math
 S_x(z)=\sum_{n\ge0}B_n(x)z^{-n-1}
 =\frac1{z\sqrt{1-B/z}\sqrt{1-2/x+(2/x)\sqrt{1-B/z}}}.
 \tag{2}
```

Both square roots start at one. In this proof $`x\ne0`$.

For $`\Re x\gt2`$ take the segment from 0 to $B$. The inside square root has positive real part off the segment and cannot equal $`1-x/2`$. The outside root is also single-valued there, including infinity. Integrating the difference of the two boundary values gives

```math
  B_n(x)=B^n\int_0^1 u^n W_x(u)\,d\sigma(u),\qquad
  W_x(u)=\frac12\sum_{\pm}
  \left(1-\frac2x\pm\frac{2i}{x}\sqrt{\frac{1-u}{u}}\right)^{-1/2}.
  \tag{3}
```

The powers are continued from real $`x\gt2`$, equivalently by taking the ratio of the principal square roots of $x$ and $`x-2\pm2i\sqrt{(1-u)/u}`$. The jump follows by substituting the two values of the inside root. For real $`x\gt2`$, $W_x$ is positive and increasing in $u$. In fact the square of the real part of $`(a+ib)^{-1/2}`$ for $a\gt0$ is $`(1+a/\sqrt{a^2+b^2})/(2\sqrt{a^2+b^2})`$.

For $`\Re x\le2`$ use the two straight segments from 0 to $C$ and then to $B$. We use this only on circles $`x=1+r e^{i\theta}`$ with $r\gt1$. The path is simple except possibly at $`\theta=\pi`$, a single point irrelevant to integration. Indeed $`B/C=x(4-x)/4`$ can be real only for real $x$ or $`\Re x=2`$, and in the latter case $C$ lies between 0 and $B$. The complement on the sphere is simply connected. The only possible zero of the outside radicand occurs at $C$. The measure is again the jump of (2) times $`dz/(2\pi i)`$ with the orientation given by deforming a large positive circle onto the cut. To bound its variation use

```math
  |S_x(z)|\le
  \frac{\bigl(|1-2/x|+(2/|x|)\sqrt{|z-B|/|z|}\bigr)^{1/2}}
       {|1-4/x|^{1/2}\sqrt{|z-B||z-C|}}.
  \tag{4}
```

This follows by multiplying the two algebraic factors with opposite signs of the inside root. Their product is $`(1-4/x)(1-C/z)`$. The local bounds at $0,B,C$ are integrable, so the small circles about them give no residual terms in the moment integral.

## Estimates for the arcsine ensemble

Let $`\mathbb E_0`$ use the probability on the cube proportional to $`P\prod d\sigma`$. Write $`\mathbb E_*`$ for the probability with the same squared Vandermonde and no Schur factors. We will also tilt $`\mathbb E_0`$ by $`\prod W_{1+r}(u_i)`$ and renormalize, writing $`\mathbb E_r`$ for the resulting expectation. For any nonnegative symmetric coordinatewise decreasing function $F$,

```math
 \mathbb E_r F\le\mathbb E_* F,\qquad
 \mathbb E_0 F\le\mathbb E_* F.
 \tag{5}
```

Here is an elementary proof. In the ordered chamber the squared Vandermonde times a product of identical positive one-variable weights gives nonnegative covariance for two increasing bounded functions. Induct on the number of points, using the one-variable covariance inequality to start. Conditional on the largest point, the remaining ordered points have the same type of density, with an extra factor $`(t-u)^2`$ and upper endpoint $t$. Their conditional expectations of increasing functions increase with $t$. Indeed, for $`s\lt t`$, the law at $s$ is the law at $t$ tilted by the decreasing function $`\prod_i((s-u_i)_+/(t-u_i))^2`$. Apply the induction hypothesis, then the one-variable inequality to the conditional expectations. This proves the covariance assertion. The Schur factors and the real weights in (3) are increasing, giving (5) by truncation.

Use the orthonormal polynomials $`v_0=1`$, $`v_j(u)=\sqrt2\cos(j\phi)`$ for $`j\ge1`$, where $`u=(1-\cos\phi)/2`$. With $v$ the column of the first $m$ polynomials and $g\ge0$, expansion of the squared determinant gives

```math
 \mathbb E_*\prod_i(1+g(u_i))
 =\det\left(1+\int g vv^{\mathsf T}\,d\sigma\right)
 \le \exp\left(2m\int g\,d\sigma\right).
 \tag{6}
```

The inequality uses the trace. Likewise the expectation of $`\sum_i g(u_i)`$ is at most $`2m\int g\,d\sigma`$.

For a polynomially large multiplier a more precise bound will be useful. If $`0\lt a\lt1/2`$, $`1\le M\le (N+2)^d`$ for fixed $d$ and $K$ counts coordinates in $[0,a]$, then

```math
 \log\mathbb E_* M^K
 =O_d\left((m\sqrt a+\log(N+2))\log(N+2)\right).
 \tag{7}
```

Indeed, let $`G=\int_0^a vv^{\mathsf T}\,d\sigma`$, with $`0\le G\le1`$ in matrix order. On this interval $`\phi\le\pi\sqrt a`$. Approximate each cosine by its Taylor polynomial up to degree $`L_0=\lceil C_d(m\sqrt a+\log(N+2))\rceil`$. All approximating vectors lie in a fixed space of dimension at most $`L_0+1`$, spanned by the coefficient vectors. The componentwise error is at most $`\sqrt2(\pi m\sqrt a)^{L_0+1}/(L_0+1)!`$, less than $`(N+2)^{-d-3}`$ for large enough $C_d$. The trace on the orthogonal complement is at most $`m(N+2)^{-2d-6}`$. Apply the determinant identity (6) and Hadamard's inequality in an adapted orthonormal basis, bounding the first factors by $M$ and the rest by the exponential of $M$ times this last trace. This proves (7).

## The coefficient circle

Suppose the theorem fails along a sequence $`N\to\infty`$. The [upper-layer theorem](upper-layers.md) handles $`N-k\le N/(32m+1)`$. Hence we may put

```math
 p=k/N,\qquad r=\frac p{1-p},\qquad
 V=Np(1-p),\qquad x_0=1+r,\qquad x=1+r e^{i\theta},
```

where $`1+\delta\le r\lt32m`$ for some fixed $`\delta\gt0`$. In particular $`V\asymp N/r\to\infty`$. Pass to a subsequence with either $r$ bounded or $`r\to\infty`$. Cauchy's formula gives

```math
 \frac{r^k [y^k]D(1+y)}{D(x_0)}
 =\frac1{2\pi}\int_{-\pi}^{\pi}
   e^{-ik\theta}\frac{D(x)}{D(x_0)}\,d\theta .
 \tag{8}
```

The denominator is positive by (3). We show that integration over a fixed small arc $`|\theta|\le\eta`$ contributes at least $`c/\sqrt V`$ for some $c\gt0$ and all sufficiently large $N$, while its complement contributes $`o(1/\sqrt V)`$.

### Near the positive point

Choose $\eta\gt0$ small enough that $`\Re x\gt2`$ on this arc. By (3) the integrand of (8) is

```math
 e^{-ik\theta}(1-p+p e^{i\theta})^N
 \mathbb E_r\prod_j\frac{W_x(u_j)}{W_{x_0}(u_j)}.
 \tag{9}
```

With $`t=\theta\sqrt V`$, the factor outside the expectation tends to $`e^{-t^2/2}`$ on bounded intervals and has modulus at most $`e^{-2t^2/\pi^2}`$ on the entire circle. The estimate follows by squaring the modulus. The Taylor remainder in the logarithm after the quadratic term is $`O(V|\theta|^3)`$, since the third derivative of the single-factor logarithm is $`O(p(1-p))`$ near zero.

When $r$ stays bounded, uniformly for $`0\lt u\lt1`$,

```math
 \log\frac{W_x(u)}{W_{x_0}(u)}
   = i b_r(u)\theta + O(\theta^2),\qquad b_r(u)\in\mathbb R,\quad |b_r(u)|=O(1).
```

Indeed $`u^{-1/4}W_x(u)`$ in (3) extends continuously to both endpoints, analytically in $x$ near the compact range of real $x_0$, and is positive there. The entire product in (9) is thus bounded in modulus by $`\exp(O(m\theta^2))`$. As $`m=O(\sqrt V)`$ here, the Gaussian bound still gives an integrable majorant on the $t$ scale. For each configuration the scaled integral, including $`1/(2\pi)`$, is

```math
 \frac1{\sqrt{2\pi}}\exp\left(-\frac{(\sum_j b_r(u_j))^2}{2V}\right)+o(1)
```

after multiplication by $`\sqrt V`$, by the Gaussian Fourier integral. The error is uniform by first truncating $t$ and then using the displayed expansion. The main term is bounded below by a positive constant. Averaging proves the claim in this case.

For $`r\to\infty`$, put

```math
 F_r(u)=1/r+\min(1,1/(r^2u)).
```

On a sufficiently small fixed arc one has the bounds

```math
 \left|\log\frac{W_x(u)}{W_{x_0}(u)}\right|
 \le C|\theta| F_r(u),\qquad
 |\log W_{x_0}(u)|\le C\left(1/r+\log(1+1/(r^2u))\right).
 \tag{10}
```

To see these, factor $`W_x=(1-2/x)^{-1/2} f(s)`$, with $`s=2\sqrt{(1-u)/u}/(x-2)`$ and $`f(s)=((1+is)^{-1/2}+(1-is)^{-1/2})/2`$. In a small sector about the positive axis $f$ has no zero and $`|s f'(s)/f(s)|\le C\min(|s|^2,1)`$. This follows from the even expansion at zero, $`f(s)\sim 1/\sqrt{2s}`$ with a convergent expansion in reciprocal powers at infinity, and positivity on the intervening compact real interval. Along the arc $`|\partial_\theta\log s|=O(1)`$ and the prefactor has logarithmic derivative $`O(1/r)`$. These facts give (10).

Both $F_r$ and the real majorant in (10) have arcsine integrals $`O(1/r)`$, by splitting at $`1/r^2`$ and $1/2$. In particular, (5), (6) and Jensen's inequality give

```math
 D(x_0)\ge (4x_0)^N Z\exp(-C m/r).
 \tag{11}
```

The product inside (9) differs from one in absolute mean by at most $`\exp(C' m|\theta|/r)-1`$. Indeed, bound the absolute difference by $`\exp(C|\theta|\sum F_r)-1`$, then use (5) and (6), since $`\exp(C|\theta|F_r)-1=O(|\theta|F_r)`$. As $`m/(r\sqrt V)=O(1/\sqrt r)`$, this error tends to zero for fixed $t$ and the Gaussian still dominates after multiplication by the exponential bound. The scaled integral now tends to $`1/\sqrt{2\pi}`$.

### The rest of the circle

Here $`\eta\le|\theta|\le\pi`$. The path length satisfies

```math
 L\le 4x_0\exp(-c/r)
 \tag{12}
```

with some $c\gt0$. For the single segment this is the modulus estimate used in (9). For the two segments put $`v=|x-2|^2`$. Then

```math
 \frac L4=\frac{4+v}{\sqrt{6-2r^2+3v}},
 \qquad r^2-1\le v\le(r+1)^2.
```

The desired strict inequality $`L/4\lt1+r`$ follows by squaring and checking the endpoints of the convex quadratic difference. The endpoint values of $`L/4`$ are $`\sqrt{r^2+3}`$ and $`(4+(r+1)^2)/(r+3)`$, both strictly smaller. This gives a uniform gap on compact $r$ intervals. For large $r$, $`L\le4|x|+2|C|`$ with $`|x|\le\sqrt{r^2+3}`$ and $`|C|=O(1/r)`$ on this part with $`\Re x\le2`$. This proves (12).

We give details on the size of the measure in the normalized arclength variable $u$. Denote its total variation measure there by $\nu$. For (3), substitution $`s=\sqrt{(1-u)/u}`$ bounds its mass by $`O(\sqrt{|x|})`$, uniformly even as $`\Re x\downarrow2`$. Indeed the integrals of $`|s-b|^{-1/2}/(1+s^2)`$ over $`s\ge0`$ are bounded uniformly in real $b$ by splitting at $`|s-b|=1`$. For the two segments use (4). Using $`|x|\ge r-1`$, $`|B-C|=4|x-2|^2/|4-x|`$ and $`|4-x|\le 3+r`$, the pairwise distances among $0,B,C$ are at least $`c_\delta/(1+r)`$. In disks of a third of this latter radius around the three points, (4) is bounded by a polynomial in $1+r$ times the inverse square root of the distance to the center. This is integrable uniformly along each straight segment. Outside the disks the bound and length are polynomial. Consequently the mass is bounded for bounded $r$, and at most polynomial in $N$ in general.

If $r$ stays bounded, the real density $`W_{x_0}d\sigma/du`$ is bounded below on $`(0,1)`$ by a positive constant. Every nonnegative polynomial of degree at most $N$ on an interval has supremum at most $`(N+1)^2`$ times its uniform average, by expanding in the rescaled Legendre polynomials and bounding the degree-$`j`$ term by $`2j+1`$ times the average. Thus in the bound (1) we may replace each $\nu$ by $`W_{x_0}d\sigma`$ at a cost of $`O((N+1)^2)`$ per variable. This costs $`\exp(o(N))`$ in total. Equation (12) gives exponential decay relative to $D(x_0)$.

For $`r\to\infty`$ use $a=1/r$. On $`u\ge a`$ we have

```math
 d\nu(u)\le (1+O(r^{-1/2}))\,d\sigma(u).
 \tag{13}
```

This is immediate in (3). On the two-segment path the first segment takes only $`O(r^{-2})`$ of the arclength. On the second one $`|z-B|=L(1-u)`$ and $`Lu-2|C|\le |z|\le Lu`$. Thus $`|z|\ge Lu(1-O(1/r))`$ here. The outside radicand in (2) differs from one by $`O(r^{-1/2})`$ on either bank. Bounding the jump by the sum of the two moduli, with the factor $`L/(2\pi)`$, proves (13).

On $[0,a]$ the polynomial supremum bound instead costs a factor at most $`M=(N+2)^d`$ for some fixed $d$, relative to $d\sigma$. Indeed the mass there is polynomial, $`1/a=r=O(\sqrt N)`$, and the arcsine density is bounded below. Make these comparisons on each interval one variable at a time on the nonnegative polynomial $P$. By (1), (5), (7) and (11),

```math
 \frac{|D(x)|}{D(x_0)}
 \le \left(\frac{L}{4x_0}\right)^N
 \exp\left(O\left(m/\sqrt r+(m/\sqrt r+\log(N+2))\log(N+2)\right)\right).
```

The error exponent is $`o(N/r)`$ because $`m=O(\sqrt N)`$ and $`r=O(\sqrt N)`$. Hence (12) gives the required tail bound in this case too. The positive central contribution in (8) proves the theorem.
