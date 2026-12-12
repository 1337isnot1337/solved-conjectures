# A fourth-root bound for the nonconstant Eisenstein remainder

Let $`F`$ range over the bounded-Salem trace fields of CR1, with $`d=[F:\mathbb Q]`$, $`D=|\mathop{\rm disc} F|`$ and $`d,D^{1/d}\to\infty`$. Write $`s_t=1/2+it`$, $`L=1+|t|`$, $`U=U_*(z)`$, and $`R_z(s_t)=E(z,s_t)-U^{s_t}-\phi(s_t)U^{1-s_t}`$. Uniformly in $`z,t`$,

```math
 |R_z(s_t)|\le C_B^d L^{2d+1}
 \begin{cases}
  1+\min(\sqrt{DU},U^{-1/2}),& U\le D,
  \\ (D/U)^{3/2},&U>D .
 \end{cases}                                                           \tag{FRE1}
```

The global upper bound is $`C_B^d L^{2d+1}D^{1/4}`$. The two terms in the minimum coincide at $`U=D^{-1/2}`$. Outside $`D^{-1/2-\delta}\le U\le D^{-1/2+\delta}`$, the height factor in FRE1 is at most $`1+D^{1/4-\delta/2}`$ for $`0<\delta\le1/2`$. The argument also bounds the fluctuations on every fixed cusp torus. [Scattering normalization HC2](second-moment-for-coverage-by-the-adapted-cusps.md#the-scalar-series-on-the-adapted-component). [Complementary height estimate CR8](critical-spectrum-after-removing-the-maximal-line.md#the-height-at-which-the-remainder-estimate-is-largest).

## The adapted Fourier expansion

Choose any rational line, of normalized height $`y`$, translation ideal $`\mathfrak a`$, physical imaginary coordinates $`v_j`$ with $`\prod_j v_j=y N\mathfrak a`$, and horizontal coordinate $`x`$. Denote $`E(z,s_t)-y^{s_t}-\phi(s_t)y^{1-s_t}`$ by $`R_y(x,t)`$. For $`0\ne\xi\in\mathfrak D^{-1}\mathfrak a^{-1}`$, let $`\lambda_j=v_j\xi_j`$ and $`\mathfrak m=(\xi)\mathfrak D\mathfrak a`$. Then $`N\mathfrak m=(D/y)\prod_j|\lambda_j|`$. The probability Fourier coefficient on this torus satisfies

```math
 |\widehat R_y(\xi,t)|\le (2\sqrt\pi)^d\sqrt{y/D}\,
  \frac{\tau_F(\mathfrak m)}{|\zeta_F(1+2it)|}
  \prod_j\frac{|K_{it}(2\pi|\lambda_j|)|}{|\Gamma(1/2+it)|}.          \tag{FRE2}
```

The constant coefficient is zero. To check the normalization, take $`\mathop{\rm Re}s>1`$ and tile each slope class over the horizontal torus using CM3. For frequency $`\xi`$ this gives $`y^{1-s}/\sqrt D`$ times the product of the real Fourier transforms of $`(1+w^2)^{-s}`$ and the sum $`\sum_{\mathfrak b} c_{\mathfrak b}(\mathfrak m)(N\mathfrak b)^{-2s}`$. The Ramanujan-sum formula HCF2 evaluates that ideal series as $`\sum_{\mathfrak l\mid\mathfrak m}(N\mathfrak l)^{1-2s}/\zeta_F(2s)`$. The real transform at $`\lambda_j`$ is $`2\pi^s|\lambda_j|^{s-1/2}K_{s-1/2}(2\pi|\lambda_j|)/\Gamma(s)`$. It follows by inserting the gamma integral for the power and Fourier transforming the Gaussian. Continue each coefficient to $`s_t`$ via the completed all-cusp expansion. The finite divisor sum has modulus at most $`\tau_F(\mathfrak m)`$ there. At $`t=0`$ take the continuous reciprocal zeta value zero. [Horizontal tiling and ideal sums HCF2](ramanujan-sums-on-the-whole-embedded-cusp-region.md#fourier-coefficients-at-a-fixed-height-and-shape). [Completed expansion in all cusp charts, Estala Arias, pp. 11–12](https://arxiv.org/pdf/1112.1146#page=11).

## Positive box estimates for the Bessel weights

For an absolute $`a>0`$,

```math
 \frac{|K_{it}(2\pi b)|}{|\Gamma(1/2+it)|}\le C K_0(a b/L),\qquad b>0.
                                                                    \tag{FRE3}
```

Use $`2K_{it}(x)=\int_{\mathbb R}e^{-x\cosh v+itv}dv`$. For $`t\ne0`$ shift the contour by $`i\mathop{\rm sgn}(t)(\pi/2-1/L)`$. The vertical ends tend to zero since the cosine is positive on this closed shift interval. The integrand gains $`e^{-|t|(\pi/2-1/L)}`$, and $`\sin(1/L)\ge(\sin1)/L`$ in the remaining positive integral. Use $`|\Gamma(1/2+it)|^2=\pi/\cosh(\pi t)`$. At $`t=0`$ monotonicity gives the bound directly. [Macdonald integral](https://dlmf.nist.gov/10.32.E9). [Gamma modulus](https://dlmf.nist.gov/5.4.E4).

Take $`\eta=8/\log d\le1/4`$ for all sufficiently large $`d`$. Every integral ideal $`\mathfrak m`$ satisfies $`\tau_F(\mathfrak m)\le C_B^d(N\mathfrak m)^\eta`$. At a prime of norm $`q>d^{1/8}`$ we have $`k+1\le q^{\eta k}`$ for all $`k\ge0`$. Each smaller prime costs a further factor at most $`\sup_k(k+1)2^{-\eta k}\le C/\eta`$, and SM3 gives $`o_B(d/\log d)`$ such primes. This argument works at arbitrary norm. [Trace-field prime-ideal count SM3](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

For $`j=1,2`$ consider the sum of $`\tau_F(\mathfrak m)^j\prod_i K_0(a|\lambda_i|/L)^j`$ over nonzero $`\xi`$. Write $`G(b)=K_0(ab/L)^j`$. This positive decreasing function is a mixture of interval indicators with measure $`-G'(w)dw`$, since $`G(b)=\int_b^\infty -G'(w)dw`$. The product therefore counts points in centered boxes $`|\lambda_i|\le w_i`$ integrated with the product of these positive measures. Put $`V=(D/y)\prod_i w_i`$. Any such nonzero point has $`1\le N\mathfrak m\le V`$, so boxes with $`V<1`$ contribute zero. For $`V\ge1`$, GI1 bounds their nonzero count by $`C^d(\sqrt V+V/\sqrt D)`$. After the ideal divisor weights, the bound is $`C_B^d(V^{1/2+j\eta}+V^{1+j\eta}/\sqrt D)`$. It is valid for every box by the exclusion just proved. [Translated ideal boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

For $`1/2\le q\le3/2`$, the moment $`\int_0^\infty w^q(-G'(w))dw`$ is at most $`C L^q`$ uniformly for both $`j`$. Integration by parts and scaling reduce it to $`L^q q a^{-q}\int_0^\infty h^{q-1}K_0(h)^jdh`$. The Bessel integral in FRE3 gives $`K_0(h)\ll1+|\log h|`$ below one and exponential decay above one. Tonelli now bounds the entire divisor-weighted sum by

```math
 C_B^d\left[
 (D/y)^{1/2+j\eta} L^{(1/2+j\eta)d}
 +D^{-1/2}(D/y)^{1+j\eta} L^{(1+j\eta)d}\right].
```

For $`y\ge(\pi/4)^d/D`$, LF2 gives $`(D/y)^{j\eta}\le C_B^d`$. By GS5 the critical inverse zeta costs at most $`C_B^d L`$. Apply the last display with $`j=1`$ to the absolute coefficient sum of FRE2. Apply it with $`j=2`$ and use horizontal Parseval for the second bound. This proves

```math
 \sup_x |R_y(x,t)|\le C_B^d L^{2d+1}(1+y^{-1/2}),
 \qquad
 \langle |R_y(x,t)|^2\rangle_x\le
 C_B^d L^{2d+2}\left(\sqrt{y/D}+D^{-1/2}\right).                     \tag{FRE4}
```

The second estimate averages over the whole torus of the specified line, with shape held fixed. When selecting a maximizing line at a point of height at most one, its chart can vary across this torus. FRE1 uses the first, pointwise estimate at a maximizing line, whose height meets the lower cutoff by AH2. Combine it with the $`1+\sqrt{DU}`$ branch of CR8. For $`U>D`$ retain the second branch of CR8. [Critical division GS5](global-critical-mean-square-of-the-period-energy.md#uniform-critical-division). [Trace discriminant bound LF2](relative-lvalue-damping.md).

## Consequence for the period energy

Use CR6's explicit transform $`Z_{e,\theta}^{>T}`$ of the polarized cusp intensity, now with $`T=D^{1/2}`$. Fix $`0<b<\theta<\pi/2`$. The critical spectrum of each actual intensity satisfies, for almost every $`t`$,

```math
 |Z_e(s_t)-Z_{e,\theta}^{>T}(s_t)|\le C_{B,b,\theta}^d D^{1/4}e^{-bd|t|}\bar e,
 \qquad
 \|Pe\|_2^2\le \frac{C_{B,\theta}^d}K\left(D^{1/2}+Dq_e\right)\bar e^2,
 \quad q_e=\frac1{\bar e}\int_{U>e^{-a_\theta d}D^{1/2}}e\,d\mu.       \tag{FRE5}
```

The last two expressions assume $`\bar e>0`$. In the proof of CR6, FRE1 bounds the nonconstant term by $`C_B^d D^{1/4}`$ times the displayed spectral polynomial. For $`U\le T`$ the two radial terms have modulus at most $`2\sqrt T=2D^{1/4}`$. The circle multiplier bound absorbs the polynomial and gives the signed estimate above. Squaring and integrating in $`dt/(4\pi K)`$ gives approximation error at most $`C_{B,b,\theta}^d D^{1/2}\bar e^2/K`$. In the remaining deep transform the positive-height moment from CR7 costs $`C_B^d\sqrt{Dq_e}\,\bar e`$ after moving the two real translates. This proves the projection estimate. The deep-cusp mass $`q_e`$ and the comparison with the sufficient projected-moment criterion remain open. [Polarized transform, multiplier and deep positive moment CR6–CR7](critical-spectrum-after-removing-the-maximal-line.md#approximating-the-critical-spectrum-from-the-disjoint-cusps).
