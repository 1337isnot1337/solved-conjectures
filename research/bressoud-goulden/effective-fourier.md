# Fourier estimates for the effective major-index criterion

[Theorem and proof](effective.md) · [Sources and supporting checks](effective-sources.md)

Use the notation of the theorem. We work under

```math
 0\lt Q\le 1,\qquad A=HQ^2\ge144,\qquad A Q^4\ge324(1-Q)^2,\qquad
 \sigma=N\sqrt{H/12}.
```

Fix any complete deletion order. Discard trivial Gaussian binomials. In each rectangle $`G(m,n)`$ take $`1\le m\le n`$, $`B=m+n=S-1`$, where $`S`$ is the mass just before this deletion. Put

```math
 \rho=mn/B,\qquad g=mn(B+1)/12,\qquad r=\sum g/\sigma^2\in[Q,1].
```

Let $`\Psi(t)`$ denote a single centered characteristic function and $`P(t)`$ the product. The two estimates we need are

```math
 \begin{aligned}
 \left|P(u/\sigma)-e^{-r u^2/2}\right|
 &\le \frac{0.17u^4}{H}e^{-Q u^2/2}
 &&(0\le u\le\sqrt H/2),
 \\ \sqrt{2/\pi}\left(
 \int_{\sqrt H/2}^{\pi\sigma} u^j |P(u/\sigma)|\,du
 +\int_{\sqrt H/2}^\infty u^j e^{-Q u^2/2}\,du\right)
 &\lt 0.007 &&(j=1,2).
 \end{aligned}
```

All estimates are uniform in the order. Phases of modulus one do not affect the second bound.

## Up to the first zero

Write $`\mathrm{sinc}(x)=\sin(x)/x`$, with value one at zero. The Gaussian product formula gives

```math
 \Psi(t)=\prod_{i=1}^m
 \frac{\mathrm{sinc}((n+i)t/2)}{\mathrm{sinc}(it/2)}.
```

For $`0\le t\lt 2\pi/B`$, expand the logarithm by Euler's sine product. Each contribution to $`-\log\Psi(t)`$ is

```math
 \sum_{l\ge1}(a^l-b^l)/l,\qquad
 a=((n+i)t/(2\pi k))^2,\quad b=(it/(2\pi k))^2,\quad k\ge1.
```

The linear terms in $`a,b`$ sum to $`g t^2/2`$. All others are nonnegative. Thus $`0\le\Psi(t)\le e^{-g t^2/2}`$ up to and including the first zero. For $`t=u/\sigma`$ in the first estimate, $`a\le\zeta=3u^2/(\pi^2 H)\le3/(4\pi^2)`$. Since $`(a^l-b^l)/l\le(a-b)\zeta^{l-1}`$, the total excess in $`-\log P(t)`$ over $`r u^2/2`$ is at most

```math
 \frac{r u^2}{2}\frac{\zeta}{1-\zeta}
 \le\frac{3u^4}{2(\pi^2-3/4)H}\lt\frac{0.17u^4}{H}
```

for positive $`u`$, with equality at zero in the weak bound. This proves the first estimate.

Until $`u=2\pi\sigma/N`$ the product is bounded by $`e^{-Q u^2/2}`$. The two Gaussian tails together cost less than $`0.0001`$ in the second estimate. Indeed after the substitution $`v=\sqrt Q u`$, the lower limit is at least $`x=6/\sqrt Q`$. Both tails together cost at most

```math
 2Q^{-3/2}(x+1/x)e^{-x^2/2},
```

by integrating $`v^2 e^{-v^2/2}`$ by parts. This is decreasing in $`x\ge6`$ after replacing $`Q^{-3/2}`$ by $`(x/6)^3`$.

## Frequencies past the first zeros

For $`2\pi/N\le t\le\pi`$ let $`y=Nt`$. Retain just the nontrivial factors with $`S\ge\sqrt Q N/2`$ for purposes of bounding the modulus, and sum $`R=\sum\rho`$ over these factors. The omitted final segment contributes at most $`QV/4`$ to the variance. Indeed its total Gaussian variance is bounded by its own transitive variance and its own $`H`$ is at most the original $`H`$ by the monotonicity proved in the [main argument](effective.md). Therefore

```math
 R\ge 3 QH/4\ge108/Q,\qquad
 B\ge0.49\sqrt Q N\ge200
```

on the retained factors. Here $`12g=\rho B(B+1)\le\rho N^2`$ and $`N\ge3H-3/2\ge432/Q^2-3/2`$. We claim

```math
 |P(t)|\le e^{-0.39 QR}
  \min\left(1,\left(\frac{100R}{\sqrt Q y}\right)^{R/2}\right).
 \tag{1}
```

For $`Bt\le2\pi`$ the first-zero bound gives the desired exponential for that factor, since $`g t^2/2\ge\rho(0.49\cdot2\pi)^2Q/24\ge0.39Q\rho`$. For larger $`Bt`$ use the subset description. Up to a phase the factor is the elementary symmetric function $`e_m`$ of $`e^{iht}`$ for $`1\le h\le B`$, divided by $`\binom Bm`$. Put

```math
 f=\frac1B\left|\sum_{h=1}^B e^{iht}\right|
 \le\frac1{B\sin(t/2)}
 \le\frac1{B\sin(\pi/B)}\lt 0.32.
```

The last inequality follows from $`B\ge200`$ and $`\sin x\ge x-x^3/6`$.

**When $`\rho\ge12`$**, put $`p=m/B`$. Take the coefficient of degree $`m`$ in $`\prod_h(1-p+p z e^{iht})`$ and divide by the probability that a binomial variable of parameters $`B,p`$ equals $`m`$. On the unit circle each squared modulus is $`1-2p(1-p)(1-\cos(ht+\arg z))`$. The coefficient has modulus at most $`\exp(-\rho(1-f))`$. The binomial has mode $`m`$ and variance $`\rho`$. At least $`3/4`$ of its mass lies within $`2\sqrt\rho`$ of the mean, so the reciprocal mode probability is at most $`(4\sqrt\rho+1)4/3\le6\sqrt\rho`$. As $`\log(6\sqrt\rho)\le0.26\rho`$ for $`\rho\ge12`$, this gives $`|\Psi(t)|\le e^{-0.42\rho}`$.

**For smaller $`\rho`$** we use a bound also useful at large $`y`$. Set $`\kappa=(m-1)/(B-m+1)`$. Then

```math
 |\Psi(t)|\le\alpha^m\quad\text{if}\quad
 \alpha\gt\kappa,\qquad
 (1+\kappa)\left(f+\frac{\kappa}{\alpha-\kappa}\right)\le\alpha .
 \tag{2}
```

Indeed for each $`k\le m`$ Newton's identity expresses $`k e_k`$ as an alternating sum of $`e_{k-l}`$ times the $`l`$-th power sum for $`1\le l\le k`$. The power sum has modulus at most $`Bf`$ for $`l=1`$ and at most $`B`$ otherwise. Divide by $`k\binom Bk=(B-k+1)\binom B{k-1}`$ and use $`\binom B{k-l}/\binom B{k-1}\le\kappa^{l-1}`$. Induction from $`e_0=1`$ and the geometric series give (2). If $`\rho\lt12`$ then $`m\le12`$ because $`13(1-13/200)\gt12`$ and $`m\le B/2`$. Hence $`\kappa\le11/189`$ and $`\alpha=0.6`$ works. Since $`m\ge\rho`$ this proves the exponential part of (1) in all cases.

**For $`y\ge100R/\sqrt Q`$**, set $`z=R/(\sqrt Q y)\le0.01`$. For every retained factor, $`f\le\pi/(Bt)\le7z`$ and $`m/B\le2R/B\le13z`$ by $`t\le\pi`$. Thus $`\kappa\le15z`$. Now $`\alpha=6\sqrt z`$ works in (2), since its left side is at most $`1.15(0.7+15/4.5)\sqrt z`$. Multiplication and $`\sum m\ge R`$ give $`(0.6)^R(100z)^{R/2}`$, proving (1).

## Integration

Set $`U=100 R \sqrt{H/12}/\sqrt Q`$. Integrating (1) with $`t=u/\sigma`$ from $`2\pi\sigma/N`$ to $`\pi\sigma`$ gives

```math
 \int u^j|P(u/\sigma)|\,du
 \le e^{-0.39 QR} U^{j+1}
 \left(\frac{1}{j+1}+\frac{1}{R/2-j-1}\right)
 \le e^{-0.39 QR} U^3.
```

Since $`QR\ge108`$, the bound decreases with $`R`$. At $`R=3QH/4`$ it becomes

```math
 (75/\sqrt{12})^3 A^{9/2} Q^{-15/2}e^{-0.2925 A}.
```

We have $`1/Q\le2(A/144)^{1/4}`$. For $`Q\ge1/2`$ this follows from $`A\ge144`$, and otherwise from $`AQ^4\ge81`$. After this substitution the bound decreases for $`A\ge144`$ and is less than $`0.005`$ there. Together with the two Gaussian tails this proves the stated estimates.
