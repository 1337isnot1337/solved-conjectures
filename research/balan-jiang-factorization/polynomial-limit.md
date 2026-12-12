# How far the spectral approximation argument can go

The [upper bound](README.md) for [Oberwolfach Problem 11](https://ems.press/content/serial-article-files/49476#page=12) uses polynomials with small coefficient sum and charges the squared residual at the general dimensional rate. Can one save another logarithm by adapting those polynomials to the spectrum, allowing a sum of squares, or choosing them separately for individual columns?

The answer is negative for the approximation error specified here. The examples even admit **optimal positive factorizations of cost ratio one**. Any stronger general upper bound will have to use other information, for instance the actual entrywise cost of the residual. This is a limitation of a method in [issue 1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513), with no improvement to the bounds for the original problem.

## Statement

For integers $m\ge 3$ and $n\ge C m^6$ there exists a real symmetric positive definite stochastic circulant $B$ of order $n$ with eigenvalues $x_k$ such that, for **every** real polynomial $r$ of degree at most $2m$ nonnegative on the whole real line,

```math
 \frac1n\sum_{k:\, x_k\le 1/2}
       \big(\sqrt{x_k}-\sqrt{r(x_k)}\big)^2\ge \frac c{m^2}.
```

Here and below $c,C$ denote positive absolute constants which may change. This includes $r=\sum_j |p_j|^2$ on the real line for any finite collection of complex polynomials of degree at most $m$. Using one polynomial approximating the square root uniformly already gives this order of squared error by the [upper-bound argument](README.md).

Let $S$ be the cyclic shift and set

```math
 a=m^{-2},\qquad b=1/2,\qquad q=\frac{m-1}{m+1},
 \qquad Z=(1-q)(I-q S)^{-1},\qquad B=ZZ^* .
```

The entries of $Z$ are nonnegative by the geometric series, with all row and column sums one. The displayed factorization costs $n$, the sum of all entries of $B$, and the triangle inequality gives this lower bound for any factorization. Diagonalizing by the unitary Fourier matrix gives $x_k=x(2\pi k/n)$ for $0\le k\lt n$, where

```math
 x(\theta)=\frac{(1-q)^2}{1+q^2-2q\cos\theta}
           =\frac{a}{a+(1-a)\sin^2(\theta/2)} .
```

The distribution of this function under uniform measure on the circle has density

```math
 d\nu(x)=\frac{\sqrt a\,dx}{\pi x\sqrt{(x-a)(1-x)}} ,
 \qquad a\lt x\lt 1 ,
```

by substitution from the arcsine law of $\sin^2(\theta/2)$.

## A weighted extrapolation estimate

For any real polynomial $h$ of degree at most $2m$ we claim

```math
 |h(-a)|\le C\int_a^b |h(x)|\frac a x\,d\nu(x).
```

Write $t=(x-a)/(b-a)$, $z=1-2t$ and $`z_*=z(-a)=1+4a/(b-a)`$. Let $T_j$ be the Chebyshev polynomials of the first kind. Use the polynomials

```math
 F(z)=\frac{1-T_m(z)}{m^2(1-z)},\qquad
 W(z)=\frac{1+z}{2} F(z)^2 .
```

Take $F(1)=1$. For $z=\cos u$, the quotient is the squared modulus of the average of $1,e^{iu},\ldots,e^{i(m-1)u}$. Hence on the interval $0\le F\le 1$ and $F\le 1/(m^2t)$ when $t>0$. In particular $0\le W(z(x))\le C(b-x)(a/x)^2$. Also $`W(z_*)\ge 1`$, by writing $`z_*=\cosh v`$ and using $\sinh(mv/2)\ge m\sinh(v/2)$.

For $d\rho=dx/(\pi\sqrt{(x-a)(b-x)})$, the cosine expansion of $hW$ of degree at most $4m$ gives

```math
 h(-a)W(z_*)=\int_a^b h(x)W(z(x))
 \left(1+2\sum_{j=1}^{4m} T_j(z_*)T_j(z(x))\right)d\rho(x).
```

Since $v\le C/m$, the kernel in parentheses has modulus at most $Cm$. The change of measure gives

```math
 m W(z(x))\frac{d\rho}{d\nu}(x)
 \le C m (b-x)\frac{a^2}{x^2}\frac{x\sqrt{1-x}}{\sqrt{a(b-x)}}
 \le C\frac a x .
```

This proves the claim.

## From the circle to finitely many points

Put $M=\max_{[a,b]} |h|$ and let $I$ be the integral of $|h|a/x$ against $\nu$ on this interval. Markov's polynomial inequality bounds $|h'|$ there by $Cm^2M$, since $b-a\ge 7/18$. Thus $|h|\ge M/2$ on a subinterval of length at least $c/m^2$. Throughout the interval $a/x\ge a$ and the density of $\nu$ is at least $c/m$. Consequently $I\ge cM/m^5$.

On each half-circle $x(\theta)$ is monotone. The total variation of $|h|$ on $[a,b]$ is at most $CmM$ by splitting at the critical points of $h$, including the constant case directly. Multiplication by the monotone factor $a/x\le 1$ and extension by zero outside the interval therefore give variation at most $CmM$ around the circle. The error of the equal-mesh average is at most this variation divided by $n$, by comparison on each mesh interval. For $n\ge C m^6$ it is at most $I/2$. We have proved

```math
 |h(-a)|\le \frac C n\sum_{k:\,x_k\le b} |h(x_k)|\frac a{x_k}.
```

Now take $h=r-x$. We have $h(-a)\ge a$. Write $e=\sqrt{r(x)}-\sqrt x$. On $[a,b]$,

```math
 \frac a x |h|\le \frac a x e^2+\frac{2a}{\sqrt x}|e|
 \le e^2+2\sqrt a\, |e|.
```

If $E$ is the squared error average in the statement, Cauchy–Schwarz yields $a\le C(E+2\sqrt{aE})$. This forces $E\ge ca$, as asserted.

## Free choice of polynomials by column

Fix $D\ge 0$ and take $m=\lceil(D+2)\log_2 n\rceil$ for all sufficiently large $n$. In each column $i$ allow a different vector polynomial $P_i(x)=\sum_{\ell\ge0}v_{i,\ell}x^\ell$ of arbitrary finite degree, with $`\sum_\ell\|v_{i,\ell}\|_2\le n^D`$. On $[a,b]$ the tail after degree $m$ has norm at most $n^{-2}$. Apply the statement to the squared norm of the truncation and use the reverse triangle inequality in the finite sample norm. This gives, uniformly in $i$,

```math
 \left(\frac1n\sum_{k:\,x_k\le b}
   \big(\sqrt{x_k}-\|P_i(x_k)\|_2\big)^2\right)^{1/2}
 \ge \frac{c_D}{\log n}.
```

In particular this bounds from below the Euclidean error in approximating $B^{1/2}e_i$ by a polynomial in $B$ applied to $e_i$, since every coordinate vector has Fourier coefficients of the same modulus $1/\sqrt n$. For a vector polynomial the conclusion concerns the displayed spectral magnitude criterion. It imposes no constraint on arbitrary factorizations mixing the columns.

## Scope and checks

This note uses only cosine orthogonality, elementary estimates and the classical Markov inequality. The [exact checks](check_polynomial_limit.py) test the shifted geometric inverse, the Fejér polynomial identity and reproduction of all basis polynomials in sample degrees. They do not certify the inequalities in the proof. Written argument, 12 December 2026. No independent or Lean review.

The [original audit](REVIEW.md) and [path audit](paths-audit.md) discuss the open problem. A follow-up screen included the [Bandeira–Mixon–Steinerberger paper](https://doi.org/10.1016/j.acha.2024.101696), [Balan–Jiang](https://arxiv.org/abs/2409.20372), [Vaseghi version 4](https://doi.org/10.5281/zenodo.25090762), journal and preprint records, author materials and the repository's [listed prior-art venues](../../docs/prior-art-venues.md). Some citation requests were rate limited and some large indexes had only metadata or partial coverage. I found no sharp general order. No priority claim is made for the approximation tools.
