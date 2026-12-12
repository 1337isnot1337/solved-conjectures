# A trace bound for positive semidefinite permanents

Let $J$ be the $n$ by $n$ matrix with every entry $1/n$ and put $`d_n=n!/n^n`$. Define
```math
 L(q)=\frac{q}{1-q}+\log(1-q).
```

**Theorem.** Suppose $n\ge2$, $`0\lt q\lt1`$, and $T$ is a real positive semidefinite matrix with $`T\mathbf1=0`$ and operator norm at most $q$. Then
```math
 \log\frac{\mathop{\mathrm{per}}(J+T)}{d_n}
 \ \le\ \frac{n}{n-1}\frac{\mathrm{tr}\,T}{q}L(q).
 \tag{1}
```

No entrywise lower bound on $J+T$ is needed. For each fixed $`0\lt q\le1/2`$ the coefficient of the trace is asymptotically sharp as $n$ tends to infinity. The application to [Gyires's conjecture](README.md) takes $`T=AA^T-J`$. See the [sources and checks](AUDIT.md).

## Splitting off a common Gaussian

Throughout, a standard complex Gaussian has density $`e^{-\lvert z\rvert^2}/\pi`$. Write $`C=qJ+T`$, so $`0\preceq C\preceq qI`$ and $`q/n\le C_{ii}\le q`$. Put
```math
 p_i=\frac{q}{C_{ii}},\qquad r_i=\frac{n}{p_i}.
```
In particular $`1\le p_i,r_i\le n`$. Take a centered circular complex Gaussian vector $W$ with real covariance $nC$ and an independent standard complex Gaussian $Z$. The vector with entries $`\sqrt{1-q}\,Z+W_i`$ has covariance $n(J+T)$. The expectation of the product of their squared moduli equals the permanent of that covariance. Indeed expand the entries in independent standard complex Gaussians. A monomial and a conjugate monomial integrate to zero unless their exponent vectors coincide, when the answer is the product of the factorials. This counts the pairings in the permanent expansion.

Condition on $Z$. By [Chen, Dafnis and Paouris, Theorem 1(i)](https://arxiv.org/pdf/1306.2410v2#page=1) on the real and imaginary parts grouped into pairs, Hölder's inequality holds for the blocks $W_i$ with powers $p_i$. The joint real covariance is $nC/2$ tensored with the two-dimensional identity. Multiplying each diagonal block by $p_i$ gives $nq/2$ times the identity, which dominates it. Thus
```math
 n^n\mathop{\mathrm{per}}(J+T)
 \le\mathbb E_Z\prod_i
 \left(\mathbb E_g\left|\sqrt{1-q}\,Z+\sqrt{r_iq}\,g\right|^{2p_i}\right)^{1/p_i},
```
where $g$ is a standard complex Gaussian independent of $Z$.

Use ordinary Hölder in $Z$ with all exponents $n$. For $`1\le p\le n`$ real and $r=n/p$, set
```math
 F_{n,p}(s)=\frac{1}{n!}\mathbb E_Z
 \left(\mathbb E_g\left|\sqrt{1-s}\,Z+\sqrt{rs}\,g\right|^{2p}\right)^r,
 \qquad 0\le s\lt1 .
```
The left side of (1) is at most $`n^{-1}\sum_i\log F_{n,p_i}(q)`$. We will prove
```math
 \log F_{n,p}(q)\le \frac{n}{n-1}(r-1)L(q).
 \tag{2}
```
Since $`\sum_i(r_i-1)=n\,\mathrm{tr}(T)/q`$, this suffices.

## A concavity calculation

For $`t\ge0`$ write
```math
 h(t)=\mathbb E|\sqrt{t}+g|^{2p},\qquad
 v=\frac{h'}h,\qquad w=tv,\qquad b=\frac1v .
```
Polar integration after translating the Gaussian gives
```math
 h(t)=e^{-t}\sum_{j\ge0}\frac{\Gamma(p+j+1)}{(j!)^2}t^j,
 \qquad t h''+(1+t)h'-p h=0.
 \tag{3}
```
For the series, expand the two exponential factors from the translation before integrating over the angle. Equal powers survive, and the remaining radial integral is a gamma integral. The series converges locally uniformly with all derivatives. The equation follows by comparing its coefficients. Here $`h'(0)=p h(0)`$ and $`h'\gt0`$ by (3), since at a first positive zero of $h'$ the equation would give $`h''\gt0`$.

**Claim.** The function $b$ is concave. For $p=1$ it is $1+t$. Otherwise define $`k=t h''/h'`$. Equation (3) and its derivative give
```math
 pb=1+t+k,\qquad
 k'=p-1-k-\frac{k+k^2}{t}.
 \tag{4}
```
We have $k(0)=0$, $k'(0)=(p-1)/2$ and $`k''(0)=-2(k'(0)+k'(0)^2)/3\lt0`$ from the power series. Differentiating (4),
```math
 k''=-\left(1+\frac{1+2k}{t}\right)k'
        +\frac{k+k^2}{t^2}.
```
At a first positive zero of $k'$ this would give $`k''\gt0`$. Hence $`k'\gt0`$. At a positive zero of $k''$, differentiating once more and using the preceding identity gives
```math
 k'''=-\frac{2}{t}\big((k')^2+k'\big)\lt0 .
```
Consequently $k''$ has no first zero, proving the claim. Also $`k\to p-1`$ by (4), since it is increasing, bounded above by $p-1$, and any smaller limit would keep $k'$ bounded away from zero. Its decreasing integrable derivative satisfies $`tk'(t)\to0`$ by integration over $[t/2,t]$.

The consequence we need is the pointwise inequality
```math
 (n-1)w'\ \le\ n v^2+p v' .
 \tag{5}
```
In fact, after division by $v^2$ and rearrangement this says
```math
 (n-1)(b-tb')+pb'\le n .
```
The derivative of the left side is $`(p-(n-1)t)b''`$, so its supremum is at an endpoint. At infinity it tends to $n$ by (4) and the limits just proved. At zero its value is $`(n-1)/p+(p+1)/2`$, at most $n$ since $`(p-1)(2n-2-p)\ge0`$. The linear case $p=1$ gives equality in (5).

## Integrating the differential inequality

For $`0\lt s\lt1`$ define
```math
 H_s(z)=\mathbb E_g|z+\sqrt{rs}\,g|^{2p}
       =(rs)^p h\left(\frac{|z|^2}{rs}\right).
```
Let $`\Delta_c=(\partial_x^2+\partial_y^2)/4`$ for $z=x+iy$. Gaussian convolution of variance $rs$ solves $`\partial_s H_s=r\Delta_c H_s`$. In the outer integral of $H_s^r$ the variance is $1-s$. Its derivative therefore contributes $`-\Delta_c(H_s^r)`$ after integration by parts. By the chain rule
```math
 \partial_s(H_s^r)-\Delta_c(H_s^r)
    =r(r-1)H_s^r\Delta_c\log H_s .
```
All differentiations here are on compact subintervals of $`(0,1)`$. The Gaussian convolutions and their derivatives have at most polynomial growth, and $H_s$ is bounded below there by its positive value at zero. Thus the boundary terms vanish. At zero, dominated convergence gives $F_{n,p}(0)=1$.

With $`t=|z|^2/(rs)`$, the radial Laplacian gives $`\Delta_c\log H_s=w'(t)/(rs)`$. Let angle brackets denote expectation for the probability density proportional to
```math
 h(t)^r e^{-r a t},\quad t\ge0,\qquad a=\frac{s}{1-s}.
```
This density includes the weight $H_s^r$ in the outer integral. We have
```math
 \frac{d}{ds}\log F_{n,p}(s)=\frac{r-1}{s}\langle w'\rangle.
```
Integrate the derivative of the unnormalized density on the half-line, then the derivative of $v$ times that density. The boundary terms at zero are nonpositive in both integrations. This yields
```math
 \langle v\rangle\le a,\qquad
 \langle v'+r v^2\rangle\le r a\langle v\rangle\le r a^2 .
```
By (5), $`\langle w'\rangle\le n a^2/(n-1)`$. Since $`L'(s)=s/(1-s)^2`$, the derivative bound integrates to (2). This proves (1).

## Sharpness of the leading term

For $T=q(I-J)$ the normalized permanent is
```math
 (1-q)^n\sum_{j=0}^n\frac{(nq/(1-q))^j}{j!},
```
by expanding on the diagonal. For fixed $`0\lt q\le1/2`$ this is $`e^{nL(q)}`$ times the probability that a Poisson variable of mean $`nq/(1-q)`$ is at most $n$. The mass at the integer part of the mean alone has logarithm $`O(\log n)`$ by Stirling's formula. Thus the logarithm of the normalized permanent divided by $n$ tends to $L(q)$, exactly the rate in (1).
