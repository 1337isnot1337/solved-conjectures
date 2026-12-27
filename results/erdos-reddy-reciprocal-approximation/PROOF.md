# The exact rate of reciprocal polynomial approximation on the half-line

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Problem 2 and the value of the limit

For a continuous positive function $`f`$ on $`[0,\infty)`$ put

```math
\lambda_{0,n}(1/f)=
\inf_{P}\ \sup_{x\ge0}\left|\frac{1}{f(x)}-\frac{1}{P(x)}\right|,
```

where $`P`$ ranges over real polynomials of degree at most $`n`$ without a zero on that half-line. A zero would give infinite error. The coefficients of $`P`$ have no sign or integrality restriction.

P. Erdős and A. R. Reddy ask the following question in Problem 2 of *Problems and results in rational approximation*, p. 33, <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=7>, and of *Rational Approximation*, p. 104, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=27>. Suppose that $`f(z)=\sum_{k\ge0}a_kz^k`$ is entire with $`a_k>0`$ for every $`k\ge0`$, has order $`0\lt\rho\lt\infty`$ and has equal lower type and type $`0\lt\omega=\tau\lt\infty`$. Does $`\lambda_{0,n}(1/f)^{1/n}`$ tend to $`1/\delta`$ for some $`\delta>1`$?

Write $`M_f(r)=\max_{|z|=r}|f(z)|`$. The lower type and type are the lower and upper limits of $`r^{-\rho}\log M_f(r)`$. See pp. 79–80, <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=3>. Nonnegative Taylor coefficients give $`M_f(r)=f(r)`$. Thus the growth assumption is exactly $`\log f(r)\sim\tau r^\rho`$. Conversely, this asymptotic also gives order $`\rho`$ by taking a second logarithm.

**Theorem.** Let $`f(z)=\sum_{k\ge0}a_kz^k`$ be entire, with $`a_0>0`$ and $`a_k\ge0`$ for $`k\ge1`$. Suppose $`\log f(r)\sim\tau r^\rho`$ as $`r\to+\infty`$ for fixed positive finite $`\rho,\tau`$. Let $`u`$ be the median of the beta distribution with parameters $`\rho,1/2`$, so

```math
\int_0^u\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt
=\frac12\int_0^1\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt .
```

Then

```math
\lim_{n\to\infty}\lambda_{0,n}(1/f)^{1/n}
=\frac{1-\sqrt{1-u}}{1+\sqrt{1-u}} .
```

Since $`0\lt u\lt1`$, the reciprocal of this expression gives the required $`\delta>1`$. For $`\rho=1`$ we get $`u=3/4`$ and the limit $`1/3`$. A. Schönhage proved this value for $`f(z)=e^z`$ in 1973, <https://doi.org/10.1016/0021-9045(73)90042-7>.

When $`P`$ is close to $`f`$ in relative error, the reciprocal error is comparable to $`|P-f|/f^2`$. We choose interpolation nodes whose product of distances compensates for this factor $`f^2`$ on the exponential scale. Interpolation at $`n+1`$ nodes gives one denominator. A divided difference at $`n+2`$ nodes with the same distribution eliminates every degree-$`n`$ denominator. The main point of the lower bound is to estimate that divided difference even when the Taylor coefficients have gaps.

## 2. A measure for the interpolation nodes

For $`n\ge1`$ put $`R_n=(n/\tau)^{1/\rho}`$, $`F_n(z)=f(R_nz)`$ and $`q(x)=x^\rho`$. The substitution $`P(z)\mapsto P(R_nz)`$ is a bijection on the admissible denominators. Hence $`\lambda_{0,n}(1/F_n)=\lambda_{0,n}(1/f)`$. On each bounded interval of $`[0,\infty)`$,

```math
\frac1n\log F_n(x)=q(x)+o(1)
```

uniformly. Pointwise convergence follows from the asymptotic for $`x>0`$ and from $`F_n(0)=a_0`$ at zero. The functions on the left are nondecreasing. Between successive points of a fixed fine mesh their values lie between the endpoint values, and $`q`$ is uniformly continuous there.

Define

```math
B=\int_0^1\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt,\qquad
I(v)=\frac1B\int_0^v\frac{t^{\rho-1}}{\sqrt{1-t}}\,dt,\qquad
b^\rho=B/2,\qquad s=b/u .
```

Thus $`I(u)=1/2`$ and $`s>b`$. For $`t>0`$ let $`\nu_t`$ be the arcsine probability measure on $`[0,t]`$, with density $`1/(\pi\sqrt{y(t-y)})`$ in the interior. Set

```math
\mu=\frac{2\rho}{B}\int_0^b t^{\rho-1}\nu_t\,dt,\qquad
U(x)=\int\log|x-y|\,d\mu(y).
```

The mass of $`\mu`$ is $`2b^\rho/B=1`$ and its support is $`[0,b]`$. For any interval $`J`$ of length $`h\le1`$, integration on the two sides of $`t/2`$ gives $`\nu_t(J)\le C\min(1,\sqrt{h/t})`$. The part of the mixture with $`t\le\sqrt h`$ has mass $`O(h^{\rho/2})`$. On the remaining part the bound is $`O(h^{1/4})`$. Consequently

```math
\mu(J)\le C h^\gamma,\qquad \gamma=\min(\rho/2,1/4)>0.
```

Replacing $`\log|x-y|`$ by $`\log\max(|x-y|,\eta)`$ increases the integral by

```math
\int_0^\eta\mu([x-v,x+v])\,\frac{dv}{v}=O(\eta^\gamma)
```

uniformly in $`x`$ as $`\eta\downarrow0`$. In particular $`U`$ is finite and continuous.

For $`0\le x\le t`$ the potential of $`\nu_t`$ is $`\log(t/4)`$. For $`x>t`$ one adds $`\int_t^x dv/\sqrt{v(v-t)}`$. To see this, substitute $`y=t(1+\cos\theta)/2`$ and use symmetry to average over the whole circle. With $`w=e^{i\theta}`$ and $`a=2x/t-1`$,

```math
|x-y|=\frac t4\,|w^2-2aw+1|.
```

The circular mean of $`\log|w-\alpha|`$ is $`\log\max(1,|\alpha|)`$ by Jensen's formula, including the integrable boundary case by a limit. For $`0\le x\le t`$ both roots have modulus one. For $`x>t`$ only the larger root contributes. Its logarithm $`\log(a+\sqrt{a^2-1})`$ vanishes at $`x=t`$ and has derivative $`1/\sqrt{x(x-t)}`$ for $`x>t`$.

Integrate the potential formula against the mixture. The constant term is integrable at zero since $`\rho>0`$. Tonelli's theorem applies to the nonnegative added integral. Substitution of $`t=xv`$ in its inner integral gives the continuous derivative for $`x>0`$,

```math
U'(x)=\frac{2\rho}{B}\int_0^{\min(x,b)}
       \frac{t^{\rho-1}}{\sqrt{x(x-t)}}\,dt
     =2q'(x)I(\min(1,b/x)).
```

With $`L=U(0)`$ it follows that

```math
U(x)-2q(x)=L\quad(0\le x\le b),\qquad
U(x)-2q(x)\lt L\quad(x>b).
```

The derivative of $`U-q`$ changes sign from positive to negative at $`s`$, where $`I(b/s)=1/2`$. Set

```math
A=U(s)-q(s)-L.
```

Strict increase of $`U-q`$ from $`b`$ to $`s`$ gives $`A>q(b)`$, and $`U(s)-2q(s)\lt L`$ gives $`A\lt q(s)`$. Integration by parts evaluates $`A`$. The factor $`2I(b/x)-1`$ equals one at $`b`$ and zero at $`s`$, so

```math
\begin{aligned}
A&=q(b)+\int_b^s q'(x)(2I(b/x)-1)\,dx
 \\ &=2\int_u^1 (b/t)^\rho I'(t)\,dt
 \\ &=\int_u^1\frac{dt}{t\sqrt{1-t}}
  =\log\frac{1+\sqrt{1-u}}{1-\sqrt{1-u}} .
\end{aligned}
```

It remains to show that the best error has logarithm $`-nA+o(n)`$.

## 3. Products at quantiles

Use $`N=n+1`$ or $`N=n+2`$. Let $`y_1\lt\cdots\lt y_N`$ have respective $`\mu`$-quantiles $`(j-1/2)/N`$, and set

```math
W_N(z)=\prod_{j=1}^N(z-y_j).
```

The interval bound rules out atoms, and full support makes the distribution function strictly increasing on $`[0,b]`$. Its inverse is continuous. Midpoint sums for this inverse show that the empirical measures of the nodes converge weakly to $`\mu`$ and $`y_N\to b`$.

We will use three estimates, with $`\log0=-\infty`$ in the first,

```math
\begin{aligned}
n^{-1}\log|W_N(x)|&\le U(x)+o(1) &&\text{on each fixed compact interval},
\\ n^{-1}\log W_N(s)&=U(s)+o(1),
\\ n^{-1}\log|W_N'(y_j)|&=U(y_j)+o(1) &&\text{uniformly in }j .
\end{aligned}
```

The second follows directly from $`s>b`$. For the first, fix $`0\lt\eta\lt1/2`$ and truncate the logarithm as in §2. The truncated empirical averages converge uniformly in $`x`$ on compact intervals by uniform continuity and a finite mesh in $`x`$. Removing the truncation can only lower the empirical sum. The change in the integral is $`O(\eta^\gamma)`$, uniformly on the interval.

For the derivative, omit the factor indexed by $`j`$. With the logarithm truncated, this changes the average by $`|\log\eta|/N`$ at $`x=y_j`$. If $`[y_j-v,y_j+v]`$ contains $`m`$ nodes, the mass between the extreme ones is $`(m-1)/N`$. Hence

```math
\frac1N\#\{i\ne j:|y_i-y_j|\le v\}
\le\mu([y_j-v,y_j+v]).
```

Integration against $`dv/v`$ from zero to $`\eta`$ bounds the cost of removing the truncation in this average by $`O(\eta^\gamma)`$ uniformly in $`j`$. First let $`n\to\infty`$ and then $`\eta\downarrow0`$. The displayed estimates use $`n`$ in place of $`N`$ in the normalization, which is valid since $`N/n\to1`$ and $`U`$ is bounded on compact intervals.

## 4. One denominator on the whole half-line

Take $`N=n+1`$ and let $`P_n`$ interpolate $`F_n`$ at the nodes in degree at most $`n`$. Fix $`0\lt\varepsilon\lt A-q(b)`$ and set $`X=(A-\varepsilon)^{1/\rho}`$. Then $`b\lt X\lt s`$.

For $`0\le x\le X`$ the residues at $`x`$ and the interpolation nodes give

```math
F_n(x)-P_n(x)=
\frac{W_N(x)}{2\pi i}
\int_{|z|=s}\frac{F_n(z)}{(z-x)W_N(z)}\,dz .
```

At a node the identity follows by continuity. On the circle, $`|F_n(z)|\le F_n(s)`$ by the coefficient signs, and $`|z-y_j|\ge s-y_j`$. Using §3 and $`q(s)-U(s)=-L-A`$ gives, uniformly on $`[0,X]`$,

```math
\begin{aligned}
|F_n(x)-P_n(x)|
&\le\frac{s}{s-X}\frac{F_n(s)|W_N(x)|}{W_N(s)}
\\ &\le\exp\{n[U(x)-L-A+o(1)]\}
\\ &\le\exp\{n[2q(x)-A+o(1)]\}.
\end{aligned}
```

Dividing by $`F_n(x)`$ bounds the relative error by $`\exp\{n[-\varepsilon+o(1)]\}`$ because $`q(x)\le A-\varepsilon`$. For large $`n`$ we have $`P_n(x)\ge F_n(x)/2>0`$. We can now divide by the product,

```math
\left|\frac1{F_n(x)}-\frac1{P_n(x)}\right|
\le\frac{2|F_n(x)-P_n(x)|}{F_n(x)^2}
\le\exp\{n[-A+o(1)]\}.
```

For $`x\ge X`$ use the Newton expansion of this same interpolant. The coefficient of $`\prod_{i=1}^j(x-y_i)`$ is the divided difference of $`F_n`$ at the first $`j+1`$ nodes. It is nonnegative by the mean value theorem for divided differences, since $`F_n^{(j)}`$ is nonnegative on the ray. Each product is nonnegative and nondecreasing beyond the last node. Thus

```math
P_n(x)\ge P_n(X)\ge F_n(X)/2,\qquad F_n(x)\ge F_n(X).
```

Both reciprocals belong to $`[0,2/F_n(X)]`$. Their difference has magnitude at most $`2/F_n(X)=\exp\{n[-A+\varepsilon+o(1)]\}`$. This proves admissibility on the whole ray. Taking the upper limit and then letting $`\varepsilon\downarrow0`$ yields

```math
\limsup_{n\to\infty}\lambda_{0,n}(1/f)^{1/n}\le e^{-A}.
```

## 5. Size of a divided difference

Now take $`N=n+2`$ and $`d=N-1=n+1`$. Define $`c_{n,k}`$ and $`h_m`$ by

```math
F_n(z)=\sum_{k\ge0}c_{n,k}z^k,\qquad
\prod_{j=1}^N(1-y_jz)^{-1}=\sum_{m\ge0}h_mz^m .
```

The order-$`d`$ divided difference at our nodes is

```math
D_n=\sum_{j=1}^N\frac{F_n(y_j)}{W_N'(y_j)}
    =\sum_{k\ge d}c_{n,k}h_{k-d}.
```

Indeed, expand the partial fraction identity

```math
\sum_{j=1}^N\frac{1}{W_N'(y_j)(z-y_j)}
=\frac1{W_N(z)}=z^{-N}\sum_{m\ge0}h_mz^{-m}
```

at infinity. The coefficient of $`z^{-k-1}`$ vanishes for $`k\lt d`$ and is $`h_{k-d}`$ otherwise. We may substitute the Taylor series of $`F_n`$ in the finite node sum. Each term of the resulting series is nonnegative. We will find one term large enough to prove

```math
D_n\ge \exp\{n[q(s)-U(s)+o(1)]\}.
```

The point $`s`$ determines both indices in that term. Since $`U'(s)=q'(s)`$ and $`s>b`$, differentiation under the integral gives

```math
\kappa=sq'(s)=sU'(s)=\int\frac{s}{s-y}\,d\mu(y)>1.
```

### Choosing a Taylor coefficient

Let $`K`$ have distribution $`\Pr(K=k)=c_{n,k}s^k/F_n(s)`$. For each fixed real $`v`$,

```math
\frac1n\log\mathbb E e^{vK}
=\frac1n\log\frac{F_n(se^v)}{F_n(s)}
\longrightarrow q(se^v)-q(s)=:\psi(v).
```

We have $`\psi(0)=0`$ and $`\psi'(0)=\kappa`$. Given $`\xi>0`$, for small fixed $`v>0`$ we have $`\psi(v)-v(\kappa+\xi)\lt0`$. For small fixed $`v\lt0`$ we have $`\psi(v)-v(\kappa-\xi)\lt0`$. Markov's inequality for $`e^{vK}`$ therefore gives exponentially small probabilities for $`K/n\ge\kappa+\xi`$ and $`K/n\le\kappa-\xi`$, respectively.

Choose $`\xi_n\downarrow0`$ slowly enough that $`|K/n-\kappa|\le\xi_n`$ has probability at least $`1/2`$ eventually. For example, use each width $`1/j`$ from a threshold beyond which it works until the next threshold. This window contains $`O(n)`$ integers, so at least one index $`k=k_n`$ satisfies

```math
k=\kappa n+o(n),\qquad
c_{n,k}s^k\ge F_n(s)\exp(-o(n)).
```

In particular $`k\ge d`$ eventually. Choosing the index this way allows zeros among the Taylor coefficients.

### Matching the second index

Set $`p_j=y_j/s`$ and let $`G_j`$ be independent with $`\Pr(G_j=r)=(1-p_j)p_j^r`$ for integers $`r\ge0`$. Write $`S=\sum_j G_j`$. Multiplying the generating functions gives

```math
H=\prod_{j=1}^N(1-p_j)^{-1}=\frac{s^N}{W_N(s)},\qquad
\Pr(S=m)=\frac{h_m s^{-m}}{H}.
```

By weak convergence of the node measures, independence and $`p_j\le b/s\lt1`$,

```math
\begin{aligned}
\frac{\mathbb E S}{n}&=\frac1n\sum_j\frac{y_j}{s-y_j}
\longrightarrow\int\frac{y}{s-y}\,d\mu(y)=\kappa-1,
\\ \mathop{\mathrm{Var}}(S)&=\sum_j\frac{p_j}{(1-p_j)^2}=O(n).
\end{aligned}
```

By Chebyshev's inequality, the window of radius $`n^{2/3}`$ about the mean has probability tending to one. Its largest atom gives an integer $`m_0=(\kappa-1)n+o(n)`$ with $`h_{m_0}s^{-m_0}\ge H\exp(-o(n))`$.

The required index $`m=k-d`$ can be outside this window. It differs from $`m_0`$ by $`o(n)`$. To transfer the bound, use

```math
y_N h_\ell\le h_{\ell+1}\le
y_N\frac{\ell+N}{\ell+1}h_\ell .
```

In the sum $`h_\ell=\sum_{|\beta|=\ell}y^\beta`$ over nonnegative multi-indices, multiplication by $`y_N`$ selects distinct terms of the next sum. For the upper estimate,

```math
(\ell+1)h_{\ell+1}
=\sum_{|\beta|=\ell}y^\beta\sum_{j=1}^N(\beta_j+1)y_j
\le (\ell+N)y_N h_\ell.
```

Each multi-index of total degree $`\ell+1`$ receives its total degree as multiplicity. Throughout the intervening range $`\ell\sim(\kappa-1)n`$, and $`y_N\to b>0`$. Consecutive ratios of $`h_\ell s^{-\ell}`$ are therefore bounded above and away from zero. Moving $`o(n)`$ steps in either direction costs at most a factor $`\exp(o(n))`$. Hence $`h_{k-d}s^{-(k-d)}\ge H\exp(-o(n))`$.

Keeping the term at $`k`$ now gives

```math
\begin{aligned}
D_n&\ge (c_{n,k}s^k)(h_{k-d}s^{-(k-d)})s^{-d}
   \\ &\ge F_n(s)H s^{-d}\exp(-o(n))
   \\ &=\frac{sF_n(s)}{W_N(s)}\exp(-o(n))
    =\exp\{n[q(s)-U(s)+o(1)]\}.
\end{aligned}
```

## 6. The lower bound for every denominator

Let $`E`$ be the uniform error of $`1/P`$ for $`1/F_n`$, with $`\deg P\le n`$. If $`E>1/(2F_n(b))`$, the lower bound already follows since $`q(b)\lt A`$ and $`1/(2F_n(b))=\exp\{n[-q(b)+o(1)]\}`$.

Otherwise $`E\le1/(2F_n(y_j))`$ at every node, by monotonicity of $`F_n`$. The reverse triangle inequality gives $`|1/P(y_j)|\ge1/(2F_n(y_j))`$. Thus

```math
|P(y_j)-F_n(y_j)|\le E|P(y_j)|F_n(y_j)\le2E F_n(y_j)^2 .
```

The divided difference of order $`n+1`$ annihilates $`P`$. Subtracting its node values and applying §3 yields

```math
\begin{aligned}
D_n
&\le 2E\sum_{j=1}^N\frac{F_n(y_j)^2}{|W_N'(y_j)|}
\\ &\le 2E\sum_{j=1}^N\exp\{n[2q(y_j)-U(y_j)+o(1)]\}
\\ &=E\exp\{n[-L+o(1)]\}.
\end{aligned}
```

Here $`2q-U=-L`$ throughout $`[0,b]`$, the errors are uniform in the nodes and $`\log(2N)=o(n)`$. Comparing with §5 gives

```math
E\ge\exp\{n[q(s)-U(s)+L+o(1)]\}
 =\exp\{n[-A+o(1)]\}.
```

All estimates are independent of $`P`$. Taking the infimum gives a lower limit of at least $`e^{-A}`$ for the $`n`$th root. Section 4 gives the matching upper limit, and the evaluation of $`A`$ in §2 proves the theorem.
