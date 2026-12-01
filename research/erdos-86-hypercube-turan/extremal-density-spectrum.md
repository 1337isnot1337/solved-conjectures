# Spectral concentration of densities near the cube extremum

For a square-free subgraph $H$ of $Q_n$, write $p$ for its edge density and $p_d$ for the largest square-free density in $Q_d$. Let $a_i(x)$ be the indicator that the edge from $x$ in direction $i$ is retained, and let $g(x)=n^{-1}\sum_i a_i(x)$ be the normalized incident degree. The function $a_i$ does not depend on bit $i$.

On any sequence approaching the maximum density in its ambient dimensions, the nonconstant Fourier mass of $g$ on degrees $o(n)$ tends to zero. The mass on degrees $n-o(n)$ also tends to zero. The directional edge densities concentrate around the asymptotic extremal value. These conclusions require no structure theorem for the extremizers.

## Low degrees

For a set $D$ of $d$ directions and vertex $x$, let $u_D(x)$ be the density of the coordinate face through $x$ with free directions $D$. This density equals the average of the $a_i$ over uniform vertices of that face and over directions $i\in D$. Under uniform $x,D$, the variable $u_D(x)$ has mean $p$ by face averaging and lies in $[0,p_d]$. Thus
```math
\mathbb E_{x,D}(u_D(x)-p)^2\le p(p_d-p).
```

Write $U_d(x)=\mathbb E_D u_D(x)$. For the normalized Fourier basis $x\mapsto(-1)^{\sum_{i\in S}x_i}$, face averaging kills a coefficient supported on any $S$ meeting $D$. Counting the choices containing direction $i$ and avoiding $S$ gives the exact formula
```math
\widehat U_d(S)
=\frac{\binom{n-\lvert S\rvert-1}{d-1}}{\binom{n-1}{d-1}}\widehat g(S)
\quad (\lvert S\rvert\le n-d),
```
with zero on larger supports. In fact, for each $i\notin S$, there are $\binom{n-\lvert S\rvert-1}{d-1}$ choices of $D$ of size $d$ containing $i$ and avoiding $S$, while the averaging factor over $i$ is $1/d$. The support of $\widehat a_i$ excludes all $S$ containing $i$.

By Jensen and Parseval, the sum of $\widehat g(S)^2$ weighted by these squared multipliers over nonempty supports is at most $p(p_d-p)$. For fixed $d$ the multiplier tends uniformly to one over degrees at most $k_n=o(n)$. At a near-optimal sequence $p$ tends to $p_\infty=\lim_n p_n$. The low-degree mass has limit superior at most $p_\infty(p_d-p_\infty)$ for every $d$. Sending $d$ to infinity proves the low-degree assertion.

## High degrees and direction averages

Since $\widehat g(S)=n^{-1}\sum_{i\notin S}\widehat a_i(S)$, Cauchy–Schwarz gives
```math
\sum_{\lvert S\rvert\ge n-k}\widehat g(S)^2
\le\frac{k}{n^2}\sum_i\sum_S\widehat a_i(S)^2
=\frac{k}{n}p .
```
This bound holds for every cube subgraph, using only the independence from bit $i$ and that $a_i$ is an indicator.

For the direction average $p_i=\mathbb E_xa_i(x)$, any subset of $m$ directions has mean $p_i$ at most $p_m$, by restricting to all parallel faces in those directions. If at least $m$ directions have $p_i\ge p$, their average excess is at most $p_m-p$, using monotonicity of $p_m$. Otherwise their total excess is bounded by $m$. Since the total signed excess is zero,
```math
\frac1n\sum_i\lvert p_i-p\rvert\le 2(p_m-p)+\frac{2m}n .
```
For a near-optimal sequence this tends to zero by first letting $n$ grow and then $m$ grow. In particular a typical coordinate of an exact extremizer has a common-facet matching size $2^{n-1}(1-p_\infty+o(1))$, using the [minimum-cover relation](extremal-facet-covers.md).

The argument leaves the intermediate Fourier levels uncontrolled. Extremality constrains the density after face averaging, while the resulting Fourier multiplier damps these levels as the face size grows. A further inequality linking those levels to square avoidance would be needed to bound the unrestricted density.
