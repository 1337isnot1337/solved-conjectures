# Extreme values and their locations for Erdős’s barrier height

Write $`\omega(m)`$ for the number of distinct prime divisors of $`m`$, and $`\Omega(m)`$ for their count with multiplicity. For $`n\ge2`$ define

```math
H_f(n)=\max_{1\le h\lt n}\bigl(f(n-h)-h\bigr),\qquad
J_f(n)=\min\{h\ge1:f(n-h)-h=H_f(n),\ h\lt n\}.
```

In [Erdős (1979), section 1, pp. 71–72](https://users.renyi.hu/~p_erdos/1979-23.pdf#page=2), $`\nu`$ denotes $`\omega`$. His prediction about $`H_\nu`$ just before (3) uses a factor $`(\log\log\log n)^{1/2}`$ with $`\log\log n`$. The extra factor enters the **excess above** the leading term, as follows.

## Theorem

Let $`n`$ be uniform in $`[2,X]\cap\mathbb Z`$. Put $`L=\log\log X`$, let $`\phi(u)=e^{-u^2/2}/\sqrt{2\pi}`$, and let $`u=u_L`$ be the unique positive solution of

```math
\frac{\sqrt L\,\phi(u)}{u^2}=1.
```

Set $`a=\sqrt L/u`$ and $`b=L+\sqrt L\,u`$. As $`X\to\infty`$, jointly,

```math
\left(\frac{H_\omega-b}{a},\frac{J_\omega}{a},
      \frac{H_\Omega-b}{a},\frac{J_\Omega}{a},
      \frac{g(n)-L}{L^{1/4}}\right)
\ \Longrightarrow\ (G,E,G,E,Z),
\tag{1}
```

where $`g(n)=\#\{m\le n:m+\omega(m)>n\}`$. Here $`G,E,Z`$ are independent, with

```math
\Pr(G\le x)=\exp(-e^{-x}),\qquad
\Pr(E>s)=e^{-s}\quad(s\ge0),\qquad
Z\sim\mathcal N(0,\pi^{-1/2})
```

using variance as the second Gaussian parameter. With probability tending to one, the two maxima are attained uniquely at the **same integer**.

The defining left side decreases continuously from infinity to zero. Taking logarithms gives $`u^2=\log L-4\log u-\log(2\pi)`$, so $`u\sim\sqrt{\log L}`$. In particular for each $`f=\omega,\Omega`$,

```math
\frac{H_f(n)-\log\log n}
     {\sqrt{(\log\log n)(\log\log\log n)}}
\longrightarrow 1
\quad\text{in natural density}.
\tag{2}
```

Indeed on $`\sqrt X\le n\le X`$ one has $`\log\log n=L+O(1)`$ and (1) gives tightness on scale $`a=o(\sqrt{L\log L})`$. Thus dividing $`H_\omega`$ by the product $`(\log\log n)\sqrt{\log\log\log n}`$ gives limit zero in density. Dividing by $`\log\log n`$ and then multiplying by $`\sqrt{\log\log\log n}`$ gives divergence to infinity in density. Neither reading of the printed expression gives a positive finite limit.

## 1. The arithmetic comparison

We reuse the [Pomerance–Sárközy count proof, sections 1–4](https://github.com/1337isnot1337/solved-conjectures/blob/68cd93d755cb0263d3aaec2acce9d6334cb2c87e/results/pomerance-sarkozy-fluctuations/PROOF.md). Restricting to $`n\ge\lceil\sqrt X\rceil`$ costs $`o(1)`$ in probability. Put $`D=\lfloor10L\rfloor`$. The cited sections 1–2 give a coupling with independent Poisson variables $`P_h`$, $`1\le h\le D`$, of common mean $`\lambda=L+O(\log L)`$, such that with probability tending to one,

```math
\max_{1\le h\le D}|\omega(n-h)-P_h|\le C\log L.
\tag{3}
```

More explicitly, the counts of prime divisors between $`L^6`$ and $`X^{1/L^6}`$ have joint law at total variation distance $`o(1)`$ from that Poisson vector. Coupling their common probability mass identically and using bound (4) in the cited proof for the omitted primes gives (3). Sections 3–4 there also give

```math
g(n)=1+\sum_{h=1}^D\mathbf1_{\{P_h>h\}}+o_{\mathbb P}(L^{1/4}),
\qquad
\frac{g(n)-L}{L^{1/4}}\Longrightarrow Z .
\tag{4}
```

The same approximation holds on this coupling since a discrepancy on (3) costs at most the number of $`h`$ with $`|P_h-h|\le C\log L`$, of expectation $`O(\log L)`$ by summing the possible integer thresholds for a single Poisson variable.

For clarity, the estimates extending (3) to multiplicity and controlling distant shifts follow directly from Euler products. For a nonnegative multiplicative function $`F`$ with $`F(1)=1`$ increasing weakly on prime powers, the mean up to $`X`$ is bounded by

```math
\frac1X\sum_{m\le X} F(m)
\le\prod_{p\le X}\left(1+\sum_{j\ge1}\frac{F(p^j)-F(p^{j-1})}{p^j}\right).
\tag{5}
```

Expand $`F(m)`$ as a sum over divisors using the nonnegative prime-power increments and bound the count of multiples of each divisor. Take $`q=3/2`$. For $`F=q^{\Omega-\omega}`$ the local factors are $`1+O(p^{-2})`$. For $`F=q^\Omega`$ they are $`1+(q-1)/p+O(p^{-2})`$. By Mertens’ prime reciprocal estimate the two products are respectively $`O(1)`$ and $`O(e^{(q-1)L})`$.

Each positive shift value $`n-h`$ has weight at most $`2/X`$ per integer. The probability that any of the first $`D`$ shifts has $`\Omega-\omega>C'\log L`$ is $`O(Dq^{-C'\log L})=o(1)`$ for large fixed $`C'`$. Also

```math
\Pr\bigl(\exists\,D\lt h\lt n:\Omega(n-h)>h\bigr)
\ll e^{(q-1)L}\sum_{h>D}q^{-h}=o(1).
\tag{6}
```

Thus both height vectors on the window differ from $`(P_h-h)_{h\le D}`$ by $`O(\log L)=o(a)`$ uniformly with high probability. The remaining shifts give heights at most zero with high probability.

## 2. The moving threshold

For $`P`$ Poisson of mean $`\lambda`$, uniformly for $`t`$ in a fixed compact interval,

```math
a^2\Pr(P=\lfloor b+at\rfloor)\to e^{-t},
\qquad a\Pr(P>b+at)\to e^{-t}.
\tag{7}
```

For the first assertion put $`k=\lfloor b+at\rfloor`$. Stirling’s formula and Taylor expansion give

```math
\log\Pr(P=k)=-\tfrac12\log(2\pi\lambda)
-\frac{(k-\lambda)^2}{2\lambda}+o(1).
```

Here $`|k-\lambda|=O(\sqrt{L\log L})`$, so the cubic error is $`O((\log L)^{3/2}/\sqrt L)=o(1)`$. The quadratic exponent is $`u^2/2+t+o(1)`$ since $`\lambda-L=O(\log L)=o(a)`$. Now $`\phi(u)/\sqrt L=1/a^2`$. For the tail, successive mass ratios $`\lambda/(k+1)`$ from this threshold onwards are bounded above by $`e^{-1/(2a)}`$ for large $`L`$. Summing the first estimate as a Riemann sum and bounding its remainder by this geometric series proves the second assertion. In particular for every fixed $`x`$ and all $`h\ge0`$,

```math
\Pr(P>b+ax+h)\ll_x a^{-1}e^{-h/(2a)}.
\tag{8}
```

## 3. The highest point

Consider the points $`((P_h-h-b)/a,h/a)`$. For fixed $`x`$ and $`0\le s<t`$, (7) gives

```math
\sum_{sa\lt h\le ta}
\Pr(P_h>b+ax+h)\longrightarrow
\int_s^t e^{-x-v}\,dv.
```

Taking differences supplies the mean for each rectangle in height and location. For any finite family of disjoint such rectangles bounded below in height, the counts converge to independent Poisson variables of those means. Indeed each index contributes to at most one rectangle. The joint generating function is the product over $`h`$ of $`1+\sum_i p_{hi}(z_i-1)`$, with $`p_{hi}`$ its probabilities for the rectangles. For $`0\le z_i\le1`$ the error in replacing its logarithm by the linear sum tends to zero since the maximum total probability per index tends to zero and their sum stays bounded. The tail of the location variable past $`ta`$ has total probability $`O_x(e^{-t/2})`$ above level $`x`$ by (8).

These are the rectangle laws of a Poisson process with intensity $`e^{-x-v}\,dx\,dv`$ on $`\mathbb R\times[0,\infty)`$. The highest point has joint density

```math
e^{-x-v}\exp(-e^{-x}),
```

obtained by requiring a point at $`(x,v)`$ and none above height $`x`$. This factors as the claimed laws of $`G,E`$.

To see directly why the maximum and its location pass to the limit, first restrict to heights above $`-B`$. The limiting probability of fewer than two points there is $`(1+e^B)\exp(-e^B)`$. Heights above $`B`$ have limiting probability at most $`e^{-B}`$, and large locations are controlled by (8). On the remaining compact rectangle, partition into strips of mesh $`\delta`$ in each coordinate. The limiting probability that two heights in the rectangle lie in the same or adjacent height strips is $`O_B(\delta)`$, by summing the second factorial moments of Poisson counts in unions of adjacent strips. Otherwise the top two heights differ by at least $`\delta`$ and the occupied cells determine the highest point to within the mesh. Taking successively the limit in $`X`$, a fine mesh and expanding rectangles proves convergence and shows that a perturbation of size $`o_{\mathbb P}(1)`$ in all scaled heights preserves the winning index with probability tending to one.

By (3), (5)–(6) and $`b/a\to\infty`$ the same winner therefore gives both arithmetic maxima uniquely with high probability. Finally, the indices $`h\le D`$ with $`h>L/2`$ cannot supply the highest point except with probability $`o(1)`$, by (8) and then letting the lower height cutoff tend to minus infinity. For $`h\le L/2`$ the indicators in (4) all equal one except with probability $`o(1)`$, by a Poisson lower-tail bound and the union bound. Replacing them by ones leaves a function of the disjoint remaining coordinates, independent of the early maximum and its location. This proves the joint limit (1).
