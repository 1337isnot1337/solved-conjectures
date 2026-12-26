# The first missing prime power in a random conjugacy class

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the two probability laws

Choose a conjugacy class $`H`$ of $`S_n`$ uniformly. Its elements have the same cycle lengths, which form a partition of $`n`$. Each partition occurs once among the classes. The common order $`M=O(H)`$ of the elements of $`H`$ is the least common multiple of those lengths. Thus a prime power divides $`M`$ exactly when it divides some part of the partition.

Write $`p(n)`$ for the number of partitions. Use natural logarithms and put $`b=\pi/\sqrt6`$, $`L=\log n`$ and $`t=b/\sqrt n`$ for $`n\ge2`$. For real $`x`$ set

```math
B_n(x)=\frac{2b\sqrt n}{L}\left(1+\frac{5\log L-x}{L}\right).
```

Let $`K(n,x)`$ count the classes for which **every** prime power at most $`B_n(x)`$ divides $`M`$. Throughout, prime powers are $`p^r`$ with $`p`$ prime and $`r\ge1`$ an integer. Erdős and Turán ask whether $`K(n,x)/p(n)`$ tends to a distribution function for every real $`x`$. See *On some problems of a statistical group theory, VI*, §1, pp. 175–176, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=2>.

**Answer.** For each fixed real $`x`$,

```math
\lim_{n\to\infty}\frac{K(n,x)}{p(n)}
=\exp\!\left(-8\sqrt\pi\,e^{-x/2}\right).
```

We prove this by approximating all prime exponents of $`M`$ at once. For $`z\gt0`$ define

```math
D(z)=\prod_{j\ge1}(1-e^{-jz}).
```

**Theorem A.** Take independent nonnegative integer variables $`V_p`$, one for each prime, with

```math
\Pr(V_p\lt r)=D(tp^r)\qquad(r=1,2,\ldots).
```

Then $`M_*=\prod_p p^{V_p}`$ is finite almost surely and

```math
d_{\mathrm{TV}}\bigl(\mathcal L(M),\mathcal L(M_*)\bigr)
=O\!\left(\frac{\log L}{L}\right).
```

Here $`\mathcal L`$ denotes law and total variation is the supremum of the absolute probability difference over all events. Unique factorization identifies the positive integers with the exponent vectors of finite support, so the same bound holds for the entire vector. The approximating law depends on $`n`$.

**Theorem B.** Put $`C_n(y)=(L-2\log L+y)/(2t)`$. For fixed real $`x,y`$ count the missing powers at the lower end and the divisors at the upper end,

```math
N_-(x)=\#\{p^r : p^r\le B_n(x),\ p^r\nmid M\},
\qquad
N_+(y)=\#\{p^r : p^r\ge C_n(y),\ p^r\mid M\}.
```

Their joint law has total variation distance $`O_{x,y}((\log L)^2/L)`$ from the law of two independent Poisson variables with respective means

```math
\lambda(x)=8\sqrt\pi\,e^{-x/2},
\qquad
\nu(y)=\frac{2}{b}e^{-y/2}.
```

Either count may be restricted to primes. For any fixed finite increasing lists of thresholds, the counts in the disjoint bands and the remaining tails also converge jointly to independent Poisson variables. Consecutive thresholds give the bands and means

```math
(B_n(x_{i+1}),B_n(x_i)] \qquad \lambda(x_i)-\lambda(x_{i+1}),
```

```math
[C_n(y_i),C_n(y_{i+1})) \qquad \nu(y_i)-\nu(y_{i+1}).
```

At each end the last tail uses the last threshold and its corresponding mean. For the original pair of counts, both vanish exactly when the least missing prime power exceeds $`B_n(x)`$ and every prime power dividing $`M`$ is smaller than $`C_n(y)`$.

The main issue in Theorem A is that one part can supply powers of several primes. We first estimate the effect of conditioning on the total size. We then show that, with a small probability of error, the only part sizes we need to observe fall into disjoint sets indexed by primes.

## 2. Conditioning on the size of the partition

Use the geometric model for partitions studied by Fristedt, <https://doi.org/10.1090/S0002-9947-1993-1094553-1>. Take independent multiplicities $`G_k`$ for $`k\ge1`$ with

```math
\Pr(G_k=j)=(1-e^{-tk})e^{-tkj}\qquad(j=0,1,\ldots),
\qquad S=\sum_{k\ge1}kG_k.
```

The sum has finite expectation. Each multiplicity vector of total size $`n`$ has probability $`D(t)e^{-tn}`$, so conditioning on $`S=n`$ gives the uniform partition.

Let $`A`$ be a finite set of positive integers, possibly depending on $`n`$. Write $`G_A=(G_k)_{k\in A}`$ and set

```math
T=\sum_{k\notin A} kG_k,
\qquad
\delta=t\,\#(A\cap[1,2/t])+t^3\sum_{k\in A}\mathrm{Var}(kG_k).
```

**Conditioning estimate.** If $`\delta=o(1)`$, then

```math
d_{\mathrm{TV}}\bigl(\mathcal L(G_A\mid S=n),\mathcal L(G_A)\bigr)
=O(\delta+\sqrt t).
\tag{1}
```

We give the details for these sets of sizes. For the general approach to independent approximation under conditioning see Arratia and Tavaré, <https://arxiv.org/pdf/1308.3279#page=13>, and DeSalvo and Menz, <https://arxiv.org/pdf/1610.07664#page=6>.

For $`J=S,T`$ write $`\mu_J=\mathbb E J`$ and $`\sigma_J^2=\mathrm{Var}(J)`$. The functions

```math
\frac{u}{e^u-1},
\qquad
\frac{u^2e^{-u}}{(1-e^{-u})^2}
=\left(\frac{u}{2\sinh(u/2)}\right)^2
```

decrease from 1 on the positive half-line. Expanding in powers of $`e^{-u}`$ and integrating termwise gives integrals $`b^2`$ and $`2b^2`$ respectively, since $`\sum_{j\ge1}j^{-2}=b^2`$. Comparing sums at $`u=tk`$ with these integrals gives

```math
\mu_S=b^2t^{-2}+O(t^{-1})=n+O(t^{-1}),
\qquad \sigma_S^2=2b^2t^{-3}+O(t^{-2}).
```

By independence, $`0\le\sigma_S^2-\sigma_T^2\le\delta t^{-3}`$. Both variances are therefore of order $`t^{-3}`$.

**Local estimate.** Uniformly in integers $`m`$, for either sum,

```math
\Pr(J=m)=\frac{1}{\sqrt{2\pi}\,\sigma_J}
\exp\!\left(-\frac{(m-\mu_J)^2}{2\sigma_J^2}\right)+O(t^2).
\tag{2}
```

Let $`I`$ be the set of sizes in $`J`$. Expanding the logarithm of each geometric factor gives $`\mathbb E e^{i\theta(J-\mu_J)}=\exp F_J(\theta)`$, where

```math
F_J(\theta)=\sum_{k\in I}\sum_{j\ge1}\frac{e^{-tkj}}{j}
\left(e^{ikj\theta}-1-ikj\theta\right).
```

The series is absolutely convergent for each real $`\theta`$. Taylor's inequality gives

```math
\left|F_J(\theta)+\tfrac12\sigma_J^2\theta^2\right|
\le \frac{|\theta|^3}{6}\sum_{j\ge1}j^2\sum_{k\ge1}k^3e^{-tjk}
\ll t^{-4}|\theta|^3,
```

using $`\sum_{k\ge1}k^3e^{-uk}\ll u^{-4}`$ for $`u\gt0`$ from the geometric series.

Every summand has nonpositive real part. For $`|\theta|\le20t`$ keep only $`j=1`$ and $`1/(40t)\le k\le1/(20t)`$. At most $`\delta/t`$ sizes are lost, so at least a constant times $`1/t`$ remain for large $`n`$. Here $`|k\theta|\le1`$ and $`1-\cos(k\theta)\gg k^2\theta^2`$. Hence $`\Re F_J(\theta)\le-c t^{-3}\theta^2`$ for some constant $`c\gt0`$.

For $`20t\lt|\theta|\le\pi`$ use $`j=1`$ and $`1/t\le k\le2/t`$. The geometric sum of $`e^{ik\theta}`$ over the full integer interval has modulus at most $`\pi/|\theta|`$. Removing the excluded sizes reduces the sum of $`1-\cos(k\theta)`$ by at most $`2\delta/t`$. Thus the remaining sum is at least

```math
\frac{1}{t}-O(1)-\frac{\pi}{20t}-\frac{2\delta}{t}\gg\frac1t.
```

Since $`e^{-tk}\ge e^{-2}`$ there, $`\Re F_J(\theta)\le-c'/t`$ for some $`c'\gt0`$.

On the first arc, integrate the exponential along the line segment joining $`F_J(\theta)`$ to $`-\sigma_J^2\theta^2/2`$. The difference of the two exponentials is bounded in modulus by

```math
C t^{-4}|\theta|^3 e^{-c_0t^{-3}\theta^2}
```

for constants $`C,c_0\gt0`$. Its integral is $`O(t^2)`$ by scaling $`\theta=t^{3/2}v`$. The other arc and the Gaussian integral outside the first arc contribute exponentially little. Fourier inversion gives (2), uniformly because the factor $`e^{-i(m-\mu_J)\theta}`$ has modulus one.

**Likelihood ratio.** At an observed vector of weight $`s=\sum_{k\in A}kG_k`$, the ratio of conditional to unconditional mass is

```math
\rho=\frac{\Pr(T=n-s)}{\Pr(S=n)}.
```

By (2) the numerator is at most $`1/(\sqrt{2\pi}\,\sigma_T)+O(t^2)`$. Since $`(n-\mu_S)/\sigma_S=O(\sqrt t)`$, the denominator is $`(1+O(\sqrt t))/(\sqrt{2\pi}\,\sigma_S)`$. Now $`\sigma_S/\sigma_T=1+O(\delta)`$, so $`\rho\le1+O(\delta+\sqrt t)`$ everywhere. The total variation distance is $`\mathbb E(\rho-1)_+`$ under the original law. This proves (1) without any restriction on the mean weight of the sizes removed.

## 3. Recovering all exponents from a sparse set of sizes

We need the partition product transformation

```math
D(z)=\sqrt{\frac{2\pi}{z}}\,
\exp\!\left(-\frac{b^2}{z}+\frac{z}{24}\right)
D\!\left(\frac{4\pi^2}{z}\right).
\tag{3}
```

This is the reciprocal of (2.2) of Erdős and Turán, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=3>. The product is positive and increasing for $`z\gt0`$. Also $`1-D(z)\le\sum_{j\ge1}e^{-jz}`$ and, by separating the first factor, $`1-D(z)=e^{-z}+O(e^{-2z})`$ as $`z\to\infty`$.

Call a size $`k`$ occupied if $`G_k\gt0`$. In the unconditioned model the probability that no occupied size is a multiple of $`d`$ is

```math
\prod_{j\ge1}\Pr(G_{jd}=0)=D(td).
```

Put $`a=b\sqrt n/(2L)`$ and $`R=2L/t`$. Since $`ta=b^2/(2L)`$, (3) gives $`D(ta)=O(\sqrt L\,n^{-2})`$. The probability of missing any prime power below $`a`$ is at most $`aD(ta)`$. The probability of occupying any size above $`R`$ is bounded by

```math
\sum_{k\gt R}e^{-tk}=O(t^{-1}n^{-2}).
```

Dividing their sum by $`\Pr(S=n)\asymp t^{3/2}`$ bounds the probability of either exception under the uniform partition law by $`O(n^{-3/4})`$.

For each prime $`p`$ let $`d_p=p^{r_p}`$ be its first positive power at least $`a`$. Define

```math
A_p=\{k\ge1 : k\le R,\ d_p\mid k\},
\qquad A=\bigcup_p A_p.
```

For distinct primes $`p,q`$ a common multiple must be at least $`d_pd_q\ge a^2\gt R`$ for large $`n`$. Thus the $`A_p`$ are disjoint. Use $`G_A`$ to assign to $`p`$ the exponent

```math
W_p=\max\bigl(\{r_p-1\}\cup\{v_p(k) : k\in A_p,\ G_k\gt0\}\bigr),
```

where $`v_p(k)`$ is the exponent of $`p`$ in $`k`$. Outside the two exceptional events this gives the exact exponents of $`M`$ under conditioning. The powers below $`a`$ give the initial value $`r_p-1`$, and any higher value must be witnessed in $`A_p`$.

**Cost of observing these sizes.** For every $`u\gt0`$ we have

```math
\#(A\cap[1,u])\le u E,\qquad
E=\sum_{p:\,d_p\le R}\frac1{d_p}
=O\!\left(\frac{\log L}{L}\right).
```

Indeed, bases with $`r_p\ge2`$ are below $`a`$ and contribute at most $`\pi(a)/a`$, where $`\pi(u)`$ counts primes up to $`u`$. For the primes in $`[a,R]`$, each dyadic interval contributes $`O(1/\log a)`$ by $`\pi(u)\ll u/\log u`$. There are $`O(1+\log(R/a))`$ intervals, $`R/a=O(L^2)`$ and $`\log a\sim L/2`$.

The variance weight $`w(k)=k^2 e^{-tk}/(1-e^{-tk})^2`$ decreases with $`k`$ by §2. Summation by parts yields

```math
\sum_{k\in A}w(k)
=\sum_{m\ge1}\#(A\cap[1,m])\bigl(w(m)-w(m+1)\bigr)
\le E\sum_{k\ge1}w(k)=E\sigma_S^2.
```

It follows that $`\delta=O(E)`$. By (1), replacing the conditional law of $`G_A`$ by its unconditioned law costs $`O((\log L)/L)`$ in total variation. Applying the map to $`(W_p)_p`$ cannot increase this distance.

**Independent copies.** Give each prime $`p`$ its own independent copy of the entire unconditioned process. Let $`V_p`$ be the largest exponent of $`p`$ in any occupied size of that copy, with default 0. Then $`\Pr(V_p\lt r)=D(tp^r)`$. For fixed $`t\gt0`$, $`\sum_p(1-D(tp))\lt\infty`$, so only finitely many exponents are positive almost surely.

Compute each $`W_p`$ from $`A_p`$ in copy $`p`$. Disjointness makes the joint law exactly the one obtained from a single unconditioned process. The probability that any prime power below $`a`$ is missing in its assigned copy is at most $`aD(ta)`$. Above $`R`$ only an occupied size divisible by the prime indexing its copy can change that exponent. Since $`k`$ has at most $`k`$ prime divisors, the probability of any such occurrence is at most

```math
\sum_{k\gt R}k e^{-tk}
=O\bigl((L+1)t^{-2}n^{-2}\bigr)=O(L/n).
```

Outside these two events the vectors $`(W_p)_p`$ and $`(V_p)_p`$ agree. Adding the two exceptional probability bounds for the copies, the conditioning error and the original $`O(n^{-3/4})`$ bound proves Theorem A.

## 4. Missing primes up to the lower threshold

We now work entirely with $`M_*`$. For fixed $`x,y`$ abbreviate $`B=B_n(x)`$ and $`C=C_n(y)`$. Eventually $`a\lt B\lt C\lt R`$, and $`\log u=L/2+O(\log L)`$ on $`[a,R]`$.

We use $`\pi(u)=\mathrm{li}(u)+O(u/\log^3 u)`$, which follows, for example, from D. R. Johnston and A. Yang, Corollary 1.3, (1.6), <https://arxiv.org/pdf/2204.01980#page=2>. On any subinterval $`[U,H]`$ of $`[a,R]`$, partial summation against a nonnegative monotone weight $`f`$ replaces the prime sum by the integral of $`f(u)/\log u`$ at cost $`O(H\max f/L^3)`$. The two boundary terms and the variation of $`f`$ give this bound, which absorbs either endpoint atom as well.

A prime $`p`$ is missing with probability $`D(tp)`$. Primes below $`a`$ contribute at most $`aD(ta)`$. For the rest,

```math
\sum_{a\le p\le B}D(tp)=\int_a^B D(tu)\frac{du}{\log u}
+O\!\left(\frac{B D(tB)}{L^3}\right).
\tag{4}
```

Change variables to $`u=B_n(s)`$. Write $`z=5\log L-s`$ and $`h=1+z/L`$, so $`tu=2b^2h/L`$. In reverse order the endpoints are $`x`$ and $`3L/4+5\log L`$, with $`1/4\le h\le2`$ throughout for large $`n`$. Substituting the identity $`L/h=L-z+z^2/(Lh)`$ into (3) gives

```math
D(tu)=\frac{\sqrt\pi}{b}\,n^{-1/2}L^3 e^{-s/2}h^{-1/2}
\exp\!\left(-\frac{z^2}{2Lh}+\frac{b^2h}{12L}\right)
D\!\left(\frac{2\pi^2L}{b^2h}\right).
\tag{5}
```

In particular $`D(tB)=O_x(n^{-1/2}L^3)`$, so the error in (4) is $`O_x(1/L)`$. If the endpoint itself is a prime power, its probability of being missed is exactly $`D(tB)`$ in this model. We retain equality throughout.

Since $`|du/ds|=2b\sqrt n/L^2`$ and $`L/(2\log u)=1+O((\log L)/L)`$, the integrand after reversal is

```math
4\sqrt\pi\,e^{-s/2}
\left[1+O\!\left(\frac{1+(\log L)^2+s^2}{L}\right)\right].
```

To see uniformity, $`h^{-1/2}=1+O(|z|/L)`$ and the negative quadratic exponential differs from 1 by at most $`z^2/(2Lh)`$. The positive exponential factor is $`1+O(1/L)`$ and the last product in (5) is $`1+O(e^{-cL})`$ for some $`c\gt0`$. All factors remain bounded even where the error bound in brackets exceeds 1. The error is integrable against $`e^{-s/2}`$ on $`[x,\infty)`$. Extending the main term to infinity costs exponentially little. We obtain

```math
\sum_{p\le B_n(x)}D(tp)=8\sqrt\pi\,e^{-x/2}
+O_x\!\left(\frac{(\log L)^2}{L}\right).
\tag{6}
```

## 5. Large prime divisors and the joint law

For $`p\ge C`$ the probability of divisibility is $`1-D(tp)=e^{-tp}+O(e^{-2tp})`$. The errors sum to $`O_y(t^{-1}n^{-1}L^2)`$ even over all integers in this range, since $`e^{-tC}=n^{-1/2}L e^{-y/2}`$. The contribution beyond $`R`$ is $`O(t^{-1}n^{-2})`$. Partial summation as in §4 gives

```math
\sum_{C\le p\le R}e^{-tp}=\int_C^R e^{-tu}\frac{du}{\log u}
+O\!\left(\frac{R e^{-tC}}{L^3}\right).
```

The last error is $`O_y(1/L)`$. With $`u=C_n(s)`$ we have $`e^{-tu}=n^{-1/2}L e^{-s/2}`$ and $`du/ds=\sqrt n/(2b)`$. The integral becomes

```math
\frac1b\int_y^{3L+2\log L} e^{-s/2}
\left[1+O\!\left(\frac{\log L}{L}\right)\right]ds,
```

so

```math
\sum_{p\ge C_n(y)}(1-D(tp))=\frac{2}{b}e^{-y/2}
+O_y\!\left(\frac{\log L}{L}\right).
\tag{7}
```

**Removing higher powers.** For a fixed prime the events for its successive powers are nested. We can discard powers with $`r\ge2`$ in the two counts at small cost. Up to $`R`$ there are at most $`\sqrt R\log_2 R=O(n^{1/4}L^{3/2})`$ such powers, by counting possible bases and exponents. Each relevant miss below or at $`B`$ has probability at most $`D(tB)`$, and each relevant hit at or above $`C`$ has probability at most $`1-D(tC)`$. By (5) and the large-argument estimate for $`D`$, the probability that any of these powers contributes is $`O_{x,y}(n^{-1/4}L^{9/2})`$. For all powers beyond $`R`$, summing $`1-D(tm)\ll e^{-tm}`$ over integers $`m\gt R`$ costs $`O(t^{-1}n^{-2})`$.

**Poisson approximation.** We are left with disjoint prime ranges up to $`R`$. Each prime gives an independent Bernoulli variable of mean $`q_p`$ in just one count. A Bernoulli law of mean $`q`$ exceeds the Poisson law of that mean only at 1, with excess $`q(1-e^{-q})\le q^2`$. Replacing the variables independently therefore costs at most

```math
\sum_p q_p^2\le\bigl(\max_p q_p\bigr)\sum_p q_p
=O_{x,y}(n^{-1/2}L^3)
```

in total variation, by (5)–(7) and monotonicity. The resulting sums are independent Poisson variables. Changing a Poisson mean costs at most its absolute change, by adding an independent Poisson increment to the smaller law. Thus (6) and (7) give the claimed error in the independent exponent model.

For finitely many thresholds the smallest $`x`$ and smallest $`y`$ cover all discarded events. Each remaining prime still contributes to only one band or final tail. Subtracting consecutive tail means gives the band means in §1 because $`B_n`$ decreases and $`C_n`$ increases.

Finally apply Theorem A once to the whole vector of counts, a function of the integer order. Its $`O((\log L)/L)`$ cost is absorbed in the error of Theorem B. Taking the probability of zero in the first count now gives

```math
\frac{K(n,x)}{p(n)}=\Pr(N_-(x)=0)
\longrightarrow e^{-\lambda(x)}
=\exp\!\left(-8\sqrt\pi\,e^{-x/2}\right).
```

This is a continuous increasing function of $`x`$ with limits 0 and 1 at the two infinities.
