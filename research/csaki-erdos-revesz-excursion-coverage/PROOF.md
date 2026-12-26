# When do the longest excursions cover a prescribed fraction of a random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The coverage test

Start a simple symmetric random walk at zero. Cut the first $`n`$ steps at every return to zero and keep the last piece even if the walk has yet to return. How many of the longest pieces must we take to cover a fraction $`1-x`$ of the steps for all sufficiently large $`n`$, almost surely?

This is Question 1 of Csáki, Erdős and Révész, *On the Length of the Longest Excursion* (1985), p. 367, <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3>. Their Question 2 asks when the covered fraction tends to one. We deduce its answer from the fixed-fraction test.

Write $`S_0=0`$, $`S_n=\sum_{i=1}^n X_i`$, where the $`X_i`$ are independent and take the values $`\pm1`$ with equal probabilities. If the returns through time $`n`$ are $`0<t_1<\cdots<t_p\le n`$, set $`t_0=0`$ and rank the lengths

```math
t_i-t_{i-1}\quad(1\le i\le p),\qquad n-t_p
```

in decreasing order, retaining multiplicities and padding by zeros. Call them $`L_i(n)`$. Put

```math
H_k(n)=\sum_{i=1}^k L_i(n),\qquad R_k(n)=n-H_k(n),\qquad R_0(n)=n.
```

Fix any deterministic sequence $`f(n)`$ of nonnegative integers, $`n\ge1`$. A real upper limit in a sum counts the positive indices up to that limit, so we can use its floor clipped below at zero. There is no monotonicity assumption. All logarithms are natural.

For $`0<x<1`$ define

```math
a=\frac{x}{1-x},\qquad
F(t)=\int_0^1 e^{-t/u^2}\,du\quad(t\ge0),\qquad
B(s)=\int_1^\infty(e^{s/v^2}-1)\,dv .
```

Define $`\beta`$ by $`B(\beta)=1`$. The positive root is unique since $`B`$ increases continuously from zero to infinity on the nonnegative half-line. Set

```math
\rho(x)=\min_{0\lt s<\beta}\frac{F(as)}{1-B(s)},\qquad
I(x)=-\log\rho(x),\qquad
w_k(x)=k^{-1/2}e^{-kI(x)}\quad(k\ge1).
```

Section 2 shows that the minimum is attained and $`0<\rho(x)<1`$.

For each $`k\ge1`$ divide the log-time axis into intervals of length $`1/k`$ starting at zero. Count the intervals containing at least one $`\log n`$ with $`f(n)=k`$. Thus

```math
N_k=\#\{\lfloor k\log n\rfloor:n\ge1,\ f(n)=k\},
```

possibly infinite. Multiple visits of the same rank to the same interval count once.

**Theorem (Question 1).** For each fixed $`f`$ and $`0<x<1`$, almost surely

```math
\begin{aligned}
&H_{f(n)}(n)\ge (1-x)n\quad\text{for all sufficiently large }n
\\ &\qquad\Longleftrightarrow\qquad
 f(n)\ge1\quad\text{eventually}\quad\text{and}\quad
 \sum_{k\ge1} N_k w_k(x)<\infty .
\end{aligned}
\tag{1}
```

If the condition fails, $`R_{f(n)}(n)>xn`$ infinitely often almost surely. This is a strict inequality. For $`x\ge1`$ coverage holds for every count at every time.

**Nondecreasing counts.** For eventually positive, eventually nondecreasing $`f`$, the series condition in (1) is equivalent to

```math
\sum_{n\ge1}\frac{\sqrt{f(n)}}{n}\,e^{-I(x)f(n)}<\infty .
\tag{2}
```

In particular, for any fixed real $`b`$ and all sufficiently large $`n`$ take

```math
f(n)=\left\lfloor
\frac{\log\log n+b\log\log\log n}{I(x)}
\right\rfloor .
```

Coverage holds eventually almost surely exactly when $`b>3/2`$. Both $`b=0`$ and $`b=3/2`$ give infinitely many strict failures almost surely.

**Consequence (Question 2).** For arbitrary $`f`$ put $`b_j=\min\{f(n):j\le\log n<j+1\}`$ for integers $`j\ge0`$. Almost surely

```math
\frac{H_{f(n)}(n)}n\longrightarrow1
\quad\Longleftrightarrow\quad
\sum_{j\ge0}e^{-c b_j}<\infty\quad\text{for every }c>0 .
\tag{3}
```

The null set may depend on the prescribed sequence and tolerance. Section 9 derives (3) from (1). The limit test also follows from earlier results by a restart argument, detailed in the source review at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/csaki-erdos-revesz-excursion-coverage/REVIEW.md>.

Hu and Shi obtained the Brownian exponential rate $`I(x)`$ and the exact Brownian limsup at constant multiples of $`\log\log t`$ in *Shortest excursion lengths* (1999), Theorems 4.1 and 4.4, <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=14> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=15>. At multiplier $`1/I(x)`$ that limsup is $`x`$ for the uncovered fraction. A limsup equal to $`x`$ allows approach from either side. To decide eventual coverage we keep the factor $`k^{-1/2}`$ in the probability at one time and estimate how long a failure can persist. The relevant log-time interval has length $`1/k`$. It gives about $`k`$ opportunities per unit of log time on a plateau of rank $`k`$, but just one for an isolated visit.

## 2. The Brownian ratios and the rate

Let $`W`$ be standard Brownian motion started at zero. Write $`R^W_k(t)`$ for its residual up to time $`t`$, using the intervals off zero and including the final interval truncated at $`t`$. At time 1 the ranked lengths have law $`\mathrm{PD}(1/2,0)`$. They can be represented as

```math
\left(\frac{\Gamma_i^{-2}}{\sum_{j\ge1}\Gamma_j^{-2}}\right)_{i\ge1},
```

where the $`\Gamma_i`$ are the arrival times of a rate-one Poisson process. See Pitman and Yor, *The two-parameter Poisson–Dirichlet distribution derived from a stable subordinator* (1997), Propositions 6, 7 and 10, especially (17) and (29), <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=5>, <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=6> and <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=8>.

Divide the sum of the first $`k`$ lengths and the sum of all subsequent lengths by the $`k`$th length. These two ratios are independent, with respective laws

```math
1+\sum_{i=1}^{k-1} U_i^{-2},
\qquad
\sum_{i=1}^k V_i ,
\qquad M(s):=\mathbb E e^{sV_i}=\frac1{1-B(s)}\quad(s<\beta).
\tag{4}
```

Here the $`U_i`$ are uniform on $`(0,1)`$, the $`V_i`$ are copies of a nonnegative random variable $`V`$, and all are independent. This is the decomposition of Pitman and Yor, Proposition 11, (31)–(37), <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=9> and <https://www.stat.berkeley.edu/users/pitman/433.pdf#page=10>. See also Hu and Shi, Theorem B and (4.6), <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=5> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=16>.

To check the normalization, condition on $`\Gamma_k=t`$. The earlier points divided by $`t`$ are ordered uniforms, independent of the later points, with a law independent of $`t`$. The later points divided by $`t`$ form a Poisson process of rate $`t`$ on $`(1,\infty)`$. Their sum of inverse squares has conditional moment generating function $`\exp(t B(s))`$ by the Poisson exponential formula. Integrating against the gamma density $`t^{k-1}e^{-t}/(k-1)!`$ gives $`M(s)^k`$. Taking $`k=1`$ defines $`V`$. It has unbounded support since arbitrarily many later points can lie in $`(1,2)`$ after rescaling.

By (4), $`\Pr(R^W_k(1)>x)=\Pr(Z_k>0)`$, where

```math
Z_k=\sum_{i=1}^{k-1}Y_i+T,\qquad
Y_i=V_i-aU_i^{-2},\qquad T=V_k-a .
\tag{5}
```

The moment generating function of $`Y_i`$ is $`m_x(s)=M(s)F(as)`$ on $`0<s<\beta`$. In Hu and Shi's (4.1)–(4.4) the substitutions $`y=u^{-2}`$ and $`y=v^{-2}`$ give their functions $`f(t)=F(t)`$ and $`g(s)=1-B(s)`$, so $`\Xi(a)=1/\rho(x)`$.

The second derivative of $`\log m_x`$ is the variance under exponential tilting, strictly positive since $`Y_i`$ is nonconstant. The first derivative tends to $`-\infty`$ as $`s\downarrow0`$ because $`\mathbb E U^{-2}=\infty`$ and $`M'(0)<\infty`$. As $`s\uparrow\beta`$, $`m_x(s)\to\infty`$. Since $`m_x(0)=1`$, there is a unique minimizer $`s_x\in(0,\beta)`$ and $`0<\rho(x)<1`$. The integrals can be differentiated locally to all orders there. The implicit function theorem at the zero of $`(\log m_x)'`$ gives smooth dependence on $`x`$, and

```math
I'(x)=-\frac{s_x}{(1-x)^2}\frac{F'(as_x)}{F(as_x)}>0 .
\tag{6}
```

Finally $`1\ge\rho(x)\ge F(a\beta)\to1`$ as $`x\downarrow0`$, so $`I(x)\to0`$.

## 3. The probability at one time

We will use the estimate

```math
\Pr\{R_k(n)>xn\}\asymp w_k(x)
\qquad (1\le k\le C_0(\log n)^2)
\tag{7}
```

for all sufficiently large $`n`$. For any fixed $`C_0>0`$ and compact subinterval $`K`$ of $`(0,1)`$, the two comparison constants are positive and uniform in $`n,k`$ and $`x\in K`$. We first prove $`\Pr\{R^W_k(1)>x\}\asymp w_k(x)`$ for all $`k\ge1`$.

Tilt the joint law in (5) by the density $`e^{s_x Z_k}/\mathbb E e^{s_x Z_k}`$ and denote expectation under it by $`\mathbb E_*`$. The $`Y_i`$ remain independent and identically distributed, independent of $`T`$. Their tilted mean is zero by the choice of $`s_x`$. Their tilted variance lies between two positive constants, and the tilted third absolute moments of $`Y_i`$ and $`T`$ are bounded. Indeed $`s_x`$ ranges in a compact subinterval of $`(0,\beta)`$ and $`a`$ stays bounded above and away from zero. The moment generating functions are uniformly bounded in a fixed neighborhood of the tilt and uniformly positive at it.

Let $`p=k-1`$ and $`D_p=\sum_{i=1}^p Y_i`$. For $`p\ge1`$ the Berry–Esseen theorem bounds the difference between its tilted distribution function and that of a centered normal of variance $`p\,\mathrm{Var}_*(Y_1)`$ by $`C/\sqrt p`$. Hence every interval of length one has tilted probability at most $`C'/\sqrt p`$. There are also constants $`A,L,c>0`$ such that $`\Pr_*(|T|\le A)\ge1/2`$ and, for all large $`p`$,

```math
\inf_{|t|\le A}\Pr_*(-t\lt D_p\le L-t)\ge c/\sqrt p .
```

Choose $`A`$ first by the moment bound. For fixed $`L`$ and large enough $`p`$ the normal density on $`[-A,L+A]`$ is bounded below by $`c_0/\sqrt p`$ with $`c_0>0`$ independent of $`L`$. Choose $`L`$ so that $`c_0 L>2C`$ to absorb the two distribution-function errors.

Conditioning on $`T`$ gives the unit interval bound for $`Z_k`$, and restricting to $`|T|\le A`$ gives the lower bound on $`(0,L]`$. Sum the upper bounds on $`(j,j+1]`$, $`j\ge0`$, with weights $`e^{-s_x j}`$. For the lower bound use $`e^{-s_x L}`$ on $`(0,L]`$. Consequently

```math
\begin{aligned}
\Pr(Z_k>0)
 &= \rho(x)^{k-1}M(s_x)e^{-a s_x}
    \mathbb E_*\!\left[e^{-s_x Z_k}\mathbf 1_{\{Z_k>0\}}\right]
 \\ &\asymp \rho(x)^k k^{-1/2} .
\end{aligned}
```

For the finitely many remaining ranks the probability is positive even at $`\max K`$, by independence and the unbounded support of $`V_k`$. This proves the Brownian estimate.

## 4. Passing to the walk

Csáki and Hu proved a strong approximation for ranked lengths using the unit-step Brownian embedding in *Invariance Principles for Ranked Excursion Lengths and Heights* (2004), Theorem 2.1, (2.3), <https://www.emis.de/ft/41600#page=3>. We give the probability bound needed for (7) directly in that embedding, including ranks past the number of completed excursions.

Set $`T_0=0`$ and let $`T_{i+1}`$ be the first time after $`T_i`$ at which $`|W(t)-W(T_i)|=1`$. By symmetry and the strong Markov property the $`W(T_i)`$ form the desired walk. The holding times are independent copies of the first exit time from $`(-1,1)`$. From anywhere in the interval, a Brownian increment of absolute value greater than two over the next time unit forces exit. This gives an exponential tail. Stopping $`W(t)^2-t`$ at the exit time truncated at a deterministic bound and then letting the bound grow gives mean one for the exit time.

Write $`D=\max_{0\le i\le n}|T_i-i|`$. The centered holding time has log moment generating function $`O(\lambda^2)`$ near zero. Applying the exponential bound with $`\lambda=\pm c_0 n^{-1/3}`$ for small $`c_0>0`$ at each $`i\le n`$ gives

```math
\Pr(D>n^{2/3})\le 2n e^{-c n^{1/3}} .
```

Match every walk piece of positive length, of either sign, from $`i`$ to $`j`$ with the Brownian interval from the last zero in $`[T_i,T_{i+1})`$ to $`T_j`$. This works also for a piece truncated at $`j=n`$. From a nonzero integer the path cannot hit zero before moving a unit, and a zero at the unit move would be a return of the walk. The beginning of the matched interval is between $`i-D`$ and $`i+1+D`$, so the lengths differ by at most $`1+2D`$. Every other Brownian excursion up to $`T_n`$ lies in a departure interval $`[T_i,T_{i+1}]`$ from zero and has length at most $`1+2D`$. Pair these with zeros. Maximizing the sum over at most $`k`$ indices on either side gives an error at most $`k(1+2D)`$ for the two top sums.

For fixed rank the top sum and the residual are nondecreasing and 1-Lipschitz in the horizon in both models. Old intervals can only extend, and the extensions and new intervals have total length at most the elapsed time. Accounting for the change of total length and then moving the Brownian residual from $`T_n`$ to $`n`$ yields

```math
|R_k(n)-R_k^W(n)|\le k(1+2D)+2D .
\tag{8}
```

Outside the exceptional event the error divided by $`n`$ is at most $`\epsilon_{n,k}=C(k+1)n^{-1/3}`$. By Brownian scaling the walk probability is bounded below and above by the Brownian tails at time 1 with thresholds $`x+\epsilon_{n,k}`$ and $`x-\epsilon_{n,k}`$, respectively, allowing the exceptional probability on either side. In the range of (7), $`k\epsilon_{n,k}=o(1)`$ uniformly. By (6) on a slightly larger compact interval the shifted weights have ratio $`1+o(1)`$ to $`w_k(x)`$. Also $`w_k(x)\ge e^{-C'(\log n)^2}`$, so the exceptional probability is $`o(w_k(x))`$. This proves (7).

## 5. Which times count?

Fix $`0<x<1`$ and abbreviate $`w_k=w_k(x)`$. Below, positive constants $`c,C`$ may change from line to line. If $`f(n)=0`$ infinitely often then $`R_{f(n)}(n)=n`$ at those times and (1) follows. Otherwise discard finitely many initial times and retain only times satisfying

```math
1\le k=f(n)\le(\log n)^2 .
```

The total weight of cells lost by dropping higher ranks is at most $`\sum_n e^{-I(x)(\log n)^2}<\infty`$. Failure probabilities at discarded high ranks are summable by comparison with rank $`\lfloor(\log n)^2\rfloor`$ in (7), using that $`R_k(n)`$ decreases weakly with $`k`$. By Borel–Cantelli these times affect neither direction of (1).

A cell is a pair $`(k,\lfloor k\log n\rfloor)`$. Each cell contains only finitely many integer times since $`k>0`$. Select the last retained time $`m`$ in each cell with a retained occurrence. If coverage fails at any retained time $`n`$ in the cell, monotonicity in time gives

```math
R_k(m)\ge R_k(n)>xn\ge xme^{-1/k}.
```

By (7) the probability is at most $`C w_k`$, since $`I'`$ is bounded on $`[x/e,x]`$ and $`kx(1-e^{-1/k})\le x`$. Thus convergence of the series implies eventual coverage by Borel–Cantelli.

For the converse use the events $`A_n=\{R_{f(n)}(n)>xn\}`$ at the selected times only. These times are deterministic. We have

```math
\Pr(A_n)\asymp w_{f(n)},\qquad
\#\{n\text{ selected}: f(n)=k,\ \log n\in J\}\le 2+k|J|
\tag{9}
```

for every bounded interval $`J`$, by counting the grid intervals it meets. Representatives of adjacent cells may be very close together. We will use the counting bound in (9) without a minimum spacing assumption.

## 6. Failures at two times

Take selected times $`n<m`$ and put $`k=f(n)`$, $`\ell=f(m)`$, $`h=m-n`$. Let $`\tau`$ be the first zero at or after $`n`$. Recurrence gives $`\tau<\infty`$ almost surely. The walk started afresh at $`\tau`$ is independent of the history through $`n`$ by the strong Markov property. Write $`R'_j`$ for its residuals. For $`0\le j<\ell`$ we have

```math
R_\ell(m)\le R_{\ell-j-1}(n)+R'_j(h) .
\tag{10}
```

Indeed choose the $`\ell-j-1`$ longest old pieces, the segment from $`n`$ to $`\min(m,\tau)`$ if nonempty, and the $`j`$ longest pieces after $`\tau`$ through $`m`$ if available. Replacing these choices by their containing excursions at time $`m`$ and merging duplicates covers at least as much with at most $`\ell`$ pieces. The fresh horizon $`(m-\tau)_+`$ is at most $`h`$. We use the deterministic horizon on the right of (10) for independence from $`A_n`$.

### Separated times

Fix $`D_0>2/x`$. For $`m/n\ge D_0`$ we claim

```math
\Pr(A_n\cap A_m)\le C w_k
\begin{cases}
 w_\ell,&m/n\ge\ell,
 \\ e^{-c\ell},&m/n<\ell .
\end{cases}
\tag{11}
```

Take $`j=\ell-1`$ in (10) and extend the fresh horizon to $`m`$. A failure at $`m`$ requires $`R'_{\ell-1}(m)>ym`$ with $`y=x-n/m\in[x/2,x]`$. For $`\ell\ge2`$ use independence and (7) to bound the joint probability by $`C w_k w_{\ell-1}(y)`$. If $`m/n\ge\ell`$, then

```math
\frac{w_{\ell-1}(y)}{w_\ell(x)}
=\sqrt{\frac{\ell}{\ell-1}}\,
 \exp\!\big(I(x)+(\ell-1)(I(x)-I(y))\big)\le C
```

by (6) and $`x-y\le1/\ell`$. Otherwise $`I(y)\ge I(x/2)>0`$ gives the second bound. For $`\ell=1`$ use $`\Pr(A_n)`$ alone since $`w_1`$ is a positive constant.

### Nearby times

Suppose $`1<m/n<D_0`$. Put $`r=\min(k,\ell)`$, $`\Delta=|k-\ell|`$ and $`z=r\log(m/n)`$. We show that

```math
\Pr(A_n\cap A_m)\le C w_r e^{-c(\Delta+z)} .
\tag{12}
```

Let $`d=kh/n`$, so $`z\le d`$, and fix $`0<\eta<\min(1/(4D_0),x/32)`$. By (9) the joint probability is at most $`C\min(w_k,w_\ell)\le C w_r e^{-I(x)\Delta}`$. This proves (12) if $`\Delta\ge\eta d`$ or $`d\le2/\eta`$, because in the first case $`z\le\Delta/\eta`$ and in the second $`z`$ is bounded.

It remains to treat $`\Delta<\eta d`$ and $`d>2/\eta`$. Set $`j=\lfloor\eta d\rfloor`$. Then

```math
\eta d/2\le j\le\eta d\lt k/4,\qquad
\ell-j\ge k-\Delta-j>k/2 .
```

At time $`n`$ the length of rank $`\ell-j`$ is at most $`n/(\ell-j)`$. Thus decreasing the number of old pieces, if necessary, costs at most

```math
\begin{aligned}
R_{\ell-j-1}(n)-R_k(n)
 &\le (k-\ell+j+1)_+\frac{n}{\ell-j}
 \\ &\le 2(2\eta d+1)\frac nk
 \le 5\eta h\le xh/4 .
\end{aligned}
```

Choose $`0<\theta\le\min(x/4,(1-x)/(2D_0))`$. By (10), on $`A_n\cap A_m`$ either

```math
R_k(n)>xn+\theta h
\quad\text{or}\quad
A_n\ \text{holds and}\ R'_j(h)>xh/2 .
```

Indeed if both residuals stay below or at the indicated thresholds then $`R_\ell(m)\le xn+(\theta+x/4+x/2)h\le xm`$.

The first event has probability at most $`C w_k e^{-c d}`$ by (7), since $`x+\theta h/n\le(1+x)/2`$ and $`I'`$ has a positive minimum on $`[x,(1+x)/2]`$. For the second use independence and (7) at $`x/2`$ to obtain $`Cw_k e^{-cj}`$. Here $`h\ge n/k\ge n/(\log n)^2`$, so $`j\le k\le(\log n)^2\le4(\log h)^2`$ for large $`n`$. As $`j\ge\eta d/2`$, $`w_k\le w_r`$ and $`\Delta+z\le(1+\eta)d`$, this proves (12) in either order of the ranks.

## 7. Divergence and strict failure

For any finite set $`E`$ of selected times write

```math
Q=\sum_{n\in E}w_{f(n)},\qquad Z=\sum_{n\in E}\mathbf 1_{A_n}.
```

We claim

```math
\mathbb E Z\ge cQ,\qquad \mathbb E Z^2\le C(Q+Q^2).
\tag{13}
```

The first moment and the diagonal terms follow from (9). The first line of (11) costs at most $`C Q^2`$. For its second line, fix $`n`$ and a later rank $`\ell`$. The possible later times have log coordinates in an interval of length at most $`\log\ell`$. Their number is at most $`2+\ell\log\ell`$ by (9). The sum of $`(2+\ell\log\ell)e^{-c\ell}`$ over all $`\ell`$ is finite, giving a total at most $`C Q`$.

For (12) assign each pair to its member of smaller rank $`r`$, breaking ties by time. Fix that member, at time $`t`$. For a second rank $`q\ge r`$ and integer $`i\ge0`$ consider all possible partners $`u`$ such that

```math
i/r\le|\log u-\log t|<(i+1)/r .
```

There are at most $`2(2+q/r)`$ by (9), counting both sides. On dividing by $`w_r`$ their total cost over all $`q,i`$ is at most

```math
C\sum_{q\ge r}\sum_{i\ge0}(2+q/r)e^{-c(q-r+i)}
\le C\sum_{v,i\ge0}(3+v)e^{-c(v+i)}<\infty .
```

This is uniform in $`r`$, proving (13).

If the series in (1) diverges, every tail of the selected times contains a finite $`E`$ with $`Q\ge1`$. By Cauchy–Schwarz,

```math
\Pr(Z>0)\ge\frac{(\mathbb E Z)^2}{\mathbb E Z^2}\ge c'>0
```

uniformly in the tail. Taking decreasing intersections of the events that a tail contains a failure gives positive probability of infinitely many strict failures.

To obtain probability one, use the successive durations between returns to zero. They are independent and identically distributed, finite positive integers by recurrence and the strong Markov property. They determine every ranked list, including the final incomplete length. Permute the first $`J`$ durations and let $`T`$ be their sum. For all $`n\ge T`$ the completed first $`J`$ lengths have the same multiset and the entire sequence after $`T`$ is unchanged. Hence the event of infinitely many strict failures at the selected times is invariant under every finite permutation of the durations. The Hewitt–Savage zero–one law gives probability one. This completes (1).

## 8. Monotone counts and the second-order threshold

Suppose $`f`$ is positive and nondecreasing on a tail. Work on that tail with the cutoff of Section 5 and a finite upper time limit. For each $`k`$ the retained times of rank $`k`$, if any, form an integer interval $`[p,q]`$. Indeed the cutoff $`k\le(\log n)^2`$ only removes an initial part of a plateau. For $`n\ge p`$ we have $`k\log(1+1/n)\le k/n\le1`$ after dropping finitely many small times. The grid index therefore skips no integer on this interval. The number of occupied cells on the interval is

```math
\lfloor k\log q\rfloor-\lfloor k\log p\rfloor+1
= k\log(q/p)+O(1)
=\sum_{n=p}^q k/n+O(1),
```

since integral comparison bounds the last discrepancy from $`k\log(q/p)`$ by $`k/p\le1`$. The error after weighting and summing is bounded uniformly by $`C\sum_{k\ge1} w_k<\infty`$. Let the upper time limit tend to infinity. This covers an infinite final plateau as well. The high ranks removed from (2) contribute at most

```math
C\sum_{n\ge1}\frac1n e^{-I(x)(\log n)^2/2}<\infty .
```

Together with Section 5 this proves (2).

For the count with parameter $`b`$ in Section 1, the expression inside the floor is eventually increasing and the floor changes the exponential by a bounded factor. The summand in (2) is comparable to

```math
\frac{(\log\log n)^{1/2-b}}{n\log n}.
```

The integral test with $`y=\log\log n`$ gives $`\int^\infty y^{1/2-b}\,dy`$. At $`b=3/2`$ this diverges, and (1) gives strict failure infinitely often.

## 9. Convergence of the covered fraction

Each block $`j\le\log n<j+1`$ contains an integer time. A cell of rank $`k\ge1`$ determines its block since

```math
\left\lfloor\frac{\lfloor k\log n\rfloor}{k}\right\rfloor=\lfloor\log n\rfloor .
```

If $`b_j=0`$ infinitely often, both sides of (3) fail. Otherwise ignore those finitely many blocks. Each remaining block contains at most $`k`$ cells of rank $`k`$ and at least one cell of rank $`b_j`$. Its contribution to (1) lies between

```math
b_j^{-1/2}e^{-I(x)b_j}
\quad\text{and}\quad
\sum_{k\ge b_j} k w_k(x)\le C_x e^{-I(x)b_j/2}.
```

If the block series in (3) converges for every $`c>0`$, the upper bound gives (1) at each member of a countable sequence $`x\downarrow0`$. Their probability-one events have intersection of probability one, on which the covered fraction tends to one.

If the block series diverges for some $`c>0`$, choose $`0<x<1`$ so small that $`I(x)<c`$, using Section 2. The lower bound dominates a positive constant times $`e^{-c b_j}`$ since $`\sqrt u\,e^{-(c-I(x))u}`$ is bounded on $`u\ge1`$. Then (1) gives $`R_{f(n)}(n)/n>x`$ infinitely often almost surely, ruling out the limit in (3).
