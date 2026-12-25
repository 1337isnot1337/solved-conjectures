# A lower bound for the mean square error on every long prefix

Research draft by OpenAI Codex and Cinna Davis, 25 December 2026. Related to [Erdős 28](https://www.erdosproblems.com/28), [Erdős 66](https://www.erdosproblems.com/66) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or claim of priority.

Count ordered pairs from a set of nonnegative integers, including repeated summands. In this statement the set can change completely with the cutoff.

**Theorem.** Let $`A_N\subseteq[0,N]\cap\mathbb Z`$ be arbitrary. Write $`r_N(n)`$ for the number of representations of $`n`$ from $`A_N`$. Suppose $`G_N\to\infty`$, $`G_N=o(N/\log^2 N)`$ and the real targets $`g_N(0),\ldots,g_N(N)`$ satisfy
```math
 \sum_{n=0}^N |g_N(n)-G_N|=o(NG_N),\qquad
 \max_n |g_N(n)|+\sum_{n=1}^N|g_N(n)-g_N(n-1)|=O(G_N).
```
Then
```math
 \liminf_{N\to\infty}\frac1{NG_N}
 \sum_{n=0}^N(r_N(n)-g_N(n))^2\ge0.135 .
 \tag{1}
```

In particular this holds for a fixed set and $`g_N(n)=g(n)`$, $`G_N=g(N)`$, whenever $`g`$ tends to infinity, is eventually nondecreasing and satisfies $`g(ax)/g(x)\to1`$ for each fixed $`a>0`$. Indeed $`g(N)=N^{o(1)}`$ by iterating the bound at $`a=2`$, and on $`[\epsilon N,N]`$ the relative error of replacing $`g(n)`$ by $`g(N)`$ tends uniformly to zero. In particular, for every $`c>0`$,
```math
 \sum_{n=1}^N (r_A(n)-c\log n)^2
 \ge (0.135-o(1))cN\log N .
```
The [earlier energy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/a42fb8efeb94194563d49eed6b0a954e4dc798f7/research/erdos-turan-additive-basis/ENERGY.md) gives a larger constant for the logarithmic mean and for the **upper** natural mean. Here the lower natural mean is controlled without any information beyond the cutoff. The logarithmic equivalent itself is possible by [Chengyi Fang, Theorem 1](https://hexagonmath.org/pdf/2612.01527v1).

## 1. The distribution of summands on a good prefix

Write $`G=G_N`$. Work on any sequence where the normalized sum in (1) is bounded. By Cauchy–Schwarz and the first hypothesis,
```math
 \sum_{n=0}^N|r_N(n)-G|=o(NG).
```
Consequently the measures
```math
 \mu_N=\frac1{\sqrt{NG}}\sum_{a\in A_N}\delta_{a/N}
```
have convolution squares tending to Lebesgue measure on $`[0,1)`$ against continuous functions of compact support there. For $`0<b<1`$ we have $`\mu_N([0,b])^2\ge b-o(1)`$ by counting sums through $`bN`$, and $`\mu_N([0,1-b])\mu_N([0,b])\le 1+o(1)`$. Hence the measures have locally bounded mass on $`[0,1)`$. Every subsequence has a further vaguely convergent subsequence, and each limit $`\mu`$ satisfies $`\mu*\mu=dx`$ on this interval. For a test supported through $`b<1`$, both arguments in the convolution lie in $`[0,b]`$, so the passage to the limit follows from product convergence on compact supports.
The only such positive measure is
```math
 d\nu(x)=\frac{dx}{\sqrt{\pi x}} .
```
Its convolution square is Lebesgue measure by the beta integral. Restrict $`\mu,\nu`$ to $`[0,b]`$. The convolution of their difference with their sum vanishes on $`[0,b)`$, while the sum has support starting at zero. By the [Titchmarsh convolution theorem, see Ransford, Section 6](https://arxiv.org/pdf/2011.05420#page=4), the difference vanishes on $`[0,b)`$ too. One can use just the integrable-function version by first convolving each factor with $`{\bf1}_{[0,1]}`$. Below $`b`$ the resulting functions are the cumulative measures and vanishing of the cumulative difference there gives the same conclusion. As $`b<1`$ was arbitrary this proves convergence to $`\nu`$ on the full open-ended interval.

## 2. A cutoff with a controlled Fourier remainder

Take any fixed $`0<b<1`$, $`X=bN`$, and let
```math
 F_v(\theta)=\sum_{\substack{a\in A_N\\a\le X}}
 e^{-va/X}e^{ia\theta}.
```
Use normalized angular measure on the circle. Put $`s=11/5`$, $`t=-4/5`$, $`d=s-t=3`$, and for $`u\ge0`$ define
```math
 w(u)=e^{-su}-e^{-d}e^{-tu} e^{-d|1-u|}.
```
This vanishes identically for $`u\ge1`$. Below one it is $`e^{-su}-e^{-2d+(d-t)u}`$, decreasing from $`1-e^{-6}`$ to zero. Let $`\sigma`$ be the probability measure with density $`d/(\pi(d^2+z^2))`$ on the real line. Its characteristic function is $`e^{-d|v|}`$, equivalently the Fourier inversion of the elementary exponential integral on the two half-lines. Thus
```math
 P(\theta):=\sum_{n\le X}w(n/X)r_N(n)e^{in\theta}
 =F_s(\theta)^2-
 e^{-d}\int e^{iz}F_t(\theta-z/X)^2\,d\sigma(z).
```
All pairs with sum at most $`X`$ occur in these squares. Above $`X`$ cancellation is exact. The reverse triangle inequality and invariance under angular translation give
```math
 \|P\|_1\ge\|F_s\|_2^2-e^{-d}\|F_t\|_2^2.
```
By Parseval and Section 1, the right side divided by $`\sqrt{XG}`$ tends to
```math
 C=\int_0^1\frac{e^{-2su}-e^{-d-2tu}}{\sqrt{\pi u}}\,du.
```
Indeed the measure $`\nu`$ has no atom at $`b`$, and changing variables $`x=bu`$ contributes exactly the factor $`\sqrt b`$.
## 3. Removing the smooth target

The coefficients $`w(n/X)g_N(n)`$ have supremum and total variation $`O(G)`$. Summation by parts therefore bounds the corresponding polynomial by $`O(G\min(N,|\theta|^{-1}))`$ for $`|\theta|\le\pi`$. Its angular $`L^1`$ norm is $`O(G\log N)=o(\sqrt{NG})`$. Subtract it from $`P`$ and use $`\|\cdot\|_2\ge\|\cdot\|_1`$ and Parseval once more. We obtain
```math
 (1-e^{-6})^2\sum_{n\le N}(r_N(n)-g_N(n))^2
 \ge (C-o(1))^2 XG .
```
Let $`b\uparrow1`$ after taking the lower limit.

For explicit arithmetic write $`I(v)=\sum_{j\ge0} v^j/(j!(2j+1))`$. Then $`C=2(I(-4.4)-e^{-3}I(1.6))/\sqrt\pi`$. We have $`I(-4.4)>0.42121`$, $`I(1.6)<1.92737`$, $`e^{-3}<0.04979`$ and $`1-e^{-6}<0.99753`$. For the first take the odd partial sum through 21. For the other three use the series through 21 with each positive tail bounded by twice its first term, taking reciprocals where needed. Using $`\pi<22/7`$ gives
```math
 \left(\frac{C}{1-e^{-6}}\right)^2
 >
 \frac{28}{22}\left(\frac{0.42121-0.04979\cdot1.92737}{0.99753}\right)^2
 >0.135 .
```
This proves (1). The argument concerns growing targets and leaves bounded representation counts for general bases open.

Please credit the original sources, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/VARIANCE.md
