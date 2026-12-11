# The factorial excess of Erdős and Graham

**Partial results for [Erdős 400](https://www.erdosproblems.com/400), [issue 1394](https://github.com/1337isnot1337/solved-conjectures/issues/1394).** The [two-factor proof](two-factors/README.md) gives the sharp typical and summatory asymptotics for $k=2$, with coefficient $1/\log 2$. It uses a [finite interval-arithmetic verification](two-factors/verify.py). The existence of both limiting coefficients for $k\ge3$ remains open. The results are unrefereed and have no independent mathematical review or Lean verification.

## Lower bounds with repeated summands

For fixed $k\ge2$, put $h=k-1$ and let $g_k(n)$ be the greatest excess $`a_1+\cdots+a_k-n`$ with positive integers $a_i$ satisfying $`\prod_i a_i!\mid n!`$. Natural logarithms are used unless a base is shown. Set $`C_0=3/\log 12`$.

**General lower bounds.** There is an absolute $`\delta>0`$ such that the following hold for each fixed $h\ge1$.

**Part 1.** For all but $`O_h(X^{1-\eta_h})`$ integers $`X\le n\lt 2X`$, with $`\eta_h>0`$, there are positive integers $a,b$ with

```math
(a!)^h b!\mid n!,\qquad ha+b=n+\lfloor h(C_0+\delta)\log X\rfloor.
```

**Part 2.** For $h\ge2$ and **every** sufficiently large integer $n$ there are positive integers $a,b$ with

```math
(a!)^h b!\mid n!,\qquad ha+b=n+\lfloor (h-1)(C_0+\delta)\log n\rfloor.
```

Consequently $`g_k(n)\ge h(C_0+\delta/2)\log n`$ outside a set of natural density zero and

```math
\liminf_{x\to\infty}
\frac{1}{x\log x}\sum_{n\le x}g_k(n)\ge h(C_0+\delta).
```

For the last assertion sum over a fixed number of dyadic intervals below $x$, take the lower limit, then let the number of intervals tend to infinity. We have $g_k(n)\ge0$ by taking $n$ and $k-1$ ones.

**Comparison.** [Li, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2606.23661v2), crediting an independent announcement by Sam Korsky, gives density-one lower coefficient $`hC_0`$ and pointwise upper coefficient $`h/\log 2`$. [Jacob Branch's research drafts](https://github.com/oakplank/mathematics/tree/8dd31629d838fb84831cf430c31e83dd02926c6c/erdos/400-factorial-excess) give a coefficient of 1.361 for two factors and a lower bound of $`1.26+(h-1)C_0`$ in density for general $h$. Here the gain over $hC_0$ grows **linearly** with $h$, the first $h$ factorials can all be identical, and there is also a lower bound valid at every large input. The value of $\delta$ furnished by the proof is small.

**Idea.** Choose the same argument $a$ for the first $h$ factorials. Work down through successive blocks of scales. In each block place a smaller interval for $a$ immediately below a multiple of a large power of 2 or 3. This gives nearly full digits in the chosen base. There are polynomially many choices of the multiple in terms of the block length $L$. On most blocks they reproduce the first four moments of the other base's carry score. Favouring its better values earns order $`\sqrt L`$ extra normalized carries and costs only $`O(\log L)`$ discarded positions. The gain is uniform even for large fixed $h$. A final short interval handles the growing primes.

## 1. Carry and digit scores

Take an integer $`1\le m\le 2h\log X`$ fixed throughout $`[X,2X)`$ and put $T=n+m$. For $P=p^j$ put $`s_P=\{T/P\}`$ and $`r_P=\{a/P\}`$, where braces denote fractional parts. Set $b=T-ha$. We keep $a$ in $`[X/(4h),X/(2h)]`$, so both arguments are positive. Legendre's formula gives

```math
\nu_p\left(\frac{T!}{(a!)^h b!}\right)
=\sum_{j\ge1}\left(\left\lfloor T/P\right\rfloor
-h\left\lfloor a/P\right\rfloor-\left\lfloor b/P\right\rfloor\right)
=h\sum_{j\ge1} f_{s_P}(r_P),
\qquad f_s(r)=\frac{\lceil hr-s\rceil}{h}.
```

Here $P=p^j$ inside the sum. The function $f_s$ on $[0,1)$ is nondecreasing and takes values in $[0,1]$. For large primes we will use these carries directly to cover $`D_p=\nu_p(T!/n!)`$.

For the fixed primes there is a more useful score. Write $`R_p(u)=\sum_{j\ge1}\{u/p^j\}`$, the base-$`p`$ digit sum of $u$ divided by $p-1$. As $`f_{s_P}(r_P)+s_P/h=r_P+\{b/P\}/h`$, the condition at $p$ is exactly

```math
\sum_{j\ge1}\big(f_{s_P}(r_P)+s_P/h\big)
\ \ge\ \frac{m}{h(p-1)}+\frac{R_p(n)}h. \tag{1}
```

Indeed $`\nu_p(u!)=u/(p-1)-R_p(u)`$. For every target $`R_p(n)\le N_p+O(1)`$ where $`N_p=\log_p X`$.

We record a concentration fact. For fixed $p$, $0<\gamma<1$, a bounded Riemann integrable $F$ on $[0,1]$ and any fixed tolerance $\epsilon>0$, for all but $`O(X^{1-\eta})`$ targets for some $\eta>0$,

```math
\left|\frac1J\sum_{j=1}^J F(s_{p^j})-\int_0^1 F(x)\,dx\right|\le\epsilon,
\qquad J=\lfloor\gamma N_p\rfloor. \tag{2}
```

The law of $T$ modulo $p^J$ differs from uniform in total variation by $`O(p^J/X)`$. For a step function on grid intervals of length $p^{-d}$ with endpoints in $`p^{-d}\mathbb Z`$, terms past the first $d$ depend on windows of $d$ independent digits. Split the positions by index modulo $d$. Within each class the variables are independent with the prescribed integral as mean, hence have exponential concentration by Hoeffding's inequality. Approximation above and below gives (2). The same argument applies to $n$ in place of $T$ and to any fixed finite list of tests and primes simultaneously.

## 2. Blocks and the four-moment comparison

Take a sufficiently large absolute integer $L$, fixed as $X$ tends to infinity. Use all consecutive blocks

```math
U=2^{(l-1)L},\qquad H=2^{lL},\qquad X^{1/L}\le U\lt H\le X^{1-1/L}
```
in decreasing order of $l$. Their number is $`B=(1-2/L)\log X/(L\log2)+O(1)`$. Start with any interval of $H$ consecutive integers inside the allowed range for $a$ at the largest scale. In a block choose $d=2$ or $3$ and put

```math
A=d^{\lfloor\log_d(H/L^{220})\rfloor}.
```

Admissible child intervals are $`[tA-U,tA)\cap\mathbb Z`$ contained in the current interval. The indices $t$ are consecutive, and there are at least $`L^{220}/2`$ of them. We call the uniform choice among these indices the reference law. The selected child is the interval for the next block.

Consider all primes $`p\le L^4`$. In each block retain the positions

```math
U L^{10}\le P=p^j\le H/(3L^{220}). \tag{3}
```

Their number $J_p(l)$ is $`L\log2/\log p+O(\log L/\log p+1)`$. Summed over blocks the discarded boundary positions within the range of blocks are $`O(B(\log L/\log p+1))`$.

**Comparison lemma.** Except for a proportion $`O(L^{-6})+o_{X\to\infty}(1)`$ of blocks, the following holds for both $d$ and all $`p\le L^4`$ different from $d$. For any at most four retained positions and any nondecreasing functions from $[0,1)$ to $[0,1]$, the reference expectation of

```math
\prod_{\nu=1}^a G_\nu\big(\{tA/p^{j_\nu}\}\big),\qquad 1\le a\le4,
```

differs by $`O(L^{-10})`$ from the expectation obtained by replacing the arguments with $`\{p^{J-j_\nu}z\}`$, where $`J=\lfloor\log_p A\rfloor`$ and $z$ is uniform on $[0,1)$. Positions may repeat. The exception set does not depend on the parent intervals or on $T$.

**Proof.** Write $`A=d^e`$, $`\beta=A/p^J=p^{\{e\log_p d\}}`$. Every exponent $J-j_\nu$ belongs to $[0,L]$. Discard blocks where, for any of the specified choices and any integers $`|k_\nu|\le L^{20}`$,

```math
m'=\sum_{\nu=1}^a k_\nu p^{J-j_\nu}\ne0,\qquad
\|m'\beta\|_{\mathbb R/\mathbb Z}\le L^{-100}. \tag{4}
```

There are $`O(L^{84})`$ candidate integers per pair of bases, using every exponent in $[0,L]$. For a fixed nonzero integer $m'$, the set of $x\in[0,1)$ with $`\|m'p^x\|_{\mathbb R/\mathbb Z}\le L^{-100}`$ has measure $`O(p L^{-100})`$ by the change of variable $y=p^x$. The sequence $`\{e\log_p d\}`$ for consecutive integers $e$ is uniformly distributed by irrationality. Our $e$'s are distinct and lie in an interval of length at most $2LB+O(1)$. Bounding their count in the bad set by the count over that entire interval costs at most a factor $`O(L)`$ in proportions. Summing over $d,p$ costs $`O(L^4)`$ choices, with $`p\le L^4`$ also in the measure bound. The resulting exponent is $`84-100+1+4+4=-7`$. Equidistribution is used after fixing $L$, so the extra error is $o(1)$.

The joint Fourier coefficients of the two laws in the frequency box of radius $`M=L^{20}`$ coincide when $m'=0$. Otherwise the continuous one is zero and the discrete one has absolute value $`O(L^{-120})`$ by the geometric sum and (4), regardless of the first index $t$.

For completeness, convolve both laws on the torus with a product of Fejér kernels of order $M$. The resulting densities differ uniformly by $`O(M^4L^{-120})`$. The kernel places all but $`O(M^{-1/2})`$ of its mass within $`M^{-1/2}`$ of zero, by its bound $`O(1/(M\|x\|^2))`$ away from zero. Enlarge or shrink a box by that distance and compare its probabilities before and after smoothing. The continuous model has uniform one-coordinate marginals, hence a boundary error $`O(M^{-1/2})`$ even if its joint law is singular. Thus the original box probabilities differ by $`O(L^{-10})`$, including any endpoint conventions. Integrating upper interval indicators gives the assertion for the products. This proves the lemma.

## 3. A uniform gain from a bounded change of law

For the chosen prime $d$, every retained $P$ divides $A$. Throughout every child interval,

```math
f_{s_P}(r_P)\ge f_{s_P}(1-L^{-10}).
```
Averaged over uniform $s\in[0,1)$, the right side is $`1-L^{-10}`$ since $`\int_0^1\lceil y-s\rceil\,ds=y`$. This average will be used through (2).

For each other prime define a lower score on the child indices,

```math
Z_p(t)=\sum_{j\text{ retained}} G_j(\{tA/P\}),\qquad
G_j(x)=f_{s_P}\big(\max(0,x-U/P)\big).
```

The actual total of the normalized carries at these positions is at least $Z_p(t)$ for **every** integer in that child. Indeed if $x\lt U/P$ the bound is zero, and otherwise the fractional part can fall by at most $U/P$. Under the reference law on a good block its expectation is

```math
\mathbb E Z_p
=\sum_{j\text{ retained}}\left(\frac12+\frac{1/2-s_P}{h}\right)
+O(L^{-9}). \tag{5}
```

This follows by integrating $f_{s_P}$ on $[0,1)$, using $`U/P\le L^{-10}`$ and the comparison lemma. The unshifted function of a uniform argument has variance

```math
\frac{h^2-1}{12h^2}+\frac{s_P(1-s_P)}{h^2}. \tag{6}
```
In fact $h$ times that function is the sum of a uniform integer from 0 to $h-1$ and an independent Bernoulli variable of mean $1-s_P$.

We give the moment bounds used for selecting the child. Put $Y_p=Z_p-\mathbb E Z_p$. On every good block,

```math
\begin{aligned}
\mathbb E Y_p^2 &\le C L,\qquad \mathbb E Y_p^4\le C L^2,
\\ \mathbb E Y_p^2 &\ge
\sum_{j\text{ retained}}\left(\frac{h^2-1}{12h^2}+\frac{s_P(1-s_P)}{h^2}\right)-O(L^{-8})
\end{aligned} \tag{7}
```

for an absolute $C$. To see this in the continuous model, the functions of $`\{p^i z\}`$ are monotone in their argument. Two such functions have nonnegative covariance. Conditional on $`\{p^{i+r}z\}=x`$, the earlier argument is uniform on $`\{(a+x)/p^r:0\le a\lt p^r\}`$, so its conditional expectation is nondecreasing in $x$. The covariance of two nondecreasing functions of one variable is nonnegative by the independent-copy identity. Each variance differs from (6) by $`O(L^{-10})`$ by monotonicity and translation in the integral.

For the upper bounds, a function of variation $V$ averaged over the $p^r$ inverse images of $x$ differs from its integral by at most $V p^{-r}$, by the Riemann sum estimate. This gives summable pair covariances for the centered terms. For a product of four centered terms at ordered times $i_1\le\cdots\le i_4$, conditioning on time $i_2$ bounds the absolute expectation by $`O(p^{-(i_2-i_1)})`$. Conditioning the first three on time $i_4$ instead gives $`O(p^{-(i_4-i_3)})`$. Indeed their product as a function at time $i_1$ has variation $`O(p^{i_3-i_1})`$, and the last term has integral zero. The minimum of the two bounds is summable over the two outer gaps. There are $`O(L^2)`$ choices for the first time and the middle gap. This proves the fourth moment bound. Expanding moments in the comparison lemma costs $`O(L^{a-10})`$ for order $a\le4$, including the centering terms. This gives (7).

When $d=2$ let $`p_*=3`$, and when $d=3$ let $`p_*=2`$. On a good block choose the child with density

```math
1+\tfrac12\big(\mathop{\mathrm{sgn}}Y_{p_*}-\mathbb E\mathop{\mathrm{sgn}}Y_{p_*}\big)
```

relative to the reference law. It lies between zero and two. The score for $`p_*`$ gains exactly $`\tfrac12\mathbb E|Y_{p_*}|`$. Writing $`V_l=\mathbb E Y_{p_*}^2`$, interpolation between the first and fourth moments gives a gain at least $`c_1 V_l^{3/2}/L`$ for an absolute $c_1>0$. By Cauchy–Schwarz and (7), any prime $p\ge5$ loses at most $`O(\sqrt L)`$ in expectation. On a bad block use the reference law and allow zero score for every prime.

For $h\ge2$ these lower bounds on $V_l$ already sum to $`\gg BL`$ for either $`p_*`$ over good blocks, since the first term of (6) is at least $1/16$. For $h=1$ the same conclusion holds on using (2) with $`F(s)=s(1-s)`$ of mean $1/6$, subtracting the discarded positions and blocks. Here and below take $`\gamma=1-1/L`$ and tolerance $L^{-2}$ in (2). Taking positive parts of the deterministic lower bounds and using convexity of the power $3/2$ gives total gain $`\gg B\sqrt L`$ in the expectations for either unchosen prime if that same choice of $d$ were made in every block. These lower bounds are uniform in all previously selected intervals.

## 4. Satisfying the fixed primes

At each block first choose $d=2$ with probability $`\omega=2C_0\log 2-1`$ and $d=3$ with probability $1-\omega$, independently of the preceding choices. Both probabilities are bounded away from zero and

```math
\frac{1+\omega}{2\log2}=\frac{2-\omega}{\log3}=C_0.
```

Write $`\lambda_2=\omega`$, $`\lambda_3=1-\omega`$, and $`\lambda_p=0`$ for $p\ge5$. Let $S_p$ sum the lower scores for (1) over the blocks. These are zero on bad blocks. On each good block use the lower bounds of Section 3, adding $s_P/h$ at every retained position. Before the change of law the unchosen prime has expected score

```math
\frac12+\frac{1}{2h}
```

per position up to the total error $O(L^{-9})$ in (5) per block. The dependence on $s_P$ cancels. We give the estimates for the chosen prime and the subtraction of $R_p(n)/h$ separately.

**Typical targets.** For a typical target, (2) applied to $`F(s)=f_s(1-L^{-10})+s/h`$ gives chosen mean $`1-L^{-10}+1/(2h)`$ up to the stated tolerance. Applied to $n$ with $F(s)=s$, it gives $`R_p(n)\le N_p/2+O(N_p/L+1)`$ by bounding the top digits trivially. These estimates cost at most $`O_h(X^{1-\eta_h})`$ exceptions. In total the main term after subtraction is $`N_p(1+\lambda_p)/2`$.

**All targets.** For every target and $h\ge2$, use $`f_s(1-L^{-10})+s/h\ge1-L^{-10}`$ pointwise and the trivial upper bound on $R_p(n)$. The main term after subtraction is now

```math
N_p\left(\lambda_p+(1-\lambda_p)\frac{h+1}{2h}-\frac1h\right)
=N_p\left(1-\frac1h\right)\frac{1+\lambda_p}{2}.
```

To make the errors precise, write $\rho=1$ in the first case and $`\rho=1-1/h`$ in the second. The sum of the blockwise conditional expectations, minus $R_p(n)/h$, is bounded below for $p=2,3$ by

```math
\rho N_p\frac{1+\lambda_p}{2}+c_2 B\sqrt L-O(B\log L)-o(BL)
```

with an absolute $c_2>0$. For $`5\le p\le L^4`$ the bound is

```math
\rho N_p/2-O(B\sqrt L+B\log L)-o(BL).
```

In fact the gain of Section 3 is weighted by a fixed positive probability for each of 2 and 3. All other primes may lose $`O(\sqrt L)`$ per block. The per-position means above apply over the full digit ranges. Removing boundary positions or bad blocks costs at most two per removed position. Omitting the bottom and top fractions $1/L$ costs $`O(N_p/L+1)`$ more. The tolerance of (2) and the chosen-digit loss $L^{-10}$ contribute $O(N_p/L^2)$. All these losses fit the displayed errors, where little-oh refers to $X\to\infty$ at fixed $L,h$.

The difference between $S_p$ and the sum of its conditional expectations is a sum of martingale differences each bounded by $2(L+1)$ in absolute value. Its second moment is $`O(B(L+1)^2)`$ by orthogonality. Thus there is a path on which all scores attain the preceding lower bounds up to $o(BL)$, for example by allowing an additional deviation of $`2(L+1)B^{2/3}`$ per prime and using a union bound for fixed $L$. Every point of the final interval retains these scores.

As $B$ is asymptotic to $`(1-2/L)\log X/(L\log2)`$, for some absolute $c_3>0$ and all sufficiently large fixed $L$, the chosen path satisfies

```math
\frac{(p-1)(S_p-R_p(n)/h)}{\log X}\ge \rho C_0+\frac{c_3}{\sqrt L}\qquad(p=2,3).
```

For the other fixed primes $`(S_p-R_p(n)/h)/N_p\ge\rho/2-O((\log L)/\sqrt L)-o(1)`$ uniformly since $`\log p\le4\log L`$. The increasing function $`(p-1)/(2\log p)`$ has value $`2/\log 5>C_0`$ at 5. Since $\rho\ge1/2$, we can take $L$ sufficiently large and fix $`\delta=c_3/(2\sqrt L)`$, decreasing $c_3$ if necessary. With $`m=\lfloor\rho h(C_0+\delta)\log X\rfloor`$ the demand (1) holds for all $`p\le L^4`$. There is no dependence of this choice of $\delta$ on $h$. For the pointwise assertion take $X=n$.

## 5. Growing primes and exact divisibility

The final interval contains at least $`X^{1/L}`$ consecutive integers. Choose $a$ uniformly in it. First consider $`L^4\lt p\le(\log X)^4`$. Use

```math
J=\lfloor(\log_p X)/(2L)\rfloor,\qquad w=\lceil 10\log_p\log X\rceil,\qquad
H_p=\max_{0\le i\lt m}\nu_p(T-i).
```

Fix an index $i$ attaining $H_p$. Summing the counts of multiples gives $`D_p\le m/(p-1)+H_p`$. With probability $1-o(1)$ simultaneously over these primes, $`a\bmod p^w>i`$. Indeed $`p^w\ge(\log X)^{10}`$, $w=o(J)$ uniformly, and the law of $a$ modulo $p^J$ differs from uniform in total variation by $`O(X^{-1/(2L)})`$. At every level $`w\le j\le H_p`$ we then have $`T\bmod p^j=i\lt a\bmod p^j`$, supplying at least one unit of carry. This accounts for at least $H_p-w$ units. We need at most $`m/(p-1)+w`$ more.

**For $h\ge2$ there is no restriction on $n$.** Consider levels $`w\le j\le J`$ where digit $j-1$ of $a$ (units digit indexed by zero) is at least $`\lceil 9p/10\rceil`$. With probability $1-o(1)$ simultaneously there are at least $J/30$ such levels for every prime in this range. Indeed for uniform residues the digits are independent, so the failure probability is $`\exp(-\Omega(J))`$ by a binomial tail bound. We can sum this and the total variation errors over the primes since $`J\gg_L\log X/\log\log X`$.

Each such level gives at least $h/4$ units **in addition** to any unit already counted. If $j>H_p$, use $`hr_P-s_P\ge0.9h-1\ge h/4`$. If $j\le H_p$, then $`s_P=i/p^j\lt1/10`$ for large $X$ and $`0.9h-1/10\ge1+h/4`$. Hence we gain at least $hJ/120$ extra units. This exceeds $`m/(p-1)+w`$ uniformly since $`(p-1)/\log p\gg L^4/\log L`$ and $m\le2h\log X$. This is where repeated arguments help even at targets near a high prime power.

**For $h=1$ we use [Branch's target sieve](https://github.com/oakplank/mathematics/blob/8dd31629d838fb84831cf430c31e83dd02926c6c/erdos/400-factorial-excess/logarithmic-exceptions/target-sieve.md).** Here are details in the present parameters. Put $D=\lfloor J/2\rfloor$ and $\theta=1/16$. Exclude targets with $H_p>D$ for any such prime. For each prime there are at most $`m(X/p^{D+1}+1)`$ of them and $`p^{D+1}\ge X^{1/(4L)}/p`$. This costs a power saving.

For uniform $T\bmod p^J$, call a digit favourable if at least $`\lceil p^{1-\theta}\rceil`$ digits are larger. A digit fails with probability at most $`2p^{-\theta}`$. The probability of fewer than half favourable among digits $D$ through $J-1$ is at most

```math
2^{J-D}(2p^{-\theta})^{(J-D)/2}\le p^{-\theta(J-D)/4}
```
for sufficiently large $L$. This is a negative power of $X$ uniformly. Summing over these primes, including total variation errors $`O(X^{-1+1/(2L)})`$, still costs only $`O(X^{1-\eta})`$ targets for some $\eta>0$.

For any remaining target, at each favourable digit the corresponding digit of $a$ is larger with probability at least $p^{-\theta}$ under uniform residues. These events are independent and force carries above $H_p$. By another binomial tail bound there are at least $`Jp^{-\theta}/8`$ successes except with probability $`\exp(-\Omega(Jp^{-\theta}))`$. The gain exceeds $`m/(p-1)+w`$ since $`(p-1)/(p^\theta\log p)\gg L^{4(1-\theta)}/\log L`$ and $`Jp^{-\theta}\gg_L(\log X)^{3/4}/\log\log X`$. Again the errors and total variation distances sum to $o(1)$.

For a larger prime $`p>(\log X)^4`$ dividing $T!/n!$, there is a unique multiple of $p$ among $n+1,\ldots,T$, since $m\lt p$. Let its valuation be $e$. Then $`T\bmod p^j\lt m`$ for every $1\le j\le e$. If $`a\bmod p\ge m`$, then $`a\bmod p^j\ge m`$ for all these $j$, forcing at least one carry unit at each, hence the required $D_p=e$. The failure probability is at most $`m/p+mX^{-1/L}`$ per prime. There are at most $`O_h((\log X)^2)`$ prime divisors of the product, so their total failure probability tends to zero.

Thus one choice meets every prime demand. This proves the theorem.

## Scope

The gain comes from selecting the multiple separately in each block using the other base's **conditional** score. This selection is compatible with all later refinements. No joint independence of different prime expansions of the target is assumed. The argument on this page alone supplies neither a matching upper coefficient nor convergence of the normalized excess. A different argument gives both asymptotics [for two factors](two-factors/README.md).

[Source and verification notes](SOURCES.md) give related work and the finite checks. The argument is a written proof without independent review or Lean verification.
