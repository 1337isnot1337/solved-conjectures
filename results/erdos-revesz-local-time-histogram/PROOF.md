# The lower envelope of the largest class of equally visited sites

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`S_0=0`$ and let the increments be independent, taking the values $`1`$ and $`-1`$ with equal probability. For integers $`n,r\ge1`$ define

```math
\xi(x,n)=\#\{1\le j\le n:S_j=x\},\quad
f_r(n)=\#\{x\in\mathbb Z:\xi(x,n)=r\},\quad
M_n=\max_{r\ge1} f_r(n).
```

**Theorem.** With natural logarithms, almost surely

```math
\liminf_{n\to\infty}\frac{M_n\log\log n}{\log n}=\frac12. \tag{1}
```

Thus $`M_n\to\infty`$ almost surely. A largest set on which $`\xi(\cdot,n)`$ is a positive constant is a whole level of maximum cardinality. Hence $`M_n=|A(n,1)|`$ in the notation of P. Erdős and P. Révész, *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), pp. 309, 319–320. This proves the first assertion of their conjecture in §5. See <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=317>, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=327> and <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=328>.

We also use $`L_n(x)=\xi(x,n)+\mathbf1_{\{x=0\}}`$, which counts time zero. Write $`f_r^{(0)}(n)`$ and $`M_n^{(0)}`$ for the resulting frequencies and maximum. Only the origin changes level, so

```math
-1\le f_r^{(0)}(n)-f_r(n)\le1,\qquad M_n-1\le M_n^{(0)}\le M_n+1.
```

In particular (1) holds with either convention.

## Two ways of reading the path

To get a lower bound at every large time, we leave some two-step loops unoriented. Their midpoints give independent fluctuations in the visit counts of many sites. We group sites for which a whole interval of counts has comparable point probabilities, then estimate the chance that many sites attain the same count.

For the opposite inequality it suffices to find good times among the returns to zero. At a return, read the edge crossings in order of distance from zero. For each $`r`$ we can then predict the probability that the next site has local time $`r`$. The main estimate bounds the sums of these probabilities simultaneously for all relevant $`r`$. The smoothness needed for this estimate comes from the transition probabilities of a branching process.

Throughout, $`c,C`$ denote positive absolute constants that may change between uses.

## 1. Loops with independent orientations

Let $`\tau_K`$ be the time of the $`K`$th return to zero after time zero, from either side, with $`\tau_0=0`$. Write $`T_j`$ for the first hitting time of $`j\ge0`$. By recurrence, symmetry and the strong Markov property, each successive return takes one step plus an independent copy of $`T_1`$. Adding $`K`$ independent copies of $`T_1`$ gives the law of $`T_K`$ by stopping at successive levels. Thus $`\tau_K`$ has the law of $`K+T_K`$. Reflection and the fair-walk exponential bound give, for integers $`N,u\ge1`$,

```math
\mathbb P\{L_N(0)\ge u\}
=\mathbb P\{\tau_{u-1}\le N\}
\le\mathbb P\{\max_{j\le N}S_j\ge u-1\}
\le 2e^{-(u-1)^2/(2N)}. \tag{2}
```

Take $`N=2^m`$ large and set

```math
\ell=\log\log N,\qquad H=\lceil\sqrt N\,\ell\rceil,\qquad
b=\left\lfloor\frac{\sqrt N}{100\ell}\right\rfloor .
```

Except with probability at most $`Ce^{-c\ell^2}`$ we have both

```math
\max_{j\le N}|S_j|\le H,\qquad
\sum_x L_N(x)\mathbf1_{\{L_N(x)>H\}}\le N/100. \tag{3}
```

The first bound follows by reflection. For the second, the expected sum on the left equals $`\sum_{j=0}^N\mathbb P\{L_N(S_j)>H\}`$. At deterministic time $`j`$, count visits to $`S_j`$ up to $`j`$ and from $`j`$ onward, including $`j`$ in both counts. Reversing the first $`j`$ increments and using the fresh increments thereafter gives the respective laws $`L_j(0)`$ and $`L_{N-j}(0)`$. If the total exceeds $`H`$, one count exceeds $`H/2`$. Apply (2) and Markov's inequality.

Reveal the even-time positions up to $`N/2`$ and the entire path from $`N/2`$ to $`N`$. For each even $`x`$ let $`h_x`$ be the number of blocks $`[2i,2i+2]\subset[0,N/2]`$ with both endpoints at $`x`$. Before revealing the path, the total number of these loops has law $`\mathop{\mathrm{Bin}}(N/4,1/2)`$ since each pair of increments must have opposite signs. It is at least $`N/10`$ except with probability $`e^{-cN}`$. Each loop gives a distinct visit at its start, so $`h_x\le L_N(x)`$. On (3), the centers with $`h_x\lt b`$ account for at most $`(2H+1)b\le0.021N`$ loops and those with $`h_x>H`$ for at most $`N/100`$. This leaves at least $`N/16`$ loops and hence at least $`N/(16H)`$ centers with $`b\le h_x\le H`$ when the total is at least $`N/10`$.

Select the larger of the classes $`0,2`$ modulo four among these centers, breaking ties deterministically. If fewer than $`N/(32H)`$ are selected, declare failure. This decision uses only the revealed positions. The preceding bounds give a failure probability of at most $`Ce^{-c\ell^2}`$ for the whole interval $`[N/2,N]`$.

Keep hidden the midpoints of the first $`b`$ loops at each selected center and reveal all remaining positions. Call the resulting information $`\mathcal D`$. Given the even positions, each returning block has two equiprobable orientations, independently across blocks, since the increments of disjoint blocks are independent and each block displacement is fixed separately. The selection rule never inspected the hidden orientations. We use (3) only to bound the probability of failure, without imposing (3) on the completions.

The possible hidden midpoints $`\{x-1,x+1\}`$ are disjoint for distinct selected centers. Hence, conditionally on $`\mathcal D`$, simultaneously for all integers $`N/2\le n\le N`$,

```math
\xi(x+1,n)=u_x(n)+Y_x,\qquad
Y_x\ \text{independent with law }\mathop{\mathrm{Bin}}(b,1/2). \tag{4}
```

Here $`u_x(n)`$ counts the revealed visits at positive times to $`x+1`$ through $`n`$. All hidden loops have already ended, so the same $`Y_x`$ works throughout this interval. Since $`\sum_x u_x(N)\le N`$, dropping centers with $`u_x(N)>1000H`$ leaves at least $`N/(40H)`$ on success.

The fair orders and shifted binomial counts in (4) occur in Kiwi S0381, *Ties between favourite sites have density zero*, §§1–2, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md#L19-L45>. A related decomposition by two-step excursions appears in Chenxu Hao, Xinyi Li, Izumi Okada and Yushu Zheng, *Favorite Sites for Simple Random Walk in Two and More Dimensions*, (2.12)–(2.13), <https://arxiv.org/pdf/2409.00995v2#page=6>. Here we retain disjoint pairs of possible midpoints at many centers at once.

## 2. How many counts agree?

Fix a successful realization of $`\mathcal D`$ and a time $`n\in[N/2,N]`$. Put $`q=\lfloor\sqrt b/16\rfloor`$. Sort the retained centers by the intervals $`[v,v+q)`$ containing their offsets $`u_x(n)`$, where $`v=0,q,2q,\ldots`$. For such an interval take the $`q`$ positive target values

```math
v+\lfloor b/2\rfloor+j,\qquad 0\le j\lt q.
```

For every center in the interval, each target requires a binomial outcome within $`q+1`$ of $`b/2`$. Stirling's formula gives probability at least $`c/\sqrt b\ge c_0/q`$ there, for some fixed $`0\lt c_0\lt1`$. We can thus generate each count by first choosing, with probability $`c_0`$, a uniform target from the interval's list. Otherwise sample from the residual law obtained by subtracting $`c_0/q`$ at every target and normalizing. Do this independently over centers. We count only the uniform choices.

Within each interval divide the centers in increasing order into groups of size

```math
s=\lfloor c_1 q/\ell^2\rfloor,
```

dropping any incomplete group. There are at most $`1001H/q`$ intervals for large $`N`$. As $`H^2\sim N\ell^2`$, we can fix $`c_1>0`$ small enough that at most $`1001Hs/q\le N/(80H)`$ centers are lost. For the number $`D`$ of groups,

```math
Dq\ge Ds\ge N/(80H),\qquad s\asymp N^{1/4}\ell^{-5/2}. \tag{5}
```

In one group each of $`s`$ independent trials gives any specified label with probability $`p=c_0/q`$ and gives no label with probability $`1-c_0`$. Write $`X_j`$ for the multiplicity of label $`j`$. For any integer $`k\ge1`$,

```math
\mathbb P\{\max_j X_j\lt k\}
\le\prod_j\mathbb P\{X_j\lt k\}
\le \exp(-q\,\mathbb P\{\mathop{\mathrm{Bin}}(s,p)\ge k\}). \tag{6}
```

Indeed, given $`X_j=a`$, the other labels come from $`s-a`$ trials with their probabilities divided by $`1-p`$. For any subset of those labels the chance that all their multiplicities are below $`k`$ increases weakly with $`a`$, by deleting trials. Averaging this chance conditional on $`X_j\lt k`$ can only decrease its mean. Peeling off one label at a time proves the product bound.

Fix $`0\lt\varepsilon\lt1/2`$ and take $`k=\lfloor(1/2-\varepsilon)\log N/\ell\rfloor`$. For large $`N`$ we have $`1\le k\le s`$ and $`p\le1/2`$. Since $`sp\asymp\ell^{-2}`$,

```math
\mathbb P\{\mathop{\mathrm{Bin}}(s,p)\ge k\}
\ge\binom{s}{k}p^k(1-p)^{s-k}
\ge (sp/k)^k e^{-2sp}
=N^{-1/2+\varepsilon+o(1)}. \tag{7}
```

Here $`\binom{s}{k}\ge(s/k)^k`$ by the product formula and $`\log(k/(sp))=\ell+O(\log\ell)`$. Groups are independent. Even if the same numerical target occurs in several groups, $`k`$ occurrences in just one group suffice. By (5)–(7), the conditional probability that $`M_n\lt k`$ is at most $`\exp(-N^{\varepsilon/2})`$ for all large $`N`$.

This estimate is uniform in the revealed data on success. Summing over the times in the interval and charging selection failure once gives

```math
\mathbb P\{\min_{N/2\le n\le N}M_n\lt k\}
\le Ce^{-c\ell^2}+(N+1)\exp(-N^{\varepsilon/2}).
```

Both terms are summable over $`m`$ since $`\ell=\log(m\log 2)`$. By Borel–Cantelli the bound $`M_n\ge k`$ holds throughout every sufficiently late interval, almost surely. The ratio $`\log n/\log\log n`$ is uniformly asymptotic to $`\log N/\ell`$ there. Letting $`\varepsilon`$ decrease to zero through a sequence proves the lower bound in (1).

## 3. Edge crossings at a return

Stop at $`\tau_K`$, for a deterministic integer $`K\ge1`$. For $`\sigma\in\{+1,-1\}`$ let $`Z_t^\sigma`$ count crossings from $`\sigma t`$ to $`\sigma(t+1)`$ through this return. Given $`Z_0^+=i`$, the two sides are independent Markov chains starting at $`i`$ and $`K-i`$, with zero absorbing and transition probabilities

```math
Q(i,j)=\binom{i+j-1}{i-1}2^{-i-j}\qquad(i\ge1,\ j\ge0). \tag{8}
```

Indeed, give each site an independent sequence of fair departure directions and use the next one on each visit requiring a step. Every prescribed finite path has the correct probability since it uses fresh entries. The first $`K`$ directions at zero determine the initial populations. Each edge has equally many crossings in both directions by $`\tau_K`$. At distance $`t+1`$ on a given side, if there are $`i>0`$ arrivals from the inner neighbor, the last departure is the $`i`$th one inward. Thus the number of outward departures is the number of failures before $`i`$ successes in a fresh sequence, giving (8). Zero arrivals give zero outward departures. Iteration uses only the initial count and the sequences on that side. The elapsed time of the excursions is left unrestricted.

This is the branching representation credited to F. B. Knight by Bálint Tóth, *Multiple covering of the range of a random walk on* $`\mathbb Z`$, p. 356, <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=358>. Tóth counts returns from a specified side. For the excursion construction and the surviving families used below, see also OpenAI Codex and Cinna Davis, *Distinct favourite sites of simple random walk on the line*, §§1 and 3, <https://github.com/1337isnot1337/solved-conjectures/blob/97bf8971ba51617f85771b226b43fa5952037cf4/results/erdos-revesz-favourite-sites/PROOF.md#L43-L67> and <https://github.com/1337isnot1337/solved-conjectures/blob/97bf8971ba51617f85771b226b43fa5952037cf4/results/erdos-revesz-favourite-sites/PROOF.md#L183-L193>.

At every nonzero site all visits have departures, giving

```math
\xi(\sigma(t+1),\tau_K)=Z_t^\sigma+Z_{t+1}^\sigma.
```

For one chain $`Z`$ set $`I_t(r)=\mathbf1_{\{Z_t+Z_{t+1}=r\}}`$. Given $`Z_0,\ldots,Z_t`$, its mean is $`g_r(Z_t)`$, where

```math
g_r(i)=\tfrac12\,\mathbb P\{1+\mathop{\mathrm{Bin}}(r-1,1/2)=i\}. \tag{9}
```

Indeed for $`1\le i\le r`$ this equals $`Q(i,r-i)`$, and elsewhere it is zero. In particular $`\sum_i g_r(i)=1/2`$. Write

```math
C_r=\sum_{t\ge0}I_t(r),\qquad A_r=\sum_{t\ge0}g_r(Z_t),\qquad
f_r(\tau_K)=C_r^++C_r^-+\mathbf1_{\{r=K\}}. \tag{10}
```

The superscripts indicate the two sides. The last term counts the origin. Our aim is to bound the maximum of the sums $`A_r`$ before estimating the tails of $`C_r`$.

## 4. Smoothing in the destination of the chain

Write $`\mathbb P_i,\mathbb E_i`$ for a chain starting at $`i`$. Each particle has an independent geometric number of children with probabilities $`2^{-j-1}`$ for $`j\ge0`$. Its generating function is $`\phi(z)=1/(2-z)`$. Since $`1/(1-\phi(z))=1+1/(1-z)`$, iteration gives

```math
\mathbb E_i z^{Z_t}=\left(1-\frac{1-z}{1+t(1-z)}\right)^i.
```

For $`t\ge1`$ put $`p=1/(t+1)`$. A family survives to generation $`t`$ with probability $`p`$ and then has size $`j\ge1`$ with conditional probability $`p(1-p)^{j-1}`$. In particular extinction occurs almost surely. The sum of $`a\ge1`$ surviving sizes has the law of the trial number of the $`a`$th success in independent Bernoulli trials of parameter $`p`$. With $`b_m(k)=\mathbb P\{\mathop{\mathrm{Bin}}(m,p)=k\}`$ extended by zero outside its support, this gives

```math
Q^t(i,j)=p\sum_{a\ge1} b_i(a)b_{j-1}(a-1)\qquad(j\ge1). \tag{11}
```

Define $`G(i,j)=\sum_{t\ge0}Q^t(i,j)`$ for $`j\ge1`$ only, and $`Gh(i)=\sum_{j\ge1}G(i,j)h(j)`$. We first show

```math
\sup_{i\ge0,\ j\ge1}G(i,j)\le C. \tag{12}
```

By stopping at first entrance to $`j`$, it suffices to bound $`G(j,j)`$. For $`1\le t\le j`$ bound the first binomial mass in (11) by $`C/\sqrt{jp}`$ using Stirling's formula at the mode and $`p\le1/2`$. The second masses sum to one. This costs at most $`C/\sqrt{jt}`$ per generation. For $`t>j`$ the first masses sum over $`a\ge1`$ to the survival probability, at most $`jp`$, and each second mass is at most one. The cost is at most $`jp^2`$. Summing these bounds and adding one for generation zero proves (12).

Remove that generation by putting $`G_+(i,j)=G(i,j)-\mathbf1_{\{i=j\}}`$. For large $`R`$ and $`R/4\le j,j'\le2R`$ we claim

```math
\sup_i |G_+(i,j)-G_+(i,j')|\le C |j-j'|\frac{\log R}{R}. \tag{13}
```

Write $`\nabla b_m(k)=b_m(k-1)-b_m(k)`$. Split $`m\ge2`$ into $`a+b`$ with the two positive parts differing by at most one. Convolution and unimodality give

```math
\|\nabla b_m\|_\infty\le\|b_a\|_\infty\|\nabla b_b\|_1
=2\|b_a\|_\infty\|b_b\|_\infty
\le C\min\{1,(mp)^{-1}\}.
```

The equality counts the rise and fall of a binomial mass function. Since $`b_j-b_{j-1}=p\nabla b_{j-1}`$, a unit increase of the destination in (11) changes it by at most $`C\min\{p^2,p/R\}`$, uniformly in $`i`$. Sum $`Cp/R`$ for $`t\le R`$ starting at 1 and $`Cp^2`$ thereafter, then telescope in the destination to get (13).

For $`R\le r,s\lt2R`$ it follows that

```math
\|G(g_r-g_s)\|_\infty
\le C\left(R^{-1/2}+|r-s|\frac{\log R}{R}\right). \tag{14}
```

The generation-zero term is $`g_r-g_s`$, bounded by $`C/\sqrt R`$ from (9). For the other generations couple the random indices in (9) using initial segments of the same sequence of fair bits. Their distance is at most $`|r-s|`$, and both lie in $`[R/4,2R]`$ except with probability $`Ce^{-cR}`$ by the binomial tail bound. Use (13) for the difference on this interval and (12) on its complement.

## 5. Controlling all the sums of conditional probabilities

We first prove a tail estimate that allows cancellation. For a real function $`h`$ vanishing at zero, put

```math
B=\|G|h|\|_\infty\lt\infty,\qquad d=\|Gh\|_\infty,\qquad
a=\sqrt{Bd},\qquad W=\sum_{t\ge0} h(Z_t).
```

If $`d=0`$ then $`h=0`$ by $`h=Gh-QGh`$, with potentials set to zero at the absorbing state. Otherwise, for $`u>0`$,

```math
\sup_i\mathbb P_i\{|W|>u\}\le 2\exp\left(-\frac{u\log 2}{5a}\right). \tag{15}
```

Indeed $`d\le a`$ and the same identity for $`h`$ gives $`\|h\|_\infty\le2d`$. By the Markov property, the expected sum of $`|h(Z_t)h(Z_v)|`$ over $`t\le v`$ equals $`G(|h|G|h|)(i)\le B^2`$. We may therefore expand the signed second moment, counting the diagonal once, to get

```math
\mathbb E_i W^2=2G(h\,Gh)(i)-G(h^2)(i)\le2Bd=2a^2.
```

Given the chain through time $`t`$, the conditional expectation of $`W`$ is

```math
P_t+Gh(Z_t),\qquad P_t=\sum_{v\lt t}h(Z_v).
```

At the first $`t`$ with $`|P_t|\ge3a`$ this conditional expectation has absolute value at least $`2a`$. Apply conditional Jensen's inequality on each event that the first crossing is at $`t`$ and sum over $`t`$. The crossing probability is at most $`\mathbb E_i W^2/(4a^2)\le1/2`$.

At a crossing restart from $`Z_t`$, using $`h(Z_t)`$ as the first summand of the new block. The strong Markov property bounds each successive crossing probability by $`1/2`$ conditionally on reaching the restart. Every completed block has absolute sum at most $`3a+2d\le5a`$, and the unfinished block has absolute sum at most $`3a`$. Hence $`|W|>u`$ requires at least $`\lfloor u/(5a)\rfloor`$ crossings. This proves (15).

For $`h=g_r`$, (9) and (12) bound $`B=d`$ by an absolute constant, giving $`\mathbb P_i\{A_r>u\}\le Ce^{-cu}`$. For $`h=g_r-g_s`$, $`B`$ is still uniformly bounded while (14) controls $`d`$. We use the two bounds together to show that for a sufficiently large absolute $`C_1`$,

```math
\sup_i\mathbb P_i\left\{\max_{1\le r\le J}A_r>2C_1\log\log J\right\}
\longrightarrow0\qquad(J\to\infty). \tag{16}
```

In each dyadic interval $`[R,2R)`$ truncated at $`J`$, start a grid at $`R`$ with integer spacing $`\lfloor R/(\log R)^6\rfloor`$ for large $`R`$. Use every integer for $`R`$ below a fixed large cutoff $`R_0`$. There are $`O((1+\log J)^7)`$ grid points altogether. The chance that any grid value exceeds $`u`$ is at most $`C(1+\log J)^7 e^{-cu}`$.

For any remaining $`r`$, let $`s`$ be the preceding grid point. By (14) we have $`d\le C(R^{-1/2}+(\log R)^{-5})\le C'(\log R)^{-4}`$. Thus (15) bounds the chance that any such $`|A_r-A_s|`$ exceeds $`u`$ by

```math
C\sum_{R\ge R_0\ \mathrm{dyadic}} R\exp(-cu(\log R)^2).
```

The series converges at $`u=1`$ and tends to zero as $`u\to\infty`$. Taking $`u=C_1\log\log J`$ makes both failure probabilities tend to zero and proves (16).

## 6. The upper bound along returns

For a fixed $`r`$ and $`\theta>0`$, the conditional expectation of $`\exp(\theta I_t(r))`$ given the chain through $`t`$ is $`1+(e^\theta-1)g_r(Z_t)`$. Using $`1+y\le e^y`$ at each step gives an expectation at most one for the corresponding compensated exponential up to any finite generation. Fatou's lemma gives

```math
\mathbb E_i\exp\{\theta C_r-(e^\theta-1)A_r\}\le1.
```

Multiply the two factors for the two sides, using conditional independence given $`Z_0^+`$, then average over that initial count. For $`k>v>0`$ choose $`\theta=\log(k/v)`$. Markov's inequality gives

```math
\mathbb P\{C_r^++C_r^-\ge k,\ A_r^++A_r^-\le v\}
\le e^{-v}(ev/k)^k. \tag{17}
```

Take $`J=\lceil4K\log K\rceil`$. Each chain is a nonnegative martingale since the offspring mean is one. By the martingale maximal inequality, the probability that either chain ever reaches or exceeds $`K\log K`$ is at most $`K/(K\log K)`$, since their initial populations sum to $`K`$. Otherwise all local times at $`\tau_K`$ are at most $`J`$, including the origin's $`K`$ visits. By (16), with probability tending to one we also have

```math
\max_{1\le r\le J}(A_r^++A_r^-)\le v=4C_1\log\log J.
```

Take $`k=\lceil(1+\varepsilon)\log K/\log\log K\rceil`$ for fixed $`\varepsilon>0`$. By (10), $`M_{\tau_K}>k`$ requires at least $`k`$ nonzero sites in one class. Adding the two exceptional probabilities just bounded and summing (17) over $`r\le J`$ gives

```math
\mathbb P\{M_{\tau_K}>k\}\le o(1)+J(ev/k)^k=o(1).
```

Indeed $`\log J=\log K+O(\log\log K)`$ and $`\log(k/(ev))=\log\log K-2\log\log\log K+O_\varepsilon(1)`$, so the last product is $`K^{-\varepsilon+o(1)}`$.

Finally (2), with $`N=\lfloor K^2/(\log K)^2\rfloor`$ and $`u=K+1`$, bounds $`\mathbb P\{\tau_K\le N\}`$ by $`2e^{-(\log K)^2/2}`$. Thus the joint event

```math
E_K=\{M_{\tau_K}\le k,\ \tau_K\ge K^2/(\log K)^2\}
```

has probability tending to one. For each $`m`$, $`\mathbb P(\bigcup_{K\ge m}E_K)\ge\sup_{K\ge m}\mathbb P(E_K)=1`$. Intersecting over $`m`$ gives infinitely many such returns almost surely. Since $`F(t)=\log t/\log\log t`$ increases for large $`t`$, on these returns

```math
\frac{M_{\tau_K}}{F(\tau_K)}
\le\frac{k}{F(K^2/(\log K)^2)}
=\frac{1+\varepsilon}{2}+o(1).
```

Take a countable sequence $`\varepsilon\downarrow0`$ and combine with §2. This proves (1).
