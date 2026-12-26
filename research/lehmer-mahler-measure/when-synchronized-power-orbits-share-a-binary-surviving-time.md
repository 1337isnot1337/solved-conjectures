# When synchronized power orbits share a binary surviving time

Let $`p`$ be prime, $`Q=\ln p`$ and $`n=\lceil\log_2p\rceil`$. At a multiplier $`x`$ let $`u_x`$ be the collision probability of two independent fair binary sums on $`1,x,\ldots,x^{n-1}`$, and put $`E_x=-\ln u_x`$. Its squared Fourier transmission is
```math
 F_x(h)=\prod_{i=0}^{n-1}\cos^2(\pi h x^i/p),\qquad
               \frac1p\sum_h F_x(h)=u_x .
```
A frequency $`h`$ survives when $`\|h x^i/p\|_{\mathbb R/\mathbb Z}\le1/5`$ throughout the window.

Fix $`s\ge1`$ and $`0\lt\gamma\lt1`$. For each $`1\le i\le s`$ choose a binary multiplier $`x_i`$, a nonzero scalar $`c_i`$ and a clock multiplier $`y_i`$ of order at least $`p^\gamma`$. All can vary with the prime. In every integer interval $`I`$ of length $`p^\gamma\le T\le p-1`$ the fraction of times $`t`$ for which all the frequencies $`c_i y_i^t`$ survive their respective binary windows is at least
```math
       \exp\!\left(-C\sum_{i=1}^s E_{x_i}\right)-O_{s,\gamma}(p^{-\eta}),
             \qquad \eta=\eta(s,\gamma)>0 .                              \tag{1}
```
The constant $`C`$ is absolute. The clocks may coincide or have quotients of small order. In particular, a single interval with no synchronized return implies $`\sum_i E_{x_i}\gg_{s,\gamma}\ln p`$. When all the windows use $`x`$, this certifies a fixed power lower bound for its original binary support, since that support has size at least $`e^{E_x}`$.

For instance, when $`q=\mathop{\mathrm{ord}}_p(x)\ge p^\gamma`$, let $`B_c\subseteq\mathbb Z/q`$ be the times $`t`$ when $`c x^t`$ survives. For **every** prescribed $`j,c,c'`$ with $`c,c'\ne0`$, the pairs $`t\in B_c,\ j-t\in B_{c'}`$ have the density in (1) on each such interval, taking the two clocks $`x,x^{-1}`$. Thus $`B_c+B_{c'}=\mathbb Z/q`$ if $`E_x\le c_\gamma Q`$ for sufficiently small $`c_\gamma`$. Along a sequence with $`E_x=o(Q)`$ and $`q\ge p^{\gamma_0}`$ for fixed $`\gamma_0>0`$, the largest gap between these representations is $`p^{o(1)}`$, uniformly over the target and both cosets. Apply (1) with every fixed $`\gamma\lt\gamma_0`$. Earlier positivity gives a common survivor for translated windows with one clock. The incomplete exponential sum also treats the reversal of time on a prescribed segment. [Common forward shifts](multiplicative-correlations-of-long-runs-in-a-prime-cycle.md#simultaneous-runs-at-an-arbitrary-multiplier)

## Handling clocks with small relative order

Write $`e_p(z)=\exp(2\pi iz/p)`$. Consider real tests $`W_i(h)=\sum_b w_i(b)e_p(bh)`$ with $`w_i(b)\ge0`$, $`\sum_b w_i(b)=1`$ and $`0\le W_i\le1`$. Their field means are $`a_i=w_i(0)`$. If the individual and pairwise quotient orders of the clocks are all at least $`p^\epsilon`$, the incomplete Mordell sum estimate of Bourgain gives, for $`T\ge p^\epsilon`$,
```math
 \frac1T\sum_{t\in I}\prod_i W_i(c_i y_i^t)
       =\prod_i a_i+O_{s,\epsilon}(p^{-\eta'}),\qquad \eta'>0 .          \tag{2}
```
Indeed the all-zero Fourier choice gives the product of means. Every other choice restricts to a nonempty sublist, and the time offset only rescales its nonzero coefficients. Apply the incomplete estimate on that sublist, with exponent $`\epsilon/2`$ to allow equality in the order and length bounds. All coefficient weights together sum to one. [Bourgain, *Mordell type exponential sum estimates in fields of prime order*, Theorem 3.2](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf#page=5)

For arbitrary clocks of individual order at least $`p^\gamma`$, put $`\epsilon=\gamma/(3s)`$. Start with $`d=1`$. If two distinct elements among the $`y_i^d`$ have quotient of order $`v\le p^\epsilon`$, multiply $`d`$ by $`v`$. Equal elements stay equal and at least one new pair becomes equal. After at most $`s-1`$ steps one has $`d\le p^{(s-1)\epsilon}`$. Each distinct remaining clock has order at least $`p^\gamma/d`$ and every quotient of distinct remaining clocks has order above $`p^\epsilon`$.

In the time class $`t=t_0+dj`$ group the factors belonging to each common $`y_i^d`$. Each grouped test is a product of scalar dilates of its original tests. Its additive Fourier coefficients are nonnegative, sum to one and have constant term at least the product of the individual means. Each nonempty time class is a consecutive $`j`$-interval of length at least $`\lfloor T/d\rfloor\gt p^\epsilon`$ for all sufficiently large primes. Apply (2) to the distinct groups in that class and average with the actual class sizes. This proves the lower bound $`\prod_i a_i-O_{s,\gamma}(p^{-\eta})`$ with no pairwise order restriction. For each binary list the compact positive Fourier test supported on its surviving frequencies has $`a_i\ge u_{x_i}^C`$. It obeys all the conditions on $`W_i`$, proving (1). [Compact Fourier test for every binary list](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#a-compactly-supported-fourier-test)

## Overlap of the forward and reflected intensities

Now use one binary multiplier $`x`$ of order at least $`n`$. On $`I`$ normalize $`f(t)=F_x(c y^t)`$ and $`g(t)=F_x(c'(y')^t)`$ separately to probability laws $`P_f,P_g`$. Assume $`y,y',y/y'`$ all have order at least $`p^\gamma`$. The Hellinger affinity measures the overlap of the square roots of the two time distributions. If $`b=b_n(x)`$ is the greatest number of sites with distinct binary sums, then
```math
 E_x\le c_\gamma Q\quad\Longrightarrow\quad
 \sum_{t\in I}\sqrt{P_f(t)P_g(t)}\le e^{-c b},
 \qquad
 \|P_f-P_g\|_{\mathrm{TV}}\ge1-e^{-c b}.                                \tag{3}
```
Here $`c>0`$ can be taken absolute after fixing $`c_\gamma`$ sufficiently small. This applies to the forward and reversed physical clock of any mark of order $`q\ge p^{\gamma_0}`$, using $`y=x,\ y'=x^{-1}`$ and any fixed $`\gamma\lt\gamma_0`$, since $`y/y'=x^2`$ has order at least $`q/2`$.

Write $`\mathbb E_I`$ for uniform time average. Since the coefficients of $`F_x`$ are the binary difference probabilities, (2) gives $`\mathbb E_I f=u_x+O_\gamma(p^{-\eta'})`$, the same bound for $`g`$, and $`\mathbb E_I fg=u_x^2+O_\gamma(p^{-\eta'})`$. Take $`c_\gamma`$ small enough that the two individual means exceed $`u_x/2`$ and the last mean is at most $`2u_x^2`$.

Put $`S=\{t:f(t)>e^{-n/8}\}`$. The inequality $`-\ln w\ge1-w`$ applied to the squared cosines implies that the sum of the $`n`$ corresponding cosines of doubled angles exceeds $`3n/4`$ on $`S`$. Take a dissociated set $`D`$ of $`b`$ indices. Its translates $`D_v=(D+v)\cap[0,n)`$ for $`|v|\lt n`$ are dissociated and cover every site exactly $`b`$ times. At every $`t\in S`$ some translate therefore has cosine sum greater than $`3b/8`$. On it the product of $`1+\tfrac18\cos(2\pi c y^t x^i/p)`$ exceeds $`e^{b/32}`$ by $`\ln(1+\theta z)\ge\theta z-\theta^2`$ for $`\theta=1/8`$ and $`|z|\le1`$. As a function of the field seed this product has constant term one by dissociation and Fourier coefficient one-norm at most $`(9/8)^b`$. The one-clock case of Bourgain's estimate bounds its interval mean by $`1+O_\gamma(p^{-\eta'}(9/8)^b)\le2`$, after decreasing $`c_\gamma`$: conditioning outside $`D`$ gives $`b\ln2\le E_x`$. Markov's inequality and the union over translates give $`\Pr_I(S)\le4n e^{-b/32}`$. The unconditional rank estimate $`b\gg n(\ln\ln n/\ln n)^3`$ absorbs the prefactor. [Translated dissociated sets](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions) · [Rank at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

Cauchy–Schwarz on $`S`$ and the pointwise bound on its complement give
```math
 \mathbb E_I\sqrt{fg}\le
       \sqrt{\Pr_I(S)\,\mathbb E_I fg}+e^{-n/16}.
```
Divide by $`\sqrt{\mathbb E_I f\,\mathbb E_I g}`$. A further decrease in $`c_\gamma`$ absorbs the last term and proves the affinity bound. Total variation follows from $`\min(P_f,P_g)\le\sqrt{P_fP_g}`$. Thus even one alignment with affinity exceeding $`\exp[-c' n(\ln\ln n/\ln n)^3]`$ certifies $`E_x\gt c_\gamma Q`$, for a sufficiently small absolute $`c'>0`$. The existence of a qualifying alignment for every high-order mark remains open.

The doubling walk gives a positive-density example. On $`2^{m-1}\lt p\lt2^m`$ restrict to $`1.4\le2^m/p\le1.6`$ and $`\mathop{\mathrm{ord}}_p(2)>\sqrt p`$. The proportion among dyadic primes stays bounded below: the prime number theorem gives the subinterval and the small-order sieve for $`2`$ removes a vanishing proportion. Indeed primes with order at most $`\sqrt{2^m}/\ln^2(2^m)`$ divide a product of $`2^j-1`$ of log size $`O(2^m/\ln^4(2^m))`$. For the remaining excluded orders Ford's shifted-prime divisor estimate applies in the narrow band up to $`\sqrt{2^m}`$. [Square-root order sieve and Ford's bound](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

Here $`n=m`$. Telescoping gives $`F_2(1)=4^{-n}\sin^2(\pi 2^n/p)/\sin^2(\pi/p)\gg1`$. Each residue has at most two ordinary binary representatives, so each of its probabilities is at most $`2/2^n<2/p`$, and $`\sum_hF_2(h)=pu_2<2`$, writing $`u_2`$ for the width-$`n`$ collision at multiplier two. On any interval of length at most the order containing zero, the forward and reverse laws with $`c=c'=1`$ each give time zero a fixed positive mass. Their affinity is bounded below by that mass, meeting the individual criterion at the original width.
