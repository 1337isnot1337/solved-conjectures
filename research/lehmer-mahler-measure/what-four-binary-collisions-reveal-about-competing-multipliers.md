# What four binary collisions reveal about competing multipliers

Fix a prime $`p`$, a nonzero $`x\in\mathbb F_p`$, and a width $`1\le m<p`$. Let $`F=U-V`$ be the difference of two independent fair binary polynomials on the sites $`0,\ldots,m-1`$. Write $`C_m(x)=\Pr(F(x)=0)`$, and use the probability and logarithmic cost of a **nonidentical** collision,
```math
 b=C_m(x)-2^{-m},\qquad E=-\ln b.
```
Assume $`b>0`$. A sampled return has the law of $`F`$ conditioned on $`F\ne0`$ and $`F(x)=0`$. A competitor $`y\in\mathbb F_p^\times`$ accepts the fraction $`a_y=\Pr(F(y)=0\mid F\ne0,F(x)=0)`$ of these returns. The reference mark itself has $`a_x=1`$. All logarithms are natural.

Four independent returns leave at most $`O((1+E)/\ln(2+m/(1+E)))`$ common roots on average. This counts degrees of irreducible factors over the whole algebraic closure, with multiplicities. In particular the same bound holds for $`\sum_y a_y^4`$. For a prescribed set of $`s=o(m)`$ competitors accepting on average a fixed fraction $`\rho>0`$ of the returns, one has the sharper lower bound $`E\ge(\rho/2-o(1))s\ln(m/s)`$. The coefficient is sharp for average agreement.

## Divisibility of an unconditioned difference

Let $`D\in\mathbb F_p[T]`$ be monic of degree $`d\in[1,m]`$, with nonzero constant coefficient. Put $`j=\lfloor m/d\rfloor`$. Then
```math
 \Pr(D\mid F)\le A_j^d,\qquad
 A_j=4^{-j}\binom{2j}{j}\le(3j+1)^{-1/2}\le(2m/d)^{-1/2}.               \tag{1}
```
In the additive group of $`\mathbb F_p[T]/(D)`$, the powers in each consecutive block of $`d`$ positions form a basis. Multiplication by $`T`$ is invertible, so this holds even when $`D`$ has repeated factors. By character orthogonality the collision probability is the mean of a product of the nonnegative factors $`\cos^2(\pi h_i/p)`$, with $`h_i`$ the evaluations of a uniformly random linear functional on the successive powers. Dropping the trailing incomplete block raises the product. Apply Hölder with exponent $`j`$ to the $`j`$ remaining block functions. Within each block the $`d`$ evaluations are independent and uniform, so its $`j`$-th moment is $`A_j^d`$. Indeed the mean of $`\cos^{2j}(\pi h/p)`$ is $`4^{-j}\binom{2j}{j}`$ by its Fourier expansion and $`j<p`$. The first inequality for $`A_j`$ is equality at $`j=1`$ and follows by induction from $`A_{j+1}/A_j=(2j+1)/(2j+2)`$. Finally $`3j+1\ge2(j+1)>2m/d`$.

## The degree remaining after four tests

Fix **any** first nonzero return $`F_0`$, then sample three more independently. Let $`G`$ be the degree of their monic common gcd in $`\mathbb F_p[T]`$ after removing all powers of $`T`$. Put $`c=\tfrac32\ln2-1>0`$ and $`g(d)=d\ln(\mathrm e m/d)`$. For $`1\le D_0\le m`$,
```math
 \Pr(G\ge D_0\mid F_0)
 \le \sum_{d=D_0}^m\binom md \exp(3E) A_{\lfloor m/d\rfloor}^{\,3d}
 \le \frac{\exp(3E-cg(D_0)/2)}{\exp(c/2)-1}.                         \tag{2}
```
The fixed host has at most $`\binom md`$ monic divisors of degree $`d`$ even after passing to its splitting field. Label its at most $`m`$ roots with multiplicity and select a $`d`$-subset for each divisor. For each such divisor defined over $`\mathbb F_p`$ with nonzero constant, (1) bounds the probability that one conditioned return is divisible by it by $`\exp(E)A_j^d`$. If the full gcd has degree $`d`$, the gcd itself is one of the divisors in this union. This argument does not require a factor of every intermediate degree. Using $`\binom md\le(\mathrm e m/d)^d`$, the exponent after removing $`3E`$ is at most $`-d(c+\tfrac12\ln(m/d))\le-cg(d)`$. The function $`g`$ is increasing on $`[1,m]`$ and $`g(d)\ge d`$. Thus $`2g(d)\ge g(D_0)+d`$, giving the geometric sum in (2).

Consequently, with absolute implied constants,
```math
 \mathbb E G\ll\min\!\left(m,\frac{1+E}{\ln(2+m/(1+E))}\right),
 \qquad
 \sum_{y\in\mathbb F_p^\times} a_y^4\le\mathbb E G .                  \tag{3}
```
For the expectation, take the first integer $`D_0`$ with $`cg(D_0)\ge 12E+4`$, or use $`G\le m`$ if none exists. Above this cutoff the unsummed terms in (2) are bounded by $`\exp(-cg(d)/2)`$ and hence by $`\exp(-cd/2)`$. Summing the tails adds an absolute constant. Inverting $`d\ln(\mathrm e m/d)`$ gives the first estimate, with its rounding constant absorbed since (1) at $`D=T-x`$ implies $`E\ge\tfrac12\ln(2m)`$. For the second inequality sample the first host independently from the same conditioned law. A competitor is a root of all four with probability $`a_y^4`$.

## How much growth agreement forces at the original mark

For **any** specified set $`Y`$ of $`1\le s\le m`$ distinct nonzero competitors, let $`h(t)=-t\ln t-(1-t)\ln(1-t)`$, with $`h(0)=h(1)=0`$. Then
```math
 E\ge\frac12\ln(2m/s)\sum_{y\in Y}a_y-\sum_{y\in Y}h(a_y).            \tag{4}
```
Under a single conditioned draw let $`J=\{y\in Y:F(y)=0\}`$. For any realized nonempty mask $`S`$ of size $`d`$, the probability that $`J=S`$ is at most $`\exp(E)(2m/d)^{-d/2}`$ by (1) applied to $`\prod_{y\in S}(T-y)`$. For the empty mask the bound is $`\exp(E)`$. Take minus logarithms, average, and use $`H(J)\le\sum_{y\in Y}h(a_y)`$, by subadditivity of Shannon entropy.

Suppose the mean agreement on $`Y`$ is at least $`\rho>0`$. Jensen's inequality gives $`\sum_y a_y^4\ge\rho^4 s`$. Combining (3) and (4) yields
```math
 E\gg_\rho s\ln(2m/s)-O_\rho(1),\qquad
 E\ge \frac{\rho s}{2}\ln(2m/s)-s\ln2 .                              \tag{5}
```
For the first inequality, use (4) for $`m/s`$ sufficiently large in terms of $`\rho`$, and use (3) for bounded $`m/s`$. In the latter range $`1+E\gg\rho^4s`$. Thus if $`s\ge\delta m`$ and $`\rho,\delta>0`$ are fixed then $`C_m(x)=2^{-m}+\exp(-E)\le\exp(-c_{\rho,\delta}m)`$ for all large $`m`$. At least $`1/C_m(x)`$ distinct binary sums follow by Cauchy–Schwarz.

There is an explicit estimate at every positive density. Apply (4) to the $`k`$ highest acceptance probabilities in $`Y`$, for any $`1\le k\le s`$. Their mean $`\bar a`$ is at least $`\rho`$, and their total binary entropy is at most $`k h(\bar a)\le k\bar a\ln(\mathrm e/\bar a)`$. Hence
```math
 E\ge \max_{1\le k\le s}\ \rho k
       \left[\frac12\ln(2m/k)-\ln(\mathrm e/\rho)\right]_+ .
```
For example take $`k=\lfloor 2\mathrm e^{-3}\rho^2s\rfloor`$. When $`2\mathrm e^{-3}\rho^2s\ge2`$ this gives $`E\ge(\mathrm e^{-3}/2)\rho^3s\ln(\mathrm e m/s)`$. At exact agreement (1) directly gives $`E\ge-s\ln A_{\lfloor m/s\rfloor}`$.

These tests can use shorter witnesses at the original logarithmic width $`n=\lceil\log_2 p\rceil`$. If $`C_n(x)\ge\exp(-\eta n)`$, then $`C_m(x)\ge C_n(x)`$ at every $`m\le n`$ by convolution. As soon as $`m\ln2\ge\eta n+\ln2`$ one has $`b\ge\tfrac12\exp(-\eta n)`$. The packet and incidence bounds then apply at width $`m`$ with $`E\le\eta n+\ln2`$, at this same mark and prime. No order hypothesis is needed. Large multiplicative order alone does not provide the family $`Y`$ of agreeing competitors used in (5).

## Sharpness for fractional average agreement

Take distinct fixed primes $`q,r`$, and primes $`p\equiv1\bmod qr`$. Take $`x`$ of order $`q`$, put $`d=q-1`$, and let $`m=\lceil\log_2 p\rceil`$. Any signed return tested at a primitive $`q`$-th or $`r`$-th root has exactly the corresponding characteristic-zero vanishing condition for all sufficiently large $`p`$. In fact a nonzero value at a primitive complex $`l`$-th root, $`l=q`$ or $`r`$, has nonzero integral norm at most $`m^{l-1}<p`$, whereas vanishing at a marked reduction would force divisibility of that norm by $`p`$. Consequently all $`d`$ roots of order $`q`$ accept every return at $`x`$.

Here $`C_m(x)\asymp_q m^{-d/2}`$. The upper bound follows from (1) for the reduction of the cyclotomic polynomial $`\Phi_q`$, using the exact native vanishing just proved. For the lower bound express a native binary sum in the basis $`1,\zeta_q,\ldots,\zeta_q^{q-2}`$. Each coordinate is the difference between the binomial counts in two exponent classes modulo $`q`$, and has variance $`O(m)`$. A box of side $`O_q(\sqrt m)`$ around the mean therefore contains at least half the mass, which gives the lower collision bound by Cauchy–Schwarz. Each added competitor of order $`r`$ accepts only $`O_{q,r}(m^{-(r-1)/2})`$ of the nonidentical returns, by (1) for $`\Phi_q\Phi_r`$ and the lower bound for $`b`$.

Choose $`s-d`$ such extra competitors, where $`d\le s\le d+r-1`$. The mean agreement tends to $`d/s`$ and $`E=\tfrac d2\ln m+O_q(1)`$. For any prescribed $`0<\rho\le1`$, take successive primes $`q\to\infty`$, set $`s=\lfloor(q-1)/\rho\rfloor`$, and fix a sufficiently large prime $`r`$ at each stage. Choose $`p\equiv1\bmod qr`$ sufficiently large before advancing to the next $`q`$. There are arbitrarily large such primes, for example by taking prime divisors of $`\Phi_{qr}(N)`$ with $`N`$ divisible by $`qr`$ and all previously excluded primes. This gives $`s=o(m)`$, mean agreement at least $`\rho`$ tending to $`\rho`$, and $`E/(s\ln(m/s))\to\rho/2`$. Thus the leading coefficient is sharp for every positive fractional average, even along a sequence with the order tending to infinity. The orders here can be much smaller than $`m`$. Optimal constants for pointwise agreement thresholds at high-order marks remain open.
