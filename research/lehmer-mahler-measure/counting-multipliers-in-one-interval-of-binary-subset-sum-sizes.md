# Counting multipliers in one interval of binary subset-sum sizes

For an odd prime $`p`$ let $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$, and
```math
 S_m(x)=\left\{\sum_{j=0}^{m-1}\epsilon_jx^j:\epsilon_j\in\{0,1\}\right\},
 \qquad e_p(x)=\frac{\ln |S_n(x)|}{Q}.
```
For $`I=(a,b)`$ with $`0<a<b<1`$, let $`N_I(p)`$ count the distinct multipliers $`x\in\mathbb F_p^\times`$ of order greater than $`\sqrt p`$ with $`e_p(x)\in I`$. Multipliers giving identical support sizes count separately.

**Single-interval criterion.** Lehmer's conjecture holds if and only if there exists one such interval for which $`N_I(p)=O(\ln p)`$ on a set of primes of relative density one. In fact a bound for a specified $`(a,b)`$ forces $`\ln M(\alpha)\ge b\ln2`$ for every nontorsion algebraic unit $`\alpha`$.

**Multiplicity theorem.** Fix a nontorsion algebraic unit $`\alpha`$, and put
```math
 a_j=|S_j(\alpha)|,\qquad
 \sigma=\lim_{j\to\infty}\frac{\ln a_j}{j\ln2}.
```
For every $`I`$ as above with $`b>\sigma`$ and every fixed $`B\ge1`$, a positive proportion of primes in every sufficiently large dyadic interval satisfy $`N_I(p)>B\ln p`$. Write $`d_I(B)`$ for the lower limit of these proportions as the dyadic intervals $`(X,2X]`$ tend to infinity. Then as $`B\to\infty`$,
```math
 d_I(B)\ge
 \exp\!\left[-\left(\frac{2}{\ln2}+o_{\alpha,I}(1)\right)\ln B\,\ln\ln B\right].       \tag{1}
```
The lower limit in the prime variable is taken for each fixed $`B`$. In particular, using Lehmer's degree-ten Salem number $`\tau`$, every interval meeting $`(\log_2\tau,1)`$ satisfies (1) unconditionally. This includes $`p^{1/3}<|S_n(x)|<p^{1/2}`$.

## Interpolating between native support sizes

Write $`K=\mathbb Q(\alpha)`$, $`d=[K:\mathbb Q]`$, $`P`$ for the minimal polynomial, and $`H=\ln M(\alpha)`$. Concatenation gives $`a_{j+l}\le a_ja_l`$, so the limit exists. At each embedding the absolute values of the length-$`j`$ sums are at most $`j\max(1,|\alpha'|^{j-1})`$. Counting the points of the fixed lattice $`\mathbb Z[\alpha]`$ in this product of intervals and disks gives $`a_j\ll_\alpha (j+1)^d e^{jH}`$, by adjoining a bounded fundamental cell. Thus $`\sigma\le H/\ln2`$. For $`\tau`$, the binary sums on the positive real axis have gaps at most one. At step $`j+1`$ the translated set starts at $`\tau^j`$, at most one past the former endpoint $`(\tau^j-1)/(\tau-1)`$, since $`1<\tau<2`$. The span therefore gives $`a_j\ge\tau^j`$. The lattice bound with $`H=\ln\tau`$ gives $`\sigma=\log_2\tau=0.23423\ldots`$. [Lehmer's Salem polynomial and the real subset sums](the-total-width-of-signed-tests-covering-many-slow-power-preimages.md#exact-cost-of-covering-the-family)

Choose a homomorphism from the units of $`K`$ to $`\mathbb Z`$ taking a nonzero value $`v`$ on $`\alpha`$, using Dirichlet's unit theorem. For $`(k,v)=1`$ and $`\beta^k=\alpha`$, the relative degree $`h=[K(\beta):K]`$ satisfies $`k\mid hv`$ by applying the homomorphism to $`N_{K(\beta)/K}(\beta)^k=\alpha^h`$. Since $`h\le k`$ we have $`h=k`$. Thus $`P(T^k)`$ is irreducible, and the powers of $`\beta`$ in different residue classes modulo $`k`$ contribute independently over $`K`$. For $`1\le k\le n`$, $`l=\lfloor n/k\rfloor`$, $`r=n-kl`$, the exact native support size is
```math
 V(n,k)=a_l^{\,k-r}a_{l+1}^{\,r},\qquad
 \frac{\ln V(n,k)}{n\ln2}=\psi(k/n).                                           \tag{2}
```
Here $`\psi(\theta)=\theta[(1-u)\ln a_l+u\ln a_{l+1}]/\ln2`$, where $`l=\lfloor1/\theta\rfloor`$ and $`u=1/\theta-l`$. The function is continuous and piecewise linear on $`(0,1]`$, Lipschitz on every compact subinterval there, and has endpoint values $`\psi(0)=\sigma`$ by continuous extension and $`\psi(1)=1`$. For $`b>\sigma`$, the intermediate value theorem gives a fixed interval $`[c_1,c_2]\subset(0,1)`$ of positive length with image compactly inside $`I`$. [Independence of the residue classes](the-total-width-of-signed-tests-covering-many-slow-power-preimages.md#simultaneous-native-equality-for-every-signed-word)

## How many distinct values survive reduction

Fix $`\delta>0`$ and a dyad $`X<p\le2X`$. There are at most two possible word lengths $`n`$. For each $`(n,k)`$ with $`(k,v)=1`$, $`1\le k\le n`$, and $`V=V(n,k)\le X^{1-\delta}`$, choose one binary polynomial representative per distinct native value at $`\beta`$. If representatives of two different values merge at any root of $`P(T^k)`$ modulo $`p`$, then $`p`$ divides the nonzero integer norm of their difference at $`\beta`$. The log of its absolute value is at most $`dk\ln(2n)+nH`$ by the coefficient bound and $`M(P(T^k))=M(P)`$. Thus each pair can merge at primes in the dyad at most $`O_\alpha(\ln(2n))`$ times, counting a prime once even if it has several roots.

Let $`D_{n,k}(p)`$ be the number of unordered pairs that merge at some root modulo $`p`$. Summing over the dyad gives $`\sum_p D_{n,k}(p)/V\ll_\alpha V\ln(2n)`$. Markov's inequality followed by summation over $`(n,k)`$ deletes at most $`O_\alpha(X^{1-\delta/2}(\ln X)^2)`$ primes before the inequality $`D_{n,k}(p)\le X^{-\delta/2}V`$ holds simultaneously. A fiber of size $`j`$ loses $`j-1\le\binom j2`$ values during reduction. Every native equality persists at every root. Hence at every retained prime and every root $`x`$ of every polynomial in this range,
```math
             (1-X^{-\delta/2})V(n,k)\le |S_n(x)|\le V(n,k).                  \tag{3}
```
The normalization by $`V`$ in the prime count makes (3) applicable to every fixed exponent strictly below one. For the labels in $`[c_1n,c_2n]`$, the compact inclusion in $`I`$ gives a suitable fixed $`\delta`$. Since $`n\ln2=Q+O(1)`$, (2) and (3) put every corresponding root inside the requested interval.

## Multiplying the number of field elements at one prime

Fix a squarefree positive integer $`M`$ coprime to $`v`$. In $`L=\mathbb Q(\mu_M,\alpha^{1/M})`$ one has $`[L:\mathbb Q]\le dM\varphi(M)`$. The primes with at least one degree-one prime of $`L`$ have density at least $`1/[L:\mathbb Q]`$ on every sufficiently large dyad in the limit. Indeed, in the normal closure the union of conjugates of a point stabilizer has at least the size of one stabilizer. Apply Chebotarev's theorem to this union, omitting the finitely many ramified primes. Each retained prime has $`M\mid p-1`$ and a root $`y`$ of $`P`$ which is an $`M`$-th power.

We can also require that $`y`$ have order greater than $`\sqrt p`$. The primes having any reduction of $`\alpha`$ with order at most $`\sqrt X/\ln^2X`$ divide the product of the norms of $`\alpha^j-1`$ up to that cutoff, whose log is $`O_\alpha(X/\ln^4X)`$. For the remaining orders up to $`\sqrt{2X}`$ use Ford's estimate on divisors of shifted primes. Together the two deletions cost $`o(X/\ln X)`$ primes. [Fixed-source order estimate and Ford's divisor interval](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

For each divisor $`t\mid M`$ take the labels $`k=tu\in[c_1n,c_2n]`$ with $`(u,(p-1)v)=1`$. Such $`k`$ are coprime to $`v`$ and $`\gcd(k,p-1)=t`$. There are exactly $`t`$ solutions of $`x^k=y`$ in $`\mathbb F_p^\times`$, by cyclicity and the $`M`$-th power condition. Every solution has order at least the order of $`y`$. Distinct labels have disjoint solution sets, because a common solution would have order dividing their nonzero difference of size at most $`n`$.

Here is a uniform lower count for the labels. Fix $`Y=\lceil C_{\alpha,I}(2M)^4\rceil`$, large enough to contain every prime divisor of $`v`$. Removing multiples of primes up to $`Y`$ leaves $`c_Y(c_2-c_1)n/t+O_Y(1)`$ choices of $`u`$ by periodicity, where $`c_Y=\prod_{\ell\le Y}(1-1/\ell)\gg 1/\ln(2Y)`$ and the product is over primes. Larger prime divisors of $`p-1`$ eliminate at most $`(c_2n/t)R_p`$ choices by counting in the whole prefix from one, with
```math
 R_p=\sum_{\substack{Y<\ell\le n\\ \ell\mid p-1,\ \ell\ \mathrm{prime}}}\frac1\ell.
```
The mean of $`R_p`$ over dyadic primes is $`O(1/Y)`$ by Brun–Titchmarsh for moduli $`\ell\ll\ln X`$ and summation of $`1/(\ell(\ell-1))`$. Markov's inequality shows the proportion with $`R_p>c_Y(c_2-c_1)/(4c_2)`$ is $`O_{\alpha,I}(1/(Yc_Y))`$. Choosing the fixed constant in $`Y`$ sufficiently large makes this less than $`1/(4dM^2)`$. For fixed $`M`$ and sufficiently large $`X`$, (3) and the other exclusions leave a proportion at least $`1/(2dM^2)`$ of the dyadic primes. At each of them each divisor contributes $`\gg_{\alpha,I} c_Y n`$ distinct elements after multiplying its label count by $`t`$. [Brun–Titchmarsh inequality, Lemma 2.6](https://www.numdam.org/item/10.5802/jtnb.1024.pdf#page=6)

Write $`d(M)`$ for the number of divisors. We obtain $`N_I(p)\gg_{\alpha,I}d(M)Q/\ln(2M)`$ on this proportion. Take $`M`$ to be the product of the first $`j`$ primes coprime to $`v`$. Then $`d(M)=2^j`$, while $`\ln M=(1+o(1))j\ln j`$ by the prime number theorem. For the least $`j`$ making the lower bound exceed $`BQ`$, one has $`j=(1/\ln2+o(1))\ln B`$. Substitution in $`1/(2dM^2)`$ proves (1).

## Simultaneous coverage of shorter intervals

Fix a compact interval $`[a_0,b_0]\subset(\sigma,1)`$ with positive length. There are positive constants depending on $`\alpha,a_0,b_0`$ such that on a positive proportion of primes in every sufficiently large dyad, **every** interval $`J\subset[a_0,b_0]`$ of length $`\Delta\ge C_{\alpha,a_0,b_0}\ln\ln(3Q)/Q`$ satisfies $`N_J(p)\gg_{\alpha,a_0,b_0}\Delta Q`$.

For this assertion take $`M=t=1`$ and a fixed $`Y`$ as above, increasing it so the condition $`R_p\le c_Y/4`$ retains the required prime proportion. The dyadic mean of the number of prime divisors $`\ell\le n`$ of $`p-1`$ is $`O(\ln\ln(3Q))`$ by Brun–Titchmarsh and Mertens' estimate. Markov's inequality retains a positive proportion of high-order source primes with this number at most $`C_\alpha\ln\ln(3Q)`$ and the stated bound on $`R_p`$. In every interval of $`L_0`$ consecutive integers within $`[1,n]`$, periodicity gives $`c_Y L_0+O_Y(1)`$ candidates surviving the small primes. Removing larger prime divisors costs at most $`L_0 R_p+C_\alpha\ln\ln(3Q)`$. Thus every such interval of length at least a sufficiently large constant times $`\ln\ln(3Q)`$ contains $`\gg_\alpha L_0`$ coprime labels.

Choose $`\theta_0>0`$ with $`\psi(\theta_0)<a_0`$. On $`[\theta_0,1]`$ let $`L_1`$ be a positive Lipschitz constant for $`\psi`$. The midpoint of every $`J`$ has a preimage there by continuity. The middle half of $`J`$ therefore has a preimage containing an interval of length $`\gg_{\alpha,a_0,b_0}\Delta`$, by the Lipschitz bound, including at the ends of the compact domain. Every label in this preimage obeys the cap in (3) with fixed slack because $`b_0<1`$. Its observed exponent differs from $`\psi(k/n)`$ by $`O(1/Q)`$. The preceding coprime count, applied in this interval scaled by $`n`$, now proves the assertion simultaneously for every $`J`$.

## An interval for the punctured scattering trace

The same multiplicity estimate (1) holds when $`N_I(p)`$ counts high-order multipliers for which the absolute value of the signed annular moment of their punctured affine walk lies strictly between $`p^{-b}`$ and $`p^{-a}`$. In this assertion the threshold for $`b`$ is the native collision exponent $`\sigma_2\le\sigma`$ defined below. In particular the example using $`\tau`$ supplies many distinct multipliers for this observable as well.

Take the Markov matrix $`D`$ of $`z\mapsto xz+\epsilon-\epsilon'`$ for two independent fair bits and delete its row and column at zero to get $`K_x`$. If $`\rho_x`$ is its Perron root, remove one copy of that root and define
```math
 A_n(x)=\sum_{\substack{\lambda\in\mathrm{Spec}(K_x)\setminus\{\rho_x\}\\ |\lambda|>1/2}}\lambda^n ,
```
with algebraic multiplicities. Write $`u_j(z)`$ for the probability that two independent length-$`j`$ binary words agree at $`z`$. In particular $`u_n(x)=D^n(0,0)`$. The trace defect $`\mathrm{Tr}(D^n)-\mathrm{Tr}(K_x^n)`$ is between $`u_n(x)`$ and $`nu_n(x)`$ by cyclically marking a visit to zero on a closed path. The annular trace estimate bounds its difference from $`-A_n(x)`$ by $`p^{-1+o(1)}`$, uniformly at these high orders. Thus anywhere the collision exponent stays in a compact subinterval of $`(0,1)`$, the normalized logarithms $`-\ln|A_n(x)|/Q`$ and $`-\ln u_n(x)/Q`$ differ by $`o(1)`$. [Trace defect and the discarded resonances, equations (2)–(3)](which-annulus-of-punctured-resonances-determines-binary-collision-entropy.md#a-finite-bound-for-the-discarded-spectrum)

Let $`h_j=-\ln u_j(\alpha)`$ and $`\sigma_2=\lim_j h_j/(j\ln2)`$. Matching two blocks separately suffices to match the full word, so $`h_j`$ is subadditive. Cauchy–Schwarz gives $`h_j\le\ln a_j`$. At a native $`k`$-th root the exact collision exponent is $`(k-r)h_l+rh_{l+1}`$ by independent residue classes. Hence (2) gives another continuous interpolant, now with endpoints $`\sigma_2`$ and one.

For two random words with different native values, a modular collision at any reducing root forces the same nonzero norm divisibility used in (3). For each $`(n,k)`$, averaging over the word pair gives
```math
 \sum_{X\lt p\le2X}\ \max_{P(x^k)=0}\big(u_n(x)-u_n(\beta)\big)
       \ll_\alpha \ln(2n),
```
where the maximum is taken over roots in the field and is assigned zero if there are none. Indeed each summand is at most the probability that the pair differs natively and collides at some root. Outside $`O_\alpha(X^{1-\delta/2}(\ln X)^2)`$ primes the excess is at most $`X^{-1+\delta/2}`$ simultaneously. Thus $`u_n(x)=(1+o(1))u_n(\beta)`$ whenever $`u_n(\beta)\ge X^{-1+\delta}`$. Choosing an interval of labels whose interpolated collision exponents are compactly inside $`I`$ now gives $`p^{-b}<|A_n(x)|<p^{-a}`$ at every one of their roots. The multiplicity argument applies unchanged and proves (1) for this trace observable. Its terms retain their complex phases. Dyatlov and Jin give annular resonance-counting upper bounds for open quantum baker maps with arithmetic Cantor trapped sets. Here the interval selects the amplitude of a signed moment, and the counted objects are the multipliers giving that amplitude. [Dyatlov and Jin, *Resonances for open quantum maps and a fractal uncertainty principle*](https://arxiv.org/abs/1608.02238)

Consequently the sparsity bound $`O(\ln p)`$ in any one such interval of trace amplitudes would also imply $`H\ge b\ln2`$ for every nontorsion unit. Conversely under Lehmer there is an empty interval of trace exponents on density-one primes. To see this last implication, let $`s`$ be the maximum number of positions with distinct binary subset sums. Lexicographically least representatives of the endpoints have VC dimension at most $`s`$, since every pattern on a shattered set must itself be a least representative among words on those positions. Sauer–Shelah gives $`|S_n(x)|\le\sum_{i\le s}\binom ni`$. Exponential support therefore forces $`s\gg n`$. Conditioning on the other bits bounds every atom by $`2^{-s}`$, hence $`u_n(x)\le2^{-s}`$. The trace defect and its error then give $`|A_n(x)|\le p^{-\eta'}`$ for some fixed $`\eta'>0`$ under the density-one support bound. [Subset-sum rank bound](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

The same selected multipliers work simultaneously for angular measurements of the delayed scattering response. Define $`H_n(w)=\mathrm{Tr}[D^n(I-wD)^{-1}]-\mathrm{Tr}[K_x^n(I-wK_x)^{-1}]`$ and remove the stationary and Perron terms by putting $`H_n^\circ(w)=H_n(w)-(1-w)^{-1}+\rho_x^n/(1-\rho_x w)`$. For an angular aperture $`U`$ of relative measure $`m>0`$, set
```math
 I_n(U)=\frac1m\int_U |H_n^\circ(e^{-i\theta})|^2\,\frac{d\theta}{2\pi}.
```
The boundary trace formula gives $`-\tfrac12\ln(p^{-2}+I_n(U))=-\ln u_n(x)+O(\ln(2n)/m)`$ uniformly in the location of $`U`$. Fix any aperture lower bound $`m_p`$ satisfying $`m_p Q/\ln(2n)\to\infty`$. On our selected multipliers the normalized error tends to zero uniformly for all $`m\ge m_p`$. Since the chosen collision exponents have fixed slack at both ends of $`(a,b)`$ and $`b<1`$, this proves $`p^{-2b}<I_n(U)<p^{-2a}`$ for every such aperture on the same multipliers. The boundary formula takes the Abel limit after subtracting the two indicated terms. [Angular scattering intensity at the physical boundary, equation (6)](the-delayed-scattering-intensity-in-an-angular-window.md#removing-the-abel-regulator-at-the-physical-boundary)

## Consequences for the original conjecture

If $`N_{(a,b)}(p)=O(\ln p)`$ on density-one primes, then the multiplicity theorem forces $`\sigma\ge b`$ for every nontorsion unit. The lattice bound gives $`H\ge b\ln2`$. An algebraic number of multiplicative Mahler measure strictly between one and two is a unit, since both the leading and constant coefficients of the primitive minimal polynomial have modulus bounded by the measure. Conversely, under Lehmer's conjecture the finite-field theorem of Breuillard and Varjú gives some $`\eta>0`$ such that on density-one primes every multiplier of order greater than $`\sqrt p`$ satisfies $`|S_n(x)|>p^\eta`$. Their notation counts degree through $`\lfloor\log_2p\rfloor=n-1`$ and their order threshold is eventually below $`\sqrt p`$. Any interval strictly below $`\eta`$ proves the converse. [Breuillard and Varjú, Theorem 4 and the definition of bad primes](https://arxiv.org/pdf/1810.13363#page=3)

There is also a criterion allowing exceptional counts of unbounded size. Put $`Z_p=N_I(p)/\ln p`$ and fix $`c>2/\ln2`$. A bounded lower limit of the dyadic means of
```math
                 \exp\!\big(c\ln(2+Z_p)\ln\ln(3+Z_p)\big)                    \tag{4}
```
on a density-one prime set for a single $`I=(a,b)`$ likewise implies $`H\ge b\ln2`$ for every nontorsion unit. Indeed, a source with $`\sigma<b`$ gives the lower bound (1) for each fixed $`B`$, also after removing a density-zero subset of primes. On that event the integrand exceeds its value at $`B`$. Multiplying by (1) and letting $`B`$ tend to infinity forces the dyadic means to tend to infinity. Under Lehmer some interval has $`Z_p=0`$ throughout a density-one set.

The open step is to bound the number of high-order multipliers in any one interval below $`\log_2\tau`$ on density-one primes. The unconditional count above $`\log_2\tau`$ shows why that upper bound must use the location of the interval.
