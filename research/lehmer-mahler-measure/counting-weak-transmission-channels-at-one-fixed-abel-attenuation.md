# Counting weak transmission channels at one fixed Abel attenuation

Fix $`a=128/129`$ and $`r=1/a`$. For an odd prime $`p`$, let $`x`$ have order $`q>\sqrt p`$, put $`Q=\ln p`$ and $`n=\lceil\log_2p\rceil`$, and write $`u_n`$ for the probability that two independent fair binary subset sums on the first $`n`$ powers of $`x`$ agree. Let $`D`$ be the column transition matrix of $`v\mapsto xv+B-B'`$ for two independent fair bits, and delete state zero to form $`K`$. Complete $`D`$ to its Julia unitary, with the nonzero physical states internal and the physical zero state and all loss ports external. Write $`S(z)`$ for the resulting $`(p+1)\times(p+1)`$ scattering matrix. At the single real attenuation $`a`$, let $`N_p`$ count the eigenvalues of $`S(a)^*S(a)`$ at most $`p^{-2}`$, with multiplicity. [Physical port convention](the-total-physical-scattering-phase-determines-the-binary-collision-count.md)

**Lehmer's conjecture is equivalent to the existence of $`\epsilon>0`$ such that $`N_p\le p^{1-\epsilon}`$ for every sufficiently large prime and every such multiplier.** Unconditionally, if $`b`$ is the maximum number of dissociated powers among the first $`n`$, then
```math
 \begin{aligned}
 N_p&\le 2+2np\,e^{-b/144}
    \\&\le 2+2np\exp\!\left[-c n
                     \left(\frac{\ln\ln n}{\ln n}\right)^3\right]
 \end{aligned}
                                                                         \tag{1}
```
for all sufficiently large primes. Conversely, whenever $`E=-\ln u_n=o(Q)`$, there are $`p^{1-o(1)}`$ transmission eigenvalues below $`p^{-A}`$ for **every** prescribed $`A>0`$ on that same sequence of marks. The remaining open step in (1) is a fixed power saving. [Original-width collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md) · [Unconditional dissociation rank](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## The passive scattering matrix and the exterior resolvent

Write the block rows of the unitary as $`(K,C)`$ and $`(B_0,A_0)`$, giving $`S(z)=A_0+zB_0(I-zK)^{-1}C`$. Its transfer identity, initially on the unit disk and then by rational continuation, is
```math
 I-S(w)^*S(z)
   =(1-\bar w z)C^*(I-\bar wK^*)^{-1}(I-zK)^{-1}C .
```
At $`z=r`$ the inverse $`R=(I-rK)^{-1}`$ exists even without an order restriction. The integer matrix $`4K`$ cannot have a rational noninteger eigenvalue $`4/r=512/129`$. Setting $`w=a`$ proves $`S(r)^{-1}=S(a)^*`$. Moreover $`CC^*=I-KK^*`$ and $`r RK=R-I`$ give
```math
 I+(r^2-1)RCC^*R^*
   =r^{-2}[I+(r^2-1)R][I+(r^2-1)R]^*.                                 \tag{2}
```
The singular values of $`S(r)`$ are precisely those of $`[I+(r^2-1)R]/r`$, augmented by two ones. Indeed the transfer identity compares the nonzero spectra of $`C^*R^*RC`$ and $`RCC^*R^*`$. Equivalently $`S(a)`$ has the singular values of $`(aI-K)(I-aK)^{-1}`$ and two ones. In particular a large exterior resolvent singular value gives a small physical transmission singular value, with constants depending only on $`r`$.

## A bound from the original binary list

On Fourier basis vectors write $`D^je_h=F_j(h)M^je_h`$, with $`M`$ the permutation induced by noiseless multiplication. In the column convention $`M e_h=e_{h/x}`$ and $`F_j(h)=\prod_{i=1}^j\cos^2(\pi h x^{-i}/p)`$. The mean of $`F_j`$ over the field is $`u_j`$. Delete the outgoing Fourier edge at each start in $`B=\{h:r^nF_n(h)>1/2\}`$ and denote the resulting weighted shift by $`D'`$. A surviving length-$`n`$ path has norm at most $`r^{-n}/2`$, since its start was retained. The finite geometric sum gives
```math
 \|(I-rD')^{-1}\|\le 2\sum_{j=0}^{n-1}r^j\le 2nr^n .
```
In the original physical space $`K\oplus0`$ differs from $`D`$ in rank at most two. Therefore the two full inverses $`(I-r(K\oplus0))^{-1}`$ and $`(I-rD')^{-1}`$ differ in rank at most $`|B|+2`$. By restricting to the kernel of their difference, at most $`|B|+2`$ singular values of $`R`$ exceed $`2nr^n`$. Equation (2) then puts all but at most $`|B|+2`$ singular values of $`S(r)`$ below $`p`$, since $`nr^n=p^{\log_2 r+o(1)}`$ and $`\log_2 r<1`$. This bounds $`N_p`$.

Here $`r^{-n}>(3/4)^n`$. The translated Riesz-product bound at threshold $`(3/4)^n/2`$ gives $`|B|\le2np e^{-b/144}`$; reversing and scaling the original list preserves its dissociation rank. In brief, a bad frequency has cosine sum exceeding $`n/3`$. Some translate of a dissociated index set of size $`b`$, intersected with the window, then has cosine sum greater than $`b/6`$. Its Riesz product with coefficient $`1/12`$ has mean one and exceeds $`e^{b/144}`$ on that event. Fewer than $`2n`$ translates suffice. If $`u_n\le p^{-\delta}`$, the binary support has size at least $`p^\delta`$. The Sauer–Shelah bound on the support gives $`b\ge c_\delta n`$. This proves the fixed power saving whenever the original endpoint has one. [Riesz-product and Sauer–Shelah estimates](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

A fixed saving already holds for almost every multiplier at each prime. Summing the collision probabilities over all $`x\ne0`$ costs at most $`(p-1)2^{-n}+n-1\le n+1`$: identical words contribute the first term, and each nonidentical word difference has at most $`n-1`$ roots. At most $`(n+1)\sqrt p`$ multipliers have $`u_n>p^{-1/2}`$. At every other high-order mark, the binary support has at least $`\sqrt p`$ elements and $`b\ge n/10`$ eventually, since the binary entropy in bits of $`1/10`$ is below $`1/2`$. Equation (1) gives $`N_p\le p^{1-1/1100}`$ for sufficiently large $`p`$.

## Many channels on every slow sequence

The odd physical subspace under $`v\mapsto-v`$ vanishes at zero, so $`K`$ acts there exactly as $`D`$. It has an orthonormal Fourier basis indexed by pairs $`\{h,-h\}`$, $`h\ne0`$. Multiplication is a signed permutation around cycles of length $`q'=q/\gcd(q,2)`$. On the odd subspace $`M^{q'}=\sigma I`$, with $`\sigma=1`$ when $`q`$ is odd and $`\sigma=-1`$ otherwise.

Suppose $`E=o(Q)`$ and put $`k=\lfloor\sqrt{Q/E}\rfloor`$, $`j=kn`$. One has $`E\ge\ln2`$ by conditioning on one bit, so $`j=O(Q^{3/2})`$. Independent returns on $`k`$ successive original blocks give $`u_j\ge e^{-kE}=p^{-o(1)}`$ and $`r^j u_j=p^{\omega(1)}`$, meaning faster than any fixed power. At least $`c p u_j`$ nonzero signed pairs have $`F_j(h)\ge u_j/2`$, since the full mean is $`u_j`$, every value is at most one, and $`p u_j\to\infty`$. Choose
```math
 T=\max\{2j+2,\lceil 32/u_j\rceil\}=p^{o(1)}.
```
Eventually $`2T+1<q'`$. For $`1\le i\le T`$ the characters with frequencies $`x^{-i}`$ are distinct up to sign, so the field mean of $`|\sum_{i=1}^T\cos(2\pi h x^{-i}/p)|^2`$ is $`T/2`$. Also
```math
 F_T(h)\le\exp\!\left[-\frac12
                \left(T-\sum_{i=1}^T\cos(2\pi h x^{-i}/p)\right)\right].
```
Thus $`r^TF_T>1`$ costs at most $`p/[2(1-2\ln r)^2 T]`$ field starts. With the displayed choice of $`T`$ a constant fraction of the selected pairs remains. In their signed permutation cycles greedily retain disjoint intervals of $`T+1`$ sites starting at such pairs. One selection rules out at most $`2T+1`$ possible starting positions. This gives at least $`c' p u_j/T=p^{1-o(1)}`$ intervals.

For an odd basis vector on each selected start form $`v_h=\sum_{i=0}^{T-1}(rK)^i e_h`$. Its norm is at least $`r^j u_j/2`$ by the orthogonal $`j`$th component, while $`\|(I-rK)v_h\|=\|e_h-(rK)^T e_h\|\le\sqrt2`$. Both the packets and their residuals are disjoint across the selected intervals. Hence on the span of the residuals $`R`$ expands every vector by a factor at least $`r^j u_j/(2\sqrt2)`$. The triangle inequality in (2), followed by inversion of $`S(r)`$, proves the asserted $`p^{1-o(1)}`$ count at every fixed depth. Applying the original all-prime collision equivalence proves the opening assertion.

This count also gives a literal positive Abel measurement. Write $`A=S(a)^*S(a)`$ and $`\beta=p^4/(1+p^4)`$. Passivity gives $`0\preceq A\preceq I`$, so
```math
 (1-\beta)\sum_{m=0}^{\infty}\beta^m
       \mathrm{Tr}\big[(I-A)^m\big]
       =\mathrm{Tr}\,(I+p^4 A)^{-1}.                                   \tag{3}
```
The right side is at most $`N_p+(p+1)p^{-2}`$. Each transmission eigenvalue at most $`p^{-4}`$ contributes at least $`1/2`$. Thus a fixed power saving over $`p`$ for (3) is equivalent to Lehmer on precisely the unfiltered class of primes and multipliers above.

## The least transmitted amplitude after a growing prefix test

There is a stronger least-channel test on the following specified family. Keep $`x`$ when the support of binary sums on its first $`L=\lfloor\sqrt Q\rfloor`$ sites has at most $`e^{L/2}`$ elements. Lehmer is equivalent to the existence of a density-one set of primes and a finite constant $`B`$ for which, at every sufficiently large retained mark of order $`q>\sqrt p`$, the smallest singular value of $`S(a)`$ is at least $`p^{-B}`$.

Under Lehmer the common growing-prefix theorem gives each such retained mark an integer $`T\asymp Q`$ with $`\|D_0^T\|\le e^{-T/64}`$ on one density-one prime set. Here $`D_0`$ denotes the nonconstant Fourier block; the comparison constants for $`T`$ may depend on the Mahler gap. Since $`r<e^{1/64}`$, the $`T`$-block expansion gives $`\|(I-rD_0)^{-1}\|\le O(T r^T)=p^{O(1)}`$. The full inverse $`R_D`$ adds the stationary scalar $`(1-r)^{-1}`$. Its diagonal entry at zero is
```math
 U(r)=-\frac1{p(r-1)}+\sum_{i\ge0}r^i(u_i-1/p)>\tfrac12
```
for large $`p`$, by positivity and the term $`i=0`$. Here the centered series converges at every admissible mark because all full Fourier cycles have geometric mean at most $`e^{-1/20}`$. The Schur complement gives $`\|R\|\le\|R_D\|+2\|R_D\|^2`$. Equation (2) now gives the polynomial least-channel bound. Conversely, if Lehmer fails, each fixed unit of sufficiently small positive measure has retained reductions at a positive proportion of primes on every sufficiently large dyad, with order above $`\sqrt p`$. Its native support at length $`n`$ has logarithm at most $`n\ln M+O_\alpha(\ln(2n))`$. Choose units of measure tending to one, then choose their primes successively large in the prescribed density-one set. This produces a slow retained sequence to which the preceding lower count applies. [Common prime set and retained prefixes](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes) · [Full-cycle geometric mean and centered resolvent](one-forward-scattering-matrix-recovers-the-binary-collision-count.md#an-elementary-bound-on-returns-one-orbit-later)

There is also an explicit all-prime inequality for the least channel $`s`$. For $`1\le j<q'`$, summing the odd-sector resolvent around its cycles and testing the trace against $`M^{-j}`$ gives
```math
 \|R\|\ge
 \frac{r^j(pu_j-1)}{(p-1)(1+\gamma)},\qquad
 \gamma=(r e^{-1/20})^{q'} .
```
Indeed the full odd matched trace is a sum of the nonnegative $`r^jF_j(h)`$ over pairs with factors $`(1-\sigma r^{q'}\Gamma')^{-1}`$, where $`\Gamma'`$ is the product of the $`q'`$ cycle weights. If $`q`$ is even the weights on the second half of the full cycle repeat those on the first, so $`\Gamma'\le e^{-q'/20}`$ in either case. Divide by the odd dimension $`(p-1)/2`$. Using (2), for every $`k\ge1`$ with $`kn<q'`$ this yields
```math
 u_n^k\le \frac1p+
   \frac{(1+\gamma)r^{-kn}}{r^2-1}
      \left(\frac r{s}+1\right).                                       \tag{4}
```
For example $`s\ge p^{-B}`$ forces $`-\ln u_n\ge(Q-O(1))/k`$ with $`k=\lceil(B+1)Q/(n\ln r)\rceil`$. Choosing instead $`k=\lfloor(Q-\sqrt Q)/E\rfloor`$ on any slow sequence gives $`\ln(1/s)/Q\ge(1-o(1))(\ln r/(E/n)-1)`$. These estimates quantify how a bound on physical transmission controls the original finite-group collision.
