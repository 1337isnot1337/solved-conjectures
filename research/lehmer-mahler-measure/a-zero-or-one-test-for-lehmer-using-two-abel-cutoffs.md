# A zero-or-one test for Lehmer using two Abel cutoffs

For an odd prime $`p`$, write $`Q=\ln p`$, $`L=\lfloor\sqrt Q\rfloor`$ and $`S_L(x)=\{\sum_{j<L}b_jx^j:b_j\in\{0,1\}\}`$, with $`0\le j<L`$ in the sum. Keep the nonzero multipliers $`x`$ of order greater than $`\sqrt p`$ for which $`|S_L(x)|\le e^{L/2}`$. On the additive group of the field, $`D`$ is the transition matrix for $`v\mapsto xv+B-B'`$, with independent fair bits. Let $`K`$ be its principal submatrix on the nonzero states and let $`A=0\oplus K`$. For real $`z`$ put $`S_C=(zI-C)^*(zI-C)`$ and $`\mathcal T(t,z)=\mathop{\mathrm{Tr}}e^{-tS_D}-\mathop{\mathrm{Tr}}e^{-tS_A}`$.

Use the finite rational number
```math
 R_p(x,z)=
 \frac{\det(S_A+p^{-2}I)\det(S_D+p^{-1}I)}
      {\det(S_D+p^{-2}I)\det(S_A+p^{-1}I)},\qquad
 U_p(x,z)=\frac{\ln R_p(x,z)}{\ln p}.
```
Here $`R_p`$ is rational for rational $`z`$. It is positive and at most $`p`$. Lehmer's conjecture is equivalent to the following assertion. There exist $`0<\delta<1/4`$ and a density-one set of primes such that, at every sufficiently large retained prime, all the kept $`x`$ and all the dyadic probes
```math
           z=1-2^{-j},\qquad Q^{-1}\le 2^{-j}\le\delta,\qquad j\in\mathbb N,
```
satisfy $`R_p(x,z)^2\le p`$. This uses $`O(\ln\ln p)`$ real probes and two fixed regularization scales. In fact the alternatives have limiting exponents zero and one. Under Lehmer one can choose $`\delta`$ and the prime set so that $`U_p\to0`$ uniformly at these probes. If Lehmer fails, the limsup of the maximum of $`U_p`$ over the kept multipliers and probes is one for every such $`\delta`$ and every density-one prime set. Include zero when taking a maximum over an empty collection.

## Why the exponent is at most one

The determinant identity for the positive definite matrices gives the exact Abel integral
```math
 U_p(x,z)=\frac{1}{Q}\int_0^\infty
       (e^{-t/p^2}-e^{-t/p})\,\mathcal T(t,z)\,\frac{dt}{t}.
```
The kernel multiplying $`\mathcal T`$ is a probability measure on positive times, by Frullani's formula. Write singular values in descending order. The matrix $`zI-K`$ is a principal submatrix of $`zI-D`$, so its $`j`$th singular value is at most the $`j`$th of the full matrix and at least the $`(j+2)`$nd whenever that value exists. This follows by restricting the domain and projecting the range, each with codimension one. Since $`s\mapsto e^{-ts^2}`$ is decreasing and takes values in $`[0,1]`$, the heat trace of the full matrix minus that of the submatrix lies in $`[-1,1]`$. Subtracting the remaining scalar $`e^{-t z^2}`$ gives $`-2\le\mathcal T(t,z)\le1`$. In particular $`U_p\le1`$ for every $`p,x,z`$. Replacing the two-exponential weight by the indicator of $`p<t<p^2`$ costs $`O(1/Q)`$ uniformly. For each endpoint $`V`$, the integral of $`|e^{-t/V}-\mathbf1_{t<V}|`$ against $`dt/t`$ is an absolute constant by scaling.

## A Mahler gap makes both heat traces small on this time interval

Under Lehmer all the lifted units from the prefix test have $`H=\ln M\ge h_*>0`$. On the common density-one prime set of the growing-prefix estimate there is a block length $`T\le C Q/h_*`$, for an absolute $`C`$, with $`\|D^T\|\le e^{-s_0T}`$ on the orthogonal complement of constants, where $`s_0=1/64`$. These norms are in the uniform Euclidean inner product. In Fourier coordinates the powers of $`D`$ on this complement are weighted permutations with nonnegative coefficients. [Uniform contraction at the eligible multipliers](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes)

Choose $`\delta>0`$ so small that $`-\ln(1-\delta)<s_0/2`$ and $`C[-\ln(1-\delta)]/h_*<1/20`$. For every real $`Q^{-1}\le 1-z\le\delta`$, the inverse $`G=(zI-D)^{-1}`$ on the nonconstant space is the sum of its convergent series in $`D/z`$. The operator norm is bounded by the first block norm $`Tz^{-T}`$ times $`(1-e^{-s_0T}z^{-T})^{-1}`$, since $`D`$ is a contraction. On constants the norm is $`(1-z)^{-1}\le Q`$. Thus the full inverse satisfies $`\|G\|\le p^{1/10}`$ for all sufficiently large retained primes, uniformly in $`x,z`$.

At the physical zero state $`e`$, each Fourier coordinate of the unit vector $`e`$ is $`p^{-1/2}`$. Every nonconstant term of its real resolvent series contributes a nonnegative scalar. Keeping the initial term and the exact constant mode gives
```math
       h=\langle e,Ge\rangle\ge (p-1)/(pz)-1/[p(1-z)]>1/2.
```
Let $`P`$ denote orthogonal projection off $`e`$. On its range the inverse of $`zI-K`$ is $`PGP-PGe\,h^{-1}e^*GP`$, by block elimination. Its norm is at most $`p^{1/10}+2p^{1/5}`$. The additional scalar block of $`zI-A`$ has bounded inverse. Thus both full matrices have least singular value at least $`p^{-1/4}`$ eventually. On $`p\le t\le p^2`$ both heat traces are at most $`p\exp(-p^{1/2})`$. The uniform Abel comparison proves $`U_p\to0`$.

## A vanishing Mahler measure attains the upper exponent

Suppose Lehmer fails. Take any prescribed density-one prime set. The high-order reduction argument supplies a sequence within this set and the common prime sets for the profile theorem, with kept multipliers and lifted logarithmic measures $`H\to0`$. In detail, each fixed unit with sufficiently small $`H`$ passes every sufficiently long prefix by the native support bound. Its high-order reductions occupy a positive proportion of the primes in each sufficiently large dyadic interval. Choose successive dyads for successive units, increasing their lower endpoints as needed. [The quantified diagonal choice of primes](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#a-test-using-one-angular-sector)

Fix $`B>1`$. Choose a dyadic $`2^{-j}`$ in $`[BH,2BH]`$ at each prime. For large indices $`2^{-j}\le\delta`$, and $`2^{-j}\ge Q^{-1}`$ since $`H^{-1}\ll(\ln(2Q))^3`$ by the degree bound and Dobrowolski's theorem. On a subsequence $`a_p=2^{-j}/H\to a\in[B,2B]`$. The real-parameter profile gives weak convergence of $`\mathcal T(p^y,1-a_pH)\,dy`$ on bounded positive time intervals to
```math
               (1-1/a)\,\mathbf1_{0\lt y\lt 2a}\,dy .
```
The real proof applies along $`a_p\to a`$ because the positive packet lower bounds and singular-value upper estimates hold along these sequences. Equivalently here one needs only the two cutoffs with $`c=1/2,1`$, both strictly below $`a`$, so the positive boundary term alone gives the lower exponent at both cutoffs. The integral from $`y=1`$ to $`y=2`$ tends to $`1-1/a`$, since $`a>1`$. The Abel comparison gives the same limit for $`U_p`$. The limsup of the maximum is at least $`1-1/B`$ for every fixed $`B`$. Its unconditional upper bound is one. [Real proper-time law and its positive limit](the-intermediate-proper-time-profile-of-the-punctured-affine-walk.md)

The remaining finite-group estimate is a uniform power saving in $`R_p`$ at these real probes, for instance the displayed square-root bound. The pointwise interlacing bound $`R_p\le p`$ attains the threshold exponent one in the preceding alternative.
