# How short a cycle must be to exceed the Mahler rate

Let $`H`$ be a monic irreducible integer polynomial of degree $`d`$, with $`m=\log M(H)>0`$ and nonzero constant term. Put $`R_n=|\mathop{\mathrm{Res}}(H,X^n-1)|`$. It is the number of fixed points of the $`n`$th iterate of the companion torus endomorphism. On a cycle of length $`n`$, the number of words over any cyclic alphabet killed by $`H`$ is at most $`R_n`$. Indeed the integer matrix for $`H`$ applied to the cyclic shift has determinant of absolute value $`R_n`$. Over $`\mathbb Z/b\mathbb Z`$ the kernel has order the product of the gcds of its Smith invariants with $`b`$. This bound applies to every reflection section, primitive sector, and scalar recurrence contained in that kernel.

**Individual periods.** Fix $`\delta>0`$. For $`m>0`$ sufficiently small in terms of $`\delta`$, every period with $`\log R_n\ge\delta n`$ satisfies
```math
                       n\le C_\delta d\,m\log(e/m).
```
The bound holds even when taking the $`n`$th power reduces the degree. It applies to the full periodic-point group before choosing any tensor section.

**Frequency of exceptional periods.** For $`0<m\le1`$, $`\sqrt d\le N\le d^2`$, and every fixed $`\eta>0`$,
```math
 \frac1N \#\{N\le n<2N:\log R_n>n(m+\lambda)\}
 \ \ll_\eta\ \frac{d^{1+\eta}}{\lambda^2 N^2}\qquad(\lambda>0).
```
Among the primes in the same interval the exceptional fraction is $`O(d\log^3(2d)/(\lambda^2N^2))`$. In particular, on any hypothetical sequence with $`m\to0`$, for each fixed $`0<\epsilon<1/2`$ the upper bound $`\log R_n\le (1+o(1))nm`$ holds for all but a vanishing fraction in every dyadic interval with $`N\ge d^{1/2+\epsilon}`$, and also for relative density one among its primes. Both assertions concern a varying input polynomial. An upper bound alone leaves open periods below the cutoff and supplies no positive lower bound for $`m`$. [Scalar lower bounds at near-linear periods](a-superpolynomial-scalar-alphabet-at-a-near-linear-period.md).

## The value at one of a powered polynomial

Let $`P`$ be monic and separable of degree $`r`$, with algebraic integer conjugates as roots, and let $`h=\log M(P)/r`$. Put $`u=h+\log(2r)/r`$. For $`0<u\le1/2`$ we have
```math
                   \frac{\log|P(1)|}{r}\ll\sqrt{u\log(e/u)} .
```
We take $`P\in\mathbb Z[X]`$ and $`P(1)\ne0`$. Adjoin $`k`$ copies of one, $`1\le k\le r`$, to the $`r`$ roots in a confluent Vandermonde matrix on powers zero through $`D-1`$, where $`D=r+k`$. The new columns are the derivatives of orders $`j=0,\ldots,k-1`$, divided by $`j!`$ and evaluated at one. The determinant has absolute value $`|\mathop{\mathrm{disc}} P|^{1/2}|P(1)|^k\ge|P(1)|^k`$, by the Vandermonde identity with coincident arguments. A root column has norm at most $`\sqrt D\max(1,|z|)^{D-1}`$ and the $`j`$th derivative column has norm at most $`\sqrt D\binom{D-1}{j}`$. Thus
```math
 k\log |P(1)|\le (D-1)rh+\tfrac D2\log D
                          +\sum_{j=0}^{k-1}\log\binom{D-1}{j}.
```
The sum is at most $`k^2\log(eD/k)`$, by monotonicity of $`s\log(eD/s)`$ up to $`D`$. On dividing by $`kr`$ and writing $`v=k/r`$, the bound is $`O(u/v+v\log(2e/v))`$. Take $`k=\lceil r\sqrt{u/\log(e/u)}\rceil`$. The rounding changes $`v`$ by at most a constant factor since $`u\ge\log(2r)/r`$. This proves the estimate. Related bounds on the size of small-measure irreducible polynomials use the same determinant method. [Amoroso and Mignotte](https://iris.unito.it/retrieve/d319db0a-3c6d-4f6d-ab8e-9ab54916190b/inequa.pdf).

For a root $`\alpha`$ of $`H`$, use the minimal polynomial $`P`$ of $`\alpha^n`$. Its $`r`$ roots each occur $`d/r`$ times among the powered conjugates. Writing $`x=n/d`$, we have $`h=xm`$ and
```math
             \frac{\log R_n}{n}=\frac{\log |P(1)|}{rx},\qquad
             \frac{\log R_n}{n}\le m+\frac{\log 2}{x}.
```
The second inequality follows directly from $`|z^n-1|\le2\max(1,|z|)^n`$ at each original root. A rate of at least $`\delta`$ therefore forces $`x\le2\log(2)/\delta`$ when $`m<\delta/2`$. We can assume $`x\ge m`$, as smaller periods already satisfy the conclusion.

There is a lower bound on the degree $`r`$ simultaneous for all powers, including those that merge many conjugates. Partition the original conjugates by whether their quotient is a root of unity. The classes have common size $`t`$ by Galois transitivity. The product in a class represented by $`\beta`$ is $`\beta^t`$ times a root of unity. Products of different classes are distinct, since equality would make the original representatives differ by a root of unity. The products form all conjugates of one algebraic integer of degree $`d_0`$ and logarithmic Mahler measure exactly $`m`$, by equality of the absolute values in each class. Different classes remain different after taking any power, so $`r\ge d_0`$. [Measure-preserving reduction](one-binary-sequence-for-every-small-reciprocal-measure.md).

Dobrowolski's theorem applied to this representative gives $`m\gg1/\log^3(2d_0)`$. Hence $`d_0\to\infty`$ and $`d_0m^2/\log(2d_0)\to\infty`$ as $`m\to0`$. By monotonicity of $`\log(2r)/r`$ for $`r\ge2`$, it follows that $`\log(2r)/r=o(m^2)`$ uniformly for every period of the original input. Since $`x\ge m`$, we have $`u\le2xm`$ for all sufficiently small $`m`$. The square-root estimate and $`\log(e/(xm))\le2\log(e/m)`$ give
```math
            \delta x\ll\sqrt{xm\log(e/m)} .
```
Squaring gives the individual-period bound. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

## Counting the periods with a large excess

For each root $`\alpha_i`$ put $`w_i=\alpha_i/\max(1,|\alpha_i|)^2`$, and write $`s_j=\sum_i w_i^j`$. Reflection across the unit circle preserves the argument, and gives $`\log R_n-nm=\sum_i\log|1-w_i^n|`$. For $`0<\rho<1`$ the convergent logarithm series gives the identity
```math
       E(\rho)=\sum_{j\ge1}\frac{\rho^j}{j}|s_j|^2
                  =-\sum_{i,k}\log|1-\rho w_i\overline w_k|.
```
For distinct indices,
```math
 |1-w_i\overline w_k|\ge
 \frac{|\alpha_i-\alpha_k|}
      {\max(1,|\alpha_i|)\max(1,|\alpha_k|)} .
```
For two roots inside the disk this follows from $`|1-z\overline w|^2-|z-w|^2=(1-|z|^2)(1-|w|^2)`$. For two exterior roots apply it to their reflections. For roots on opposite sides it is equality, by direct substitution. Also $`|1-\rho v|\ge\rho|1-v|`$ for $`|v|\le1`$. Multiplying for all ordered pairs of distinct indices gives
```math
 E(\rho)\le 2(d-1)m-\log|\mathop{\mathrm{disc}}H|
          +d(d-1)\log(1/\rho)+d\log(1/(1-\rho)).
```
This includes the diagonal terms by $`|1-\rho|w_i|^2|\ge1-\rho`$. The discriminant is a nonzero integer, and $`\rho=\exp(-1/(4Nd))`$ now yields $`E(\rho)\ll d\log(2d)`$ for $`m\le1`$ and the indicated range of $`N`$.

Put $`\gamma=\exp(-1/d)`$ and $`L=\lceil 6d\log(2d)\rceil`$. The inequality with $`\gamma`$ in place of $`\rho`$ gives
```math
 \log R_n-nm\le 1-\mathop{\mathrm{Re}}\sum_{j=1}^{L}
                                \frac{\gamma^j s_{nj}}j+O(1).
```
The truncated tail is bounded absolutely by $`d\sum_{j>L}e^{-j/d}/j\ll1`$. For any subset $`B`$ of the integers in $`[N,2N)`$, put $`\nu=\max_{k\le2NL}\#\{n\in B:n\mid k\}`$, with the maximum over positive integers. By Cauchy–Schwarz, the square of the absolute value of the displayed sum is at most $`O(\log(2d))\sum_{j\le L}\gamma^j|s_{nj}|^2/j`$. Grouping by $`k=nj`$ uses $`\gamma^j\le\rho^k`$ and $`1/j\le2N/k`$. We obtain
```math
 \sum_{n\in B}\bigl(\log R_n-nm\bigr)_+^2
          \ll |B|+N\,\nu\, d\log^2(2d).
```
Here $`y_+=\max(y,0)`$. As $`k\ll d^3\log(2d)`$, the elementary divisor bound gives $`\nu\ll_\eta d^{\eta/2}`$ for any fixed $`\eta>0`$. This bound follows by factoring $`k`$: at large primes $`p`$ one has $`a+1\le p^{ca}`$ for any fixed $`c>0`$, while each of the finitely many small primes costs a fixed multiplier. Absorbing the logarithms and using Chebyshev's inequality proves the all-period claim. For prime $`n\in B`$, $`N^\nu\le2NL`$ when the maximum is attained, so $`\nu`$ is absolutely bounded for $`N\ge\sqrt d`$. Divide the resulting exception count by $`\gg N/\log(2N)`$ primes to obtain the prime claim. The same incidence bound, with a constant depending on $`c`$, applies to any $`B`$ whose members have all prime factors at least $`N^c`$. Indeed $`k`$ has only boundedly many such prime factors counted with multiplicity, hence only boundedly many divisors made up of them.

For the relative upper bound take $`\lambda=m/\log(2d)`$. Dobrowolski's lower bound makes $`1/\lambda`$ at most a fixed power of $`\log(2d)`$, and one can take $`\eta<2\epsilon`$. For $`N>d^2`$, the elementary bound $`\log R_n/n\le m+(\log2)/d`$ already gives the relative estimate at every period. This proves the uniform density conclusion. The positive-part estimate does allow individual excesses of fixed size per site even at degree-scale periods when $`m`$ stays positive. In the Salem family arising from $`X^3-X-1`$ with the plus sign, the period one below the exponent has full cyclic resultant at least two to the power of the exponent after cyclotomic removal, for all sufficiently large exponents. Its limiting Mahler measure is the plastic number. [Exact first exponential period](the-first-exponential-period-for-the-plastic-salem-family.md). [Finite checks of the folding inequalities, determinant and cycle norms](verify_prime_cycle_averaging.gp).

If $`\log R_n\ge\delta n`$ at $`K`$ distinct primes in one such interval, the same estimate before dividing by the number of primes gives the finite certificate
```math
                  m\ge\delta-C\sqrt{\frac{d\log^2(2d)}{KN}} .
```
In particular, fixed positive growth at a fixed positive proportion of the prime periods between $`N`$ and $`2N`$ for $`N=\lceil\sqrt d\,\log^2(2d)\rceil`$ would force a degree-independent Mahler gap. This criterion permits periods of size $`o(d)`$. The individual-period bound above requires only one witness when the period is comparable to the degree.

## Spectrum of the prime-period sampling operator

Keep $`N,d,\rho,\gamma`$ as above and take all primes $`p\in[N,2N)`$. On $`\ell^2(\mathbb N)`$ define
```math
 (Wa)_p=\sum_{j\ge1}\frac{t_p^j}{\sqrt j}\,a_{pj},\qquad
                  t_p=\gamma\rho^{-p/2}.
```
For $`a_k=\rho^{k/2}s_k/\sqrt k`$, this is the smoothed Fourier sum at period $`p`$ divided by $`\sqrt p`$. For any two positive integer row indices $`p,q`$ in the interval and $`g=\gcd(p,q)`$, summing over their common multiples gives the exact Gram matrix
```math
 (WW^*)_{pq}=\frac g{\sqrt{pq}}\log\frac1{1-t_p^{q/g}t_q^{p/g}} .
```
The diagonal equals $`\log d+O(1)`$ uniformly, since $`-\log t_p=(1-p/(8N))/d`$. At distinct prime indices $`g=1`$ and $`-\log(t_p^q t_q^p)\asymp N/d`$. The off-diagonal entry is at most $`C(1+\log^+(d/N))/N`$. There are $`O(N/\log(2N))`$ primes in the interval and $`N\ge\sqrt d`$. Hence the sum of the off-diagonal entries in any row is $`O(1)`$. The symmetric matrix bound gives
```math
                  \|WW^*-(\log d)I\|_{\rm op}\le C
```
with an absolute constant. All nonzero eigenvalues of $`W^*W/\log d`$ therefore tend uniformly to one as $`d`$ grows, and their number tends to infinity. A bounded-rank approximation in operator norm cannot preserve these normalized prime-period measurements. The arithmetic restriction is the energy bound on the particular input from a polynomial. The geometric period operator in the genus-mean construction has different matrix entries.
