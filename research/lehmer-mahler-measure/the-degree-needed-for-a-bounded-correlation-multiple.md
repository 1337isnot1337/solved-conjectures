# The degree needed for a bounded-correlation multiple

For every $`\varepsilon>0`$ and every nonzero complex polynomial $`P`$ of degree $`d\ge1`$ there is a nonzero multiple $`Q`$ of degree at most $`\exp(C_\varepsilon d)`$ with

```math
 B(Q)=\frac{\ell(QQ^\dagger)}{[X^0](QQ^\dagger)}\le 2+\varepsilon ,
 \qquad Q^\dagger(X)=\overline{Q(1/\bar X)}.                           \tag{1}
```

Here $`\ell`$ is the sum of absolute coefficients. The multiple can be taken integral for integral $`P`$, without any bound on its coefficient height. In fact its coefficients, after scaling and shifting, can approximate those of a binomial $`1-X^m`$ in coefficient length with any prescribed fixed accuracy. The infimum of $`B(Q)`$ over all degrees is exactly two if $`P`$ has a unit-circle root and exactly one otherwise. These infima are the same for pools of common multiples, with numerator and denominator computed on the sum of their autocorrelations.

The exponential degree scale in (1) is sharp even for monic irreducible Salem polynomials if their Mahler measure can grow. For every fixed $`B>2`$, there are such polynomials of degree $`2d`$ for which every pool of cost at most $`B`$ has degree greater than $`\exp(c_B d)`$. At polynomial degree windows $`d^A`$, the examples can be chosen with absolute Weil height $`O_A(\log d/d)`$ while the necessary correlation cost is $`\gg_A\sqrt{d/\log d}`$. Their Mahler measures grow. For Lehmer's problem the missing estimate is an upper bound at degree $`O(d)`$ for genuinely small **total** logarithmic measure. [Coefficient-correlation gap at a given degree](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

## Interpolation at an arbitrary cluster, including multiple points

For each $`\delta>0`$ there are $`r_\delta>0`$ and $`C_\delta`$ such that any $`d`$ prescribed points with multiplicity in $`|w-1|\le r_\delta`$ are zeros of a Laurent polynomial $`L`$ of exponent width at most $`C_\delta d`$ satisfying $`\ell(L-(1-X))<\delta`$. The constants do not require separation of the points.

To see this, let $`A(\theta)=(1-e^{i\theta})\psi(\theta)`$ with an even smooth circle cutoff, zero for $`|\theta|\le u`$ and one for $`2u\le|\theta|\le\pi`$, with derivative $`O(1/u)`$. The difference from $`1-e^{i\theta}`$ has $`L^2`$ norm $`O(u^{3/2})`$ and derivative norm $`O(u^{1/2})`$. Splitting its Fourier series at $`1/u`$ and using Parseval and Cauchy–Schwarz below and above the split gives a Wiener norm $`O(u)`$. Choose $`u`$ to make this at most $`\delta/4`$. The Wiener norm of a circle function means the sum of absolute values of its Fourier coefficients.

Convolve $`A`$ with the nonnegative circle kernel $`k_K(\theta)=c_K\cos^{2K}(\theta/2)`$ of integral one for normalized measure. Here $`c_K=4^K/\binom{2K}{K}=O(\sqrt K)`$. The convolution $`A_K`$ has frequencies in $`[-K,K]`$. All multipliers have modulus at most one, and its first multiplier is $`K/(K+1)`$. Thus $`\ell(A_K-(1-X))\le\delta/4+1/(K+1)`$. As a Laurent polynomial it also satisfies, for some fixed $`R,c>0`$ depending only on $`u`$,

```math
             \sup_{|w-1|\le R}|A_K(w)|\ll\sqrt K\,e^{-cK}.             \tag{2}
```

Indeed the analytic continuation of the kernel in the convolution is $`c_K((2+w e^{-i\theta}+e^{i\theta}/w)/4)^K`$. At $`w=1`$ the parenthesis has modulus at most $`\cos^2(u/2)<1`$ on the support of $`A`$. By uniform continuity the same strict bound, with a smaller margin, holds throughout a fixed disk, which we take away from zero.

Take $`r_\delta=R/2`$. The Newton interpolant to $`A_K`$ at the prescribed points, including Hermite interpolation for repeated points, has coefficient length at most $`(C/R)^d\sup_{|w-1|=R}|A_K(w)|`$ for an absolute enlarged $`C`$ and $`R\le1/2`$. The Newton divided difference of order $`j`$ is the contour integral of $`A_K(w)/\prod_{i=0}^j(w-w_i)`$ divided by $`2\pi i`$ on that circle. Its bound is $`R(2/R)^{j+1}\sup|A_K|`$; the accompanying Newton product has coefficient length at most $`3^j`$. This proves the claim also for repeated nodes by the same integral. Choose $`K=\lceil C_\delta d\rceil`$ sufficiently large in (2) and subtract the interpolant from $`A_K`$. The resulting $`L`$ has the required zeros and length approximation. If the prescribed list is invariant under conjugation, both $`A_K`$ and the unique interpolant have real coefficients.

## From one short return to a multiple

Remove any zeros at zero temporarily and write the remaining roots as $`\alpha_i=|\alpha_i|e^{i\theta_i}`$. By simultaneous pigeonholing on the angular torus there exists $`1\le m\le C_\delta^d`$ with every $`e^{im\theta_i}`$ in $`|w-1|\le r_\delta/3`$. Partition each angular circle into a fixed number of equal arcs and compare one more iterate than there are boxes. Choose a small fixed $`\kappa_\delta>0`$ so that, whenever $`|\log|\alpha_i||\le\kappa_\delta/m`$, its power $`\alpha_i^m`$ lies in the interpolation disk as well. Apply the cluster lemma to these powered points, counting the required multiplicities, to obtain $`L(X^m)`$. With no such points use $`1-X^m`$.

For each remaining root multiply by $`1-(X/\alpha_i)^{k_i}`$ when $`|\alpha_i|>1`$, or $`1-\alpha_i^{k_i}X^{-k_i}`$ when $`|\alpha_i|<1`$. Choose

```math
 k_i=\left\lceil\frac{\log(10d/\delta)}{|\log|\alpha_i||}\right\rceil ,
 \qquad 0<\delta<1 .
```

These Laurent factors each differ from one in coefficient length by at most $`\delta/(10d)`$, so their product differs from one by at most $`e^{\delta/10}-1`$. The final Laurent multiple is $`O(\delta)`$-close to $`1-X^m`$ in coefficient length. Shift exponents to obtain a polynomial and restore the zero factors. Its degree is at most $`O_\delta(dm)+\sum k_i+d=O_\delta(dm\log(2d))`$, hence at most $`\exp(C'_\delta d)`$. The same proof works with *any* return aligning only the angles of roots satisfying $`|\log|\alpha_i||\le\kappa_\delta/m`$. This gives a degree bound in terms of that return and the displayed sum, without any separation requirement.

Wiener convergence to $`1-X^m`$ implies the asserted cost bound by continuity: the reference Laurent autocorrelation has length four and central coefficient two, independent of $`m`$. Choosing $`\delta`$ sufficiently small proves (1). For real $`P`$ conjugation preserves the partition of roots and all factors can be paired to yield a real multiple. If $`P`$ is integral, approximate its real cofactor by a rational polynomial in the same degree bound and clear denominators. Start with tolerance $`\varepsilon/2`$ so the final cost remains within (1). For a polynomial with no circle roots the radial construction alone gives a multiple arbitrarily close in coefficient length to a monomial, yielding infimal cost one.

For any positive autocorrelation pool $`T=\sum Q_jQ_j^\dagger`$, evaluation at a circle root of $`P`$ gives $`0=T(\zeta)`$ and therefore $`\ell(T)\ge2[X^0]T`$. If the coefficients of $`P`$ are real and $`\zeta`$ is a nontorsion circle root, equality is impossible in finite degree. Equality would require each nonzero noncentral coefficient $`g_k`$ to satisfy that both $`g_k\zeta^k`$ and $`g_k\bar\zeta^k`$ are negative real numbers, since both conjugates are zeros of $`T`$. This implies $`\zeta^{2k}=1`$. In particular every Salem minimal polynomial has finite-degree cost strictly greater than its limiting value of two.

## A degree lower bound on genuine Salem polynomials

For sufficiently large $`d`$, set $`r=d-1`$ and fix any integer $`K\ge d`$. There is a Salem polynomial of degree $`2d`$, with $`\log M\le\log K+O(\log d)`$, and with compact conjugate pairs at angles $`\theta_1',\ldots,\theta_r'\in(0,\pi)`$ satisfying

```math
 \max_{1\le k\le K}\left|\frac1r\sum_{j=1}^r\cos(k\theta_j')\right|
                   \ll \sqrt{\frac{\log(2K)}r}.                         \tag{3}
```

Choose independent $`\theta_j`$ uniformly in their respective consecutive equal cells partitioning $`[0,\pi]`$. The average of the expectations of $`\cos(k\theta_j)`$ is zero for every positive integer $`k`$. Hoeffding's inequality and a union bound over $`k\le K`$ give (3) for the sampled sites with probability at least $`3/4`$, with a fixed sufficiently large absolute constant. With probability $`1-o(1)`$ all samples are at distance at least $`d^{-4}`$ from their cell boundaries: the failure probability is $`O(d^{-2})`$ by a union bound. Select a sample satisfying both conditions. [Hoeffding's inequality for bounded independent summands](https://doi.org/10.1080/01621459.1963.10500830).

Let $`t_j=2\cos\theta_j`$, $`A(T)=\prod_j(T-t_j)`$ and $`\eta=1/(K d^6)`$. Consider the two endpoints $`\theta=\theta_i\pm\eta`$ for each sample. Every $`|2\cos\theta-t_j|`$, $`j\ne i`$, is at least $`c d^{-8}`$ by the cosine difference formula. Uniformly in $`\theta`$, the function of $`\phi`$ given by
```math
 f_\theta(\phi)=\max\{-10\log d,\ \log|2\cos\theta-2\cos\phi|\}
```
has variation $`O(\log d)`$ on $`[0,\pi]`$, by monotonicity on each side of $`\theta`$. Its integral average is nonnegative: the unclipped log has integral zero by factoring the difference into the two circle factors with zeros at $`e^{\pm i\theta}`$ and integrating their logarithms. Since each cell has one site, the sum of sample values differs from $`r`$ times the interval average by at most the variation, by summing the oscillations on the cells. Removing the $`i`$-th value costs at most $`\log4`$. The other values equal their unclipped logarithms. Thus the product of the other distances is at least $`d^{-C}`$. The remaining factor has absolute value at least $`c\eta d^{-4}`$. At the two endpoints of each disjoint angular bracket $`A(2\cos\theta)`$ has opposite signs and magnitude at least $`\eta d^{-C'}`$.

Use the monic integer polynomials $`C_j`$ given by $`C_j(2\cos\theta)=2\cos(j\theta)`$ for $`j\ge1`$, and use $`1`$ in degree zero. Their suprema on the trace interval are at most two and their integral basis change from the monomials is unitriangular. Form a monic polynomial $`p`$ by rounding the lower coefficients of $`C_d-LA`$ in this basis to the classes imposing $`p(T)\equiv T^d+2\pmod4`$. Every adjustment has absolute value at most two, so the polynomial error is at most $`4d`$ on $`[-2,2]`$. With $`L=Kd^{C''}`$ for a sufficiently large absolute exponent, the sign checks on all brackets survive both this error and the bounded term $`C_d`$. Thus $`p`$ has one real root in each bracket, and the remaining root is real and exceeds two. Indeed the sum of all roots is $`L+O(1)`$ from the coefficient of $`T^{d-1}`$, whereas the total contribution of the bracket roots is at most $`2d`$. Eisenstein at two makes $`p`$ irreducible. The field of one trace root is totally real, and $`T^2-4`$ evaluated there is negative at a compact trace embedding. It cannot be a square, so $`X^dp(X+X^{-1})`$ is irreducible and is a Salem polynomial. Its exterior root is at most $`L+O(d)`$. Angular perturbations cost at most $`K\eta`$ in (3).

For a multiple or pool of degree at most $`K`$, average its Laurent autocorrelation over all these compact roots. Its vanishing and the positive central coefficient force the maximum in (3) to be at least $`1/(B-1)`$. Choosing $`K=\lfloor e^{c_B d}\rfloor`$ gives the exponential lower bound for every prescribed finite $`B>2`$ if $`c_B>0`$ is sufficiently small. Choosing $`K=\lfloor d^A\rfloor`$ with fixed $`A\ge1`$ gives the other asserted bound, and dividing the logarithmic Mahler measure by $`2d`$ gives the absolute height. The growth of the exterior root is essential to this construction; it gives no counterexample to a linear degree bound restricted to sequences with $`M\to1`$.

For a squarefree cyclotomic padding of size comparable to the input degree, the intermediate worst-case scale is stretched exponential. The exact checks implement the rounding and reciprocal lifting and the companion positive-mask construction. [Cyclotomic degree cost](the-degree-cost-of-cyclotomic-padding-for-correlation-certificates.md) · [PARI/GP verifier](verify_degree_cost_of_correlation_multiples.gp).
