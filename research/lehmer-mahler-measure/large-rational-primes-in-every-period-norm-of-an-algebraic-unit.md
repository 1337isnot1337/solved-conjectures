# Large rational primes in every period norm of an algebraic unit

Fix an algebraic unit $`\alpha`$ of infinite multiplicative order. Write $`M(\alpha)`$ for its Mahler measure and $`R_n=|N_{\mathbb Q(\alpha)/\mathbb Q}(\alpha^n-1)|`$. There is a constant $`c_\alpha>0`$ such that, for all $`n\to\infty`$, with
```math
       Y_n=n\exp\left(\frac{c_\alpha\log n}{\log\log n}\right),
       \qquad
       \sum_{p>Y_n} v_p(R_n)\log p=n\log M(\alpha)+o_\alpha(n).       \tag{1}
```
Here $`p`$ is a rational prime. In particular the largest prime factor of $`R_n`$ exceeds $`Y_n`$ for every sufficiently large period. The same conclusion holds for the power-order index of every unit whose distinct conjugates have nontorsion quotient, with the slope given below. Both statements allow unboundedly many prime factors in the period.

Stewart proved a largest-prime bound of this shape for Lucas and Lehmer sequences. Bilu, Gun and Hong give a local valuation bound in terms of the norm of a prime ideal in arbitrary degree, and a bound in terms of the underlying rational prime for a quadratic unit of norm one. We use their form of Yu's theorem at certain degree-two places of a fixed number field and the number-field gcd theorem to discard other places. [Stewart, Theorem 1](https://doi.org/10.1007/s11511-013-0105-y). [Bilu, Gun and Hong, Theorems 1.4, 1.5 and 3.1 and Remark 1.6](https://arxiv.org/pdf/2108.09857).

## The uniform coefficient needed for Lehmer's conjecture

Let $`L_\alpha(n)`$ denote the sum on the left of (1), using any one admissible $`c_\alpha`$ for that input. Then
```math
   \inf_\alpha\limsup_{n\to\infty}\frac{L_\alpha(n)}n
       = \inf_\alpha\log M(\alpha),
```
where the infima run over the nontorsion algebraic units. The identity also holds if the limsup runs only over prime periods. Thus an absolute $`\eta>0`$ with $`L_\alpha(n)\ge\eta n`$ at infinitely many periods for each input suffices for Lehmer's conjecture. The periods, their starting point and the cutoff constant may all depend on $`\alpha`$. A uniform positive limsup for $`n^{-1}\log\mathop{\mathrm{rad}}R_n`$ is a stronger sufficient hypothesis, since prime multiplicities only increase the sum and primes below $`Y_n`$ contribute $`o_\alpha(n)`$ by (1) and the full norm asymptotic.

## A valuation bound at a place where Frobenius acts by inversion

Let $`K=\mathbb Q(\beta)`$ for a fixed nontorsion unit. At unramified degree-one primes of $`K`$, Theorem 1.4 of Bilu, Gun and Hong gives, for all sufficiently large underlying $`p`$,
```math
       v_{\mathfrak p}(\beta^n-1)
         \ll_\beta p\exp\left(-b_\beta\frac{\log p}{\log\log p}\right)
                              \log(2n),\qquad b_\beta>0.               \tag{2}
```
Use the normalization $`v_{\mathfrak p}(p)=1`$. Suppose instead that $`K`$ has an involution $`\tau`$ with $`\tau\beta=\beta^{-1}`$ and that the local field is unramified quadratic over $`\mathbb Q_p`$ with Frobenius the restriction of $`\tau`$. We prove (2) also at all sufficiently large primes of this type.

Choose $`e`$ maximal with $`\beta=\theta^{2^e}`$ in $`K`$. Such a maximum exists by the finite generation of the unit group. The unit $`\theta`$ is a nonsquare, and $`\theta\tau(\theta)`$ is a root of unity. We need auxiliary elements with independent squareclasses whose residue norms to $`\mathbb F_p`$ are one. For each rational prime $`\ell`$ splitting completely in the normal closure of the Hilbert class field of $`K`$, choose a prime ideal $`(\pi_\ell)`$ of $`K`$ above it. Complete splitting makes this ideal principal and distinct from $`(\tau\pi_\ell)`$. Multiplication by a global unit places the archimedean logarithms of $`\pi_\ell`$ within a fixed distance of the constant $`(\log\ell)/[K:\mathbb Q]`$ by Dirichlet's unit theorem. Hence the absolute logarithmic Weil height of $`u_\ell=\pi_\ell/(\tau\pi_\ell)`$ is $`O_K(\log(2\ell))`$. Its two nonzero finite valuations are $`1,-1`$ at the chosen conjugate ideals. For distinct $`\ell`$ these supports are disjoint. Reading the odd valuations in a proposed square relation, and then using that $`\theta`$ is a nonsquare unit, proves independence of all their squareclasses together with $`\theta`$. The same valuation argument and the infinite order of $`\theta`$ prove multiplicative independence.

For $`k\ge2`$, Chebotarev gives $`k-1`$ distinct such primes $`\ell\ll_K k\log(2k)`$. Take $`k=\lfloor b\log p/\log\log p\rfloor`$ for a sufficiently small fixed $`b>0`$, so all are different from $`p`$. Apply Theorem 3.1 of Bilu, Gun and Hong to $`\theta/\prod u_\ell`$ and the $`k-1`$ elements $`u_\ell`$, all with exponent $`2^e n`$. This change of generators preserves both kinds of independence. Kummer theory gives degree $`2^k`$ for the field of their square roots over $`K`$. Because the local Frobenius acts by $`\tau`$, every $`u_\ell`$ has residue norm one and $`\theta`$ has residue norm of bounded order. The same bounded-order assertion holds for the fixed root of unity in Yu's subgroup index. The generated subgroup of $`\mathbb F_{p^2}^\times`$ therefore has index $`\delta\gg_K p`$.

For clarity, the factor called $`\Omega`$ in that theorem is bounded here by
```math
      \max\left\{C_K p\left(\frac{k}{2\log p}\right)^k,
                                  2\exp(k)\log p\right\}.
```
The product of the $`k`$ heights is at most $`O_\beta(k)(C_K\log(2k))^k`$. The remaining coefficient in Yu's bound is a polynomial in $`k,\log(2k)`$ times $`C_K^k`$ and $`\log(2^{e+1}n)`$. In the first term of the maximum choose $`b`$ so small that $`C'_K k\log(2k)/\log p<1/2`$. This term, including the factors outside the maximum, is then $`O_\beta(p\exp(-c k)\log(2n))`$ with $`c>0`$. The second term is $`\exp(O_\beta(k\log\log(3k)+\log\log p))\log(2n)=p^{o(1)}\log(2n)`$. These bounds give (2). [Bilu, Gun and Hong, Theorem 3.1 and its norm-one application in Section 7](https://arxiv.org/pdf/2108.09857#page=5).

## The orders that account for a full period

First suppose each two distinct conjugates of $`\beta`$ are either inverses or multiplicatively independent. Let $`L`$ be the normal closure. Outside finitely many rational primes we may work at an odd unramified prime and choose a Frobenius $`\sigma`$ in $`L`$. If $`\sigma\gamma`$ is neither $`\gamma`$ nor $`\gamma^{-1}`$ for a conjugate $`\gamma`$, its valuation of $`(\sigma\gamma)^n-1`$ equals that of $`\gamma^n-1`$. Consequently the contribution from every such moved conjugate is bounded by a sum of pairwise gcd contributions for distinct multiplicatively independent conjugates. The sum over all finite places of $`L`$ of each such local minimum times its residue log norm is $`o_\beta(n)`$ by the gcd theorem. Averaging over the places above each rational prime gives the same bound on the resulting portion of $`\log R_n`$. If $`\sigma\gamma=\gamma`$, the local field generated by $`\gamma`$ is $`\mathbb Q_p`$. If $`\sigma\gamma=\gamma^{-1}`$, it has unramified degree two and Frobenius induces the global involution of $`\mathbb Q(\gamma)`$ given by inversion on its generator. These are exactly the cases covered by (2). [Corvaja and Zannier, Proposition 2](https://arxiv.org/pdf/math/0311030#page=7). [Normalized gcd sums for conjugates](common-divisors-of-two-power-order-indices.md#galois-conjugates-and-local-minima).

Write $`m`$ for the order of $`\bar\gamma`$ at a contributing prime. Then $`m\mid n`$. At an odd unramified prime, lifting the exponent gives
```math
      v_p(\gamma^n-1)=v_p(\Phi_m(\gamma))+v_p(n/m),
```
since $`p\nmid m`$ and among the factors of $`X^m-1`$ exactly $`\Phi_m`$ vanishes on the residue. Summing the second term over $`p`$ and all conjugates costs $`O_\beta(\log(2n))`$. The finitely many omitted primes, including those below the starting threshold in (2), cost $`O_\beta(\log(2n))`$ as well. At each such place, raise the first power congruent to one to a fixed further $`p`$-power until the valuation exceeds $`1/(p-1)`$. Further powering then adds exactly the valuation of the multiplier, while earlier depths are bounded.

For all $`m`$ the full norm of $`\Phi_m(\beta)`$ satisfies
```math
 \log|N_{K/\mathbb Q}\Phi_m(\beta)|
       =\varphi(m)\log M(\beta)+O_\beta(2^{\omega(m)}\log(2m)).
```
Indeed Möbius inversion applies to the logarithms of $`|\gamma^j-1|`$. At a unit-circle embedding the lower bound for a nonzero linear form in logarithms gives $`\log|\gamma^j-1|=O_\beta(\log(2j))`$. At other embeddings subtracting $`j\log^+|\gamma|`$ leaves a bounded error. Summing the displayed errors over $`m\mid n`$ costs $`n^{o(1)}`$, since $`\sum_{m\mid n}2^{\omega(m)}=\prod_{p^a\parallel n}(1+2a)\le d(n)^2`$, where $`d(n)`$ is the divisor count. [Archimedean cyclotomic value estimates, Bilu, Gun and Hong, Section 8](https://arxiv.org/pdf/2108.09857#page=15).

The divisor weights $`\varphi(m)/n`$ are the probabilities that a random residue modulo $`n`$ has additive order $`m`$. Their mean of $`\log(n/m)`$ is
```math
          \sum_{p^a\mid n,\ a\ge1}\frac{\log p}{p^a}
                                      \ll\log\log(3n).
```
For $`p\le\log n`$ sum $`\log p/(p-1)`$ using Chebyshev's bound. For bigger prime divisors the total is $`O(1)`$ by $`\sum_{p\mid n}\log p\le\log n`$. Set $`t=c_\beta\log n/\log\log n`$. By Markov's inequality the divisors $`m<ne^{-t}`$ have total weight $`o(1)`$. Their entire cyclotomic log norm is $`o_\beta(n)`$, so we may remove all primes and labels where the residue order has that size.

For every remaining order $`m`$ the stabilizing Frobenius gives $`p\equiv\pm1\pmod m`$. There are at most $`\exp(t)`$ such divisors, by counting their cofactors $`n/m`$. For each divisor at most $`O(\exp(2t))`$ positive integers in those two classes lie below $`n\exp(t)`$. Every contributing prime there is at least $`m-1`$, so $`\log p/\log\log p\ge(1-o(1))\log n/\log\log n`$. Summing (2) over at most $`O(\exp(3t))`$ candidate primes and the finitely many conjugates bounds their total log contribution by
```math
     O_\beta\left(n\exp\left(4t-(b_\beta-o(1))\frac{\log n}{\log\log n}\right)
                        \log^2(2n)\right)=o_\beta(n)
```
when $`5c_\beta<b_\beta`$. Thus all rational primes at most $`Y_n`$ contribute $`o_\beta(n)`$. The full log norm is $`n\log M(\beta)+O_\beta(\log(2n))`$ by the same archimedean estimate.

## Removing torsion coincidences and passing to indices

For arbitrary $`\alpha`$ take $`T`$ to be the order of the roots of unity in its normal closure, and put $`\beta=\alpha^T`$. A dependence between two conjugates of $`\beta`$ equates their absolute Weil heights times the absolute exponents. Those heights are equal and positive, so the absolute exponents agree. A quotient or product of their original conjugates of $`\alpha`$ must then be torsion. Raising to $`T`$ gives equality or inversion on the powered conjugates. Since $`\alpha^n-1`$ divides $`\beta^n-1`$ in $`\mathcal O_{\mathbb Q(\alpha)}`$, the small-prime bound for $`\beta`$, multiplied by the fixed field degree $`[\mathbb Q(\alpha):\mathbb Q(\beta)]`$, transfers to $`\alpha`$. The archimedean estimate for $`\alpha`$ itself yields (1).

For a reduced unit with conjugates $`z_1,\ldots,z_d`$ put $`J_n=[\mathbb Z[\alpha]:\mathbb Z[\alpha^n]]`$ and $`\Gamma=\sum_{i<j}|\log|z_i|-\log|z_j||`$. Group the ordered quotients $`z_i/z_j`$, $`i\ne j`$, into Galois orbits with their multiplicities. Up to a fixed denominator the square $`J_n^2`$ is the absolute product of the factors $`(z_i/z_j)^n-1`$ over this multiset. Indeed the squared Vandermonde ratio gives this expression since the omitted conjugate factors are units with total absolute product one. Each orbit product is the rational norm for a fixed nontorsion algebraic unit, raised to its multiset multiplicity. Applying (1) to the finitely many orbits and taking the smallest threshold constant gives
```math
           \sum_{p>Y_n}v_p(J_n)\log p
                        =\tfrac12 n\Gamma+o_\alpha(n).
```
Here $`\sum_{i\ne j}\log^+|z_i/z_j|=\Gamma`$. This applies at every sufficiently large period of every fixed Salem unit. At prime periods any supporting prime above $`Y_n`$ yields a ratio of exact residue order $`n`$, by the difference-quotient formula. Each such prime already contributes $`\log p`$ at the first layer once the finitely many ramified primes have been passed. The magnitude of its higher valuation, the error term, and the onset as the input degree varies are still relevant to the [square-root-cutoff criterion](pooled-primitive-residue-orders-recover-the-mahler-scale.md#primitive-factors-and-a-finite-upper-bound).

For the primitive factor $`D_n=|\prod_{i<j}\Phi_n(z_i,z_j)|`$, the same archimedean calculation on the quotients gives $`\log D_n=\tfrac12\varphi(n)\Gamma+O_\alpha(2^{\omega(n)}\log(2n))`$. Since $`D_n\mid J_n`$ for $`n>1`$, its loss at all rational primes $`p\le Y_n`$ is $`o_\alpha(n)`$. In particular the retained fraction tends to one along all prime periods, along every sequence with bounded $`n/\varphi(n)`$, and in natural density over all periods. For the density claim the mean of $`n/\varphi(n)`$ is bounded, by expanding it as $`\sum_{k\mid n}\mu(k)^2/\varphi(k)`$ and using the convergent Euler product for $`\sum_k\mu(k)^2/(k\varphi(k))`$. For Salem units the quotient-line independence in the linked gcd proof also gives $`p\equiv\pm1\pmod n`$ for the stabilizing Frobenius at exact primitive order $`n`$. The discarded moved-line mass is $`o_\alpha(n)`$.

## What can be pooled across prime periods

For every sufficiently large prime $`q`$, choose a rational prime $`p_q>Y_q`$ dividing $`R_q`$ with $`p_q\equiv\pm1\pmod q`$. Such a choice exists because the moved-line and small-prime losses are $`o_\alpha(q)`$, while the total slope is positive. In the torsion-clearing reduction, take $`q>T`$. A residue of order $`q`$ retains that order under the $`T`$th power, so contributions at primes outside those two congruence classes are bounded by the moved-line loss for $`\beta`$, times the fixed extension degree. The finitely many primes supporting residue order one eventually lie below $`Y_q`$.

Let $`S_\alpha(X)`$ contain the distinct chosen primes for $`q\le X`$. Since each $`q`$ divides $`p_q^2-1`$, their product divides $`\prod_{p\in S_\alpha(X)}(p^2-1)`$. The prime number theorem gives the degree-independent bound
```math
          \liminf_{X\to\infty}\frac1X\sum_{p\in S_\alpha(X)}\log p
                         \ge \tfrac12 .
```
If all the chosen primes satisfy the plus-one congruence $`p_q\equiv1\pmod q`$, the same argument with $`p_q-1`$ gives one. The total of the prime periods up to $`X`$ is asymptotic to $`X^2/(2\log X)`$. The pooled bound therefore leaves open the uniform linear coefficient at individual periods. For a reduced reciprocal unit the dependent ordered pairs of distinct conjugates already form one Galois orbit. Equality of their absolute heights forces equal absolute exponents in a dependence, and reducedness leaves only the pairs $`(z,z^{-1})`$. Thus a positive individual coefficient depending only on the number of these exceptional orbits would already settle the reduced reciprocal problem. [Reduction to the torsion-ratio classes](exact-mahler-measures-under-repeated-dyadic-substitution.md).

### Limitation of local congruence and divisibility information

The following local construction isolates the missing global hypothesis. For any $`\epsilon\ge0`$ there is a reciprocal automorphism $`\mathop{\mathrm{diag}}(u,u^{-1})`$ of $`(\mathbb Q/\mathbb Z)^2`$, with $`u\in\widehat{\mathbb Z}^{\times}`$, whose finite fixed-point counts $`B_n`$ satisfy
```math
       \log B_n=\epsilon n+O_\epsilon(d(n)\log(2n)),\qquad
       \log\mathop{\mathrm{rad}} B_n=O(d(n)\log(2n)).
```
At every odd prime period $`q`$, $`B_q/B_1`$ is a power of a distinct prime $`p_q>q^2`$ congruent to one modulo $`q`$.

For each $`m\ge2`$ choose fresh primes $`m^2<p_m\ll m^C`$ with $`p_m\equiv1\pmod m`$. Linnik's theorem supplies a candidate in each of the $`m`$ reduced classes $`1+jm^2\pmod{m^3}`$, $`0\le j<m`$. All exceed $`m^2`$, including the candidate congruent to one modulo $`m^3`$, so a greedy choice works. At $`p_m`$ take $`u_{p_m}=\zeta_m(1+p_m^{b_m})`$ with $`\zeta_m`$ of order $`m`$ and $`b_m=\max(1,\lfloor\epsilon\varphi(m)/(2\log p_m)\rfloor)`$. At an unused odd prime $`p`$ take a primitive $`(p-1)`$st root of unity times $`1+p`$, and set $`u_2=5`$. [Linnik's least-prime theorem](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=6196&wshow=paper).

The fixed-point count on each primary summand is $`p^{2v_p(u_p^n-1)}`$. A chosen prime contributes only if $`m\mid n`$, with valuation $`b_m+v_{p_m}(n/m)`$. At unused odd primes $`p-1\mid n`$ is necessary, and at two the valuation is $`2+v_2(n)`$. Summing the roundoff and unused-prime contributions costs $`O_\epsilon(d(n)\log(2n))`$ by $`\sum_{m\mid n}\varphi(m)=n`$ and $`\sum_{p\mid n}v_p(n)\log p=\log n`$. For odd prime $`q`$, no unused odd prime satisfies $`p-1=q`$. This proves the claims. For every fixed cutoff constant $`c>0`$, primes below $`n\exp(c\log n/\log\log n)`$ cost $`o(n)`$ since the chosen ones there have $`m\le n^{3/4}`$ eventually. These counts have strong divisibility by the local valuation formula and satisfy the periodic-orbit congruences of an actual automorphism. The construction prescribes the local units independently. An algebraic unit has one global minimal polynomial governing all of them.

The [exact verifier](verify_large_rational_prime_period_norms.gp) checks the divisor-weight identity through period 500, all three residue Frobenius cases on a quartic Salem polynomial, and the power-order discriminant identity through period 25 on two irreducible inputs. It also checks strong divisibility, the integral primitive orbit counts and the distinct odd prime-period supports through period 60 in the local construction.
