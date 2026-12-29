# Frobenius and cyclotomic padding in an integral moment certificate

Let $`P`$ be a monic irreducible integer polynomial of degree $`n`$ with positive logarithmic Mahler measure $`h`$. Assume $`\alpha^\ell`$ has degree $`n`$ for its root $`\alpha`$ and each prime $`\ell`$. Let $`U`$ be a squarefree cyclotomic product of degree $`k`$, allowing $`U=1`$. Suppose a finite atomic measure supported on the roots of $`PU`$ has a nonzero, possibly complex weight at each and integral power moments in every nonnegative degree. Write $`W`$ for the maximum of one and the sum of the absolute weights.

For any fixed $`B>0`$, certificates of variation $`W\le h^{-B}`$ along a hypothetical sequence $`h\to0`$ must have $`1+k/n\gg_B h^{-1/3}`$, regardless of the orders of the cyclotomic factors. This is (FP4) below. A single-prime argument also identifies the orders which must carry large resultants. In particular, if $`k\le An`$ and $`W\le(\log(2n))^B`$ for fixed $`A,B>0`$, then at large $`n`$
```math
 h\gg_{A,B}\left(\frac{\log\log n}{\log n}\right)^{3/4}. \tag{FP1}
```
For bounded $`k/n`$ the confluent argument gives the stronger lower bound of order $`(\log\log\log n/\log\log n)^3`$ at large $`n`$ under this same polylogarithmic variation hypothesis. Both allow arbitrarily many torsion orders. The single-prime proof uses [Matveev's discriminant bound](https://www.mathnet.ru/eng/mzm1729). The classical degree bound alone has exponent three. Existence of a certificate with the required size and padding remains a separate condition.

## The determinant with the full padding retained

Write $`\Delta_F=|\mathop{\mathrm{disc}} F|`$ for the absolute polynomial discriminant and $`\delta_P=n/\Delta_P^{1/n}`$. Set $`R=|\mathop{\mathrm{Res}}(P,U)|`$. For each cyclotomic factor $`\Phi_m`$ let $`R_m=|\mathop{\mathrm{Res}}(P,\Phi_m)|`$, so $`R=\prod_mR_m`$. When $`R>1`$, give the orders probabilities $`\pi_m=(\log R_m)/\log R`$ and write $`a_\ell=\sum_{\ell\nmid m}\pi_m`$. For every prime $`\ell`$,
```math
 \delta_P\le W R^{1/n},\qquad
 (a_\ell-\tfrac12)\frac{\log R}{n}+\log\ell
 \le \left(1+\frac{k}{2n}\right)\log(2W)
      +\frac{2n+k-1}{n}(\ell+1)h. \tag{FP2}
```
For $`R=1`$ the first bound suffices. Multiplying the Cauchy transform of the measure by $`PU`$ gives a polynomial $`H`$ of degree less than $`n+k`$ with integral coefficients by expansion at infinity. Taking products of the absolute residues separately on the two parts, using $`|\mathop{\mathrm{Res}}(P,H)|,|\mathop{\mathrm{Res}}(U,H)|\ge1`$ and applying arithmetic-geometric mean gives
```math
 \Delta_P R\ge(n/W_P)^n,\qquad \Delta_U R\ge(k/W_U)^k .
```
Here $`W_P,W_U`$ are the sums of absolute weights on the two parts, and the second bound is used for $`k>0`$.

Form the Vandermonde matrix on all roots of $`P`$, of $`P^{[\ell]}=\prod_{P(\alpha)=0}(X-\alpha^\ell)`$, and of $`U`$. There are $`N=2n+k`$ distinct nodes. The degree hypothesis makes $`P^{[\ell]}`$ separable and irreducible, and its larger Mahler measure distinguishes it from $`P`$. Frobenius gives $`P^{[\ell]}\equiv P\bmod\ell`$, hence $`\ell^n`$ divides their resultant by taking the norm of $`P^{[\ell]}(\alpha)\in\ell\mathbb Z[\alpha]`$. Also $`\Delta_{P^{[\ell]}}/\Delta_P`$ is a positive integer by the squared divided differences of the power map. For $`\ell\nmid m`$, powering permutes the primitive $`m`$-th roots. Thus the product of all such $`\Phi_m`$ divides $`U(X^\ell)`$ and
```math
 |\mathop{\mathrm{Res}}(P^{[\ell]},U)|
      =|\mathop{\mathrm{Res}}(P,U(X^\ell))|\ge R^{a_\ell}.
```
The determinant modulus is at least $`\ell^n\Delta_P\sqrt{\Delta_U}\,R^{1+a_\ell}`$. Insert the two residue bounds. Weighted arithmetic-geometric mean gives
```math
 (n/W_P)^n(k/W_U)^{k/2}
 \ge \left(\frac{2n+k}{2W_P+W_U}\right)^{n+k/2}
 \ge \left(\frac{N}{2W}\right)^{N/2}.
```
Hadamard's inequality bounds the same determinant by $`N^{N/2}\exp((N-1)(\ell+1)h)`$. This proves (FP2). The one-prime comparison on the irreducible polynomial goes back to [Dobrowolski](https://doi.org/10.4153/CMB-2008-007-9). The extra resultant on the orders coprime to $`\ell`$ enters when retaining the torsion nodes.

## Counting the primes in the torsion orders

Let $`E=\sum_m\pi_m\log\mathop{\mathrm{rad}}(m)`$, with $`\mathop{\mathrm{rad}}(1)=1`$. Then $`\sum_{\ell\ {\rm prime}}(1-a_\ell)\log\ell=E`$. By the Chebyshev lower estimate for the sum of the logs of primes, some prime $`\ell\ll 1+E`$ has $`a_\ell\ge3/4`$. Indeed take a range in which the sum of the prime logs exceeds $`4E`$. When $`k\le An`$, (FP2) yields
```math
 \log\delta_P\ll_A\log(2W)+h(1+E)
             \ll_A\log(2W)+h\log(2n). \tag{FP3}
```
Every order used satisfies $`\varphi(m)\le k`$ and $`m\le2\varphi(m)^2`$, by the product of the prime-power totient formulas. At $`R=1`$ use $`\delta_P\le W`$. Alternatively, if $`\sum_m\pi_m\omega(m)\le b`$, where $`\omega(m)`$ counts distinct prime factors, one of the first $`\lfloor4b\rfloor+1`$ primes has $`a_\ell\ge3/4`$. In that case $`\log\delta_P\ll_{A,b}\log(2W)+O_{A,b}(h)`$ irrespective of degree.

Put $`G(h)=h^{-1/3}\log(1/h)`$. As $`h\to0`$, Matveev gives $`\liminf\log(\delta_P)/G(h)\ge 2^{1/3}/3`$. Indeed the theorem bounds $`h`$ below by $`(2-\epsilon)(\log\log D/\log D)^3`$, with $`D=\max(\delta_P,D_0(\epsilon))`$ for any fixed $`\epsilon>0`$. Thus $`\delta_P\to\infty`$. Writing $`L=\log\delta_P`$ gives $`L\ge((2-\epsilon)/h)^{1/3}\log L`$ and then $`\log L\ge\frac13\log(1/h)+O_\epsilon(1)`$. [Matveev's theorem with its leading coefficient, equation (34)](https://arxiv.org/pdf/math/0701397#page=15).

For $`W\le(\log(2n))^B`$, (FP3) gives $`G(h)\ll_{A,B}\log\log(2n)+h\log(2n)`$ as $`h\to0`$. If $`h\le(\log\log n/\log n)^{3/4}`$, then $`\log(1/h)\gg\log\log n`$ and $`G(h)/\log\log n\to\infty`$. Absorbing the first term and rearranging gives (FP1). For bounded $`\sum_m\pi_m\omega(m)`$, (FP3) instead contradicts $`W\le h^{-B}`$ on every sequence tending to zero.

More precisely, at $`k\le An`$ and $`\log(2W)=o(G(h))`$, every prime $`\ell\le c_A G(h)/h`$ has $`1-a_\ell\ge1/4`$ for small enough $`h`$, with a sufficiently small positive $`c_A`$. This follows from (FP2) because $`(\log R)/n\ge\log(\delta_P/W)\gg G(h)`$. Thus at least a quarter of the logarithm of the resultant is carried by orders divisible by each one of these primes. The orders may differ from one prime to another.

## The number of additional torsion nodes after prime powers

There is a stronger conclusion for the total degree with no restriction on the prime factors of the orders. Fix $`B>0`$. Along any sequence with $`h\to0`$ and $`W\le h^{-B}`$,
```math
                  1+k/n\gg_B h^{-1/3}. \tag{FP4}
```
In particular certificates with linearly many extra torsion nodes and polynomial variation would give a uniform gap. The one-prime argument above also identifies which moduli could carry the resultant. To prove (FP4), use the [confluent determinant with integral moments after prime powering](confluent-vandermonde-bound-for-moments-with-cyclotomic-padding.md). We give the degree accounting because the ratio $`C=1+k/n`$ may now grow.

Write $`b=n+k`$. Use multiplicity $`L\ge2`$ on all original nodes and adjoin the active support after each of the first $`s=L^2`$ prime powers $`p_j`$, once at each new point. Let $`N`$ count the resulting columns with multiplicity, $`J=N+bL(L-1)`$ and $`r_j`$ count the active nodes in the $`j`$-th pushed measure. The finite determinant inequality gives
```math
 2nL\sum_{j\le s}\log p_j
 \le J\log(N/n)
       +(bL^2+\sum_{j\le s}r_j)\log W
       +2N(L+\sum_{j\le s}p_j)h .
```
Here the logarithms of the intersection discriminants have been bounded using the unit moduli of their roots; all common nodes are torsion. Every $`r_j\le b`$.

An order $`m`$ with $`p_j\nmid m`$ contributes no new torsion point. If $`p_j\mid m`$, its image has $`\varphi(m/p_j)\le\varphi(m)/(p_j-1)`$ points. Summing over all orders and all $`j`$, allowing overcounting, thus gives
```math
 N\le bL+ns+k\sum_{j\le s}\frac1{p_j-1}
       \le n\{CL+s+C(1+\log s)\}.
```
In particular for $`L\ge C`$, $`N\ll nL^2`$ and $`J\ll n C L^2`$. The prime number theorem gives $`\sum_{j\le s}\log p_j\gg s\log(2s)`$ and $`\sum_{j\le s}p_j\ll s^2\log(2s)`$. Inserting these estimates and dividing by $`nL^2`$ yields, with absolute constants,
```math
 L\log(2L)\ \ll\ C\log(2LW)+h L^4\log(2L).
```
Take $`L=\lfloor c h^{-1/3}\rfloor`$ with an absolute $`c>0`$ small enough to absorb the last term. If $`C>L`$, (FP4) already holds. Otherwise the inequality applies, and $`\log(2LW)\ll_B\log(2L)`$ yields (FP4). More generally $`\log(2W)+\log(1/h)\gg G(h)/C`$ whenever $`C\le c h^{-1/3}/2`$. At fixed $`C`$ this forces $`\log W\gg_C G(h)`$ for arbitrary orders. Thus (FP1) can be strengthened to a positive gap when $`C`$ is fixed and $`W`$ is bounded by a power of $`1/h`$.

## The trace measure and the Pisot level

For a Salem polynomial $`S`$ of degree $`n=2d`$, write $`S=X^d p(X+X^{-1})`$. Its degree is stable under powering since the unique expanding conjugate has a unique preimage after each positive power. Given a positive integral-moment measure on the roots of $`p`$ and on additional torsion traces, lift each trace atom of mass $`v`$ to weight $`v`$ on each of the two reciprocal roots, counting an endpoint twice. Its moments are the integrals of the integer polynomials $`C_j`$ defined by $`C_j(z+z^{-1})=z^j+z^{-j}`$, including $`C_0=2`$. The lifted mass is twice the original mass. Hence (FP2)–(FP4) apply to the [measure from a Pisot association](pisot-association-level-and-the-integral-trace-interlacer.md) with $`W`$ at most twice the level and $`k`$ the number of distinct active roots of unity.

For the unpadded trace polynomial, the least integral interlacer leading coefficient $`I(p)`$ satisfies $`\liminf\log I(p)/G(h)\ge2^{1/3}/3`$ on any hypothetical sequence tending to one. An interlacer of leading coefficient $`I(p)`$ gives $`\Delta_p^{1/d}\ge d/I(p)`$ by the product of its positive residues. The identity $`\Delta_S=\Delta_p^2|p(2)p(-2)|`$ gives $`\delta_S\le2I(p)`$. The [fixed-factor comparison](pisot-association-level-and-the-integral-trace-interlacer.md) transfers the same lower growth to the least Boyd level. For pure Salem lattice marks, expansive associations and common periods of finite-order complements, the earlier [application of Matveev's theorem](matveev-bound-along-the-salem-axis.md) gives related superpolynomial estimates. The bound (FP4) concerns the number of active torsion points regardless of their common period.

The determinant argument permits arbitrary reciprocal signatures after passing to a power-stable representative. For an algebraic integer of measure strictly between one and the plastic number, multiply the elements of each root-of-unity-ratio class of its conjugates. The class products are conjugate, have distinct powers in every positive degree, and preserve the exact Mahler measure. Their minimal polynomial is reciprocal by Smyth. Transfer of a particular small certificate to this representative requires its own construction. [Exact class-product reduction](forcing-even-degree-in-lehmers-problem.md#preserving-each-individual-measure-when-forcing-even-powers).

In the [exact signed-weight check](verify_frobenius_moment_padding.gp), the quartic $`X^4-X^3-X^2-X+1`$ is augmented with the orders $`1,2,3,4,6,9,15`$. Opposite weights cancel the entire order-one and order-three contributions after squaring, so the squared measure has fewer active atoms than its raw image. Both canceled orbits were already in the original support. Removing them changes the two discriminants in the lower bound while preserving the matrix dimension. For base multiplicity two and the primes two, three and five, the exact active counts give $`N=68`$ and $`J=120`$. The check verifies the determinant divisibility in the confluent proof and the prime-to-order divisibilities in (FP2).

## Integral hyperplanes near a Salem geodesic

Consider an integral Lorentz lattice with form $`J`$ and a time-orientation-preserving isometry $`g`$ with Salem factor $`P`$, $`n=\deg P`$, and a positive finite-order complement. Let $`v`$ be an integral spacelike vector with a nonzero Salem component and $`q=J(v,v)>0`$. For a unit future point $`y`$ on the axis of $`g`$, write $`K_y(a,b)=J(a,b)+2J(a,y)J(b,y)`$. The moment sequence $`J(v,g^jv)`$ is integral. Its total absolute spectral weight satisfies
```math
 W_{\rm actual}\le K_y(v,v)
       =q\cosh\big(2\,\mathop{\mathrm{dist}}(y,v^\perp)\big).
```
Indeed $`g`$ is normal for the positive metric $`K_y`$: its two null eigenlines in the axis plane are orthogonal for this metric, and on the remaining positive space it is orthogonal. Reflecting the time direction gives a $`K_y`$-isometry $`s_y`$ with $`J(a,b)=K_y(s_y a,b)`$. For the complex orthogonal spectral projections $`E_\alpha`$, apply Cauchy–Schwarz to the sum of $`|K_y(E_\alpha s_yv,E_\alpha v)|`$ in the Hermitian extension. The rational Salem summand is irreducible and each of its eigenlines occurs once. A nonzero rational component has nonzero projection at every conjugate. The weights at the expanding and contracting roots pair the two nonzero null components, so are nonzero. Galois equivariance of the integral moments gives nonzero weights throughout the Salem factor. The displayed distance identity follows from $`|J(v,y)|/\sqrt q=\sinh(\mathop{\mathrm{dist}}(y,v^\perp))`$ in curvature minus one.

If the number of distinct active torsion eigenvalues is $`O(n)`$, then $`\log K_y(v,v)\gg h^{-1/3}\log(1/h)`$ as $`h\to0`$, uniformly along the axis, by (FP4) and its preceding estimate. In particular the distance of any such hyperplane of fixed norm from the axis is $`\gg h^{-1/3}\log(1/h)`$. Conversely, a hyperplane of polynomially bounded norm within $`O(\log(1/h))`$ of the axis requires $`k\gg n h^{-1/3}`$ distinct active torsion eigenvalues. This extends the [pure Salem hyperplane estimate](matveev-bound-along-the-salem-axis.md) to a positive finite-order complement of variable dimension. The [universal construction in negative index two](an-effective-fourier-gap-for-integral-axial-correlations.md) has signed contributions to the norm of its mark and does not give the required bound on its total absolute spectral weight.

## Returning from a polynomial in even powers

Let $`P`$ have degree $`n`$ and satisfy the prime-degree hypothesis, and let $`m\ge2`$. A certificate on the roots of $`P(X^m)`$ and $`k`$ additional roots of unity gives one on $`P`$ with at most $`k`$ additional roots and variation at most $`M(P)W`$, even though the roots of $`P(X^m)`$ collide after powering. For $`0\le j<m`$, multiply each weight $`w_z`$ by $`z^j`$ and push it forward by $`z\mapsto z^m`$. The moments become the original moments at indices $`ma+j`$ for $`a\ge0`$. At the $`m`$ preimages of one root of $`P`$, the $`m`$ candidate sums form an invertible Vandermonde transform of the original weights. Some $`j`$ retains a nonzero weight there. The integral moments and the monic integral annihilator give Galois equivariance, so the same $`j`$ retains the whole irreducible orbit. On the original support $`|z|^j\le M(P)^{j/m}\le M(P)`$. Conversely, splitting each weight on $`P`$ and its torsion padding equally among its $`m`$ preimages preserves variation and gives integral moments. These vanish at indices not divisible by $`m`$, and the number of torsion nodes is multiplied by $`m`$.

In particular, the sufficient condition for Lehmer can be tested directly on irreducible even-power representatives with $`m=2`$. Every irreducible measure strictly between one and the plastic number has a representative $`P(X^2)`$ with a power-stable seed $`P`$: in the [class-product and quadratic lift construction](forcing-even-degree-in-lehmers-problem.md#preserving-each-individual-measure-when-forcing-even-powers), distinct class products have nontorsion ratio, and the subsequent twist multiplies each conjugate by a root of unity. It preserves the field degree and the nontorsion ratios. A bound polynomial in $`1/h`$ for the variation, with $`o(n h^{-1/3})`$ active torsion nodes, on one such even representative of each sufficiently small measure would therefore prove the full conjecture. This covers measures with several expanding pairs.

## The rational quadratic divisor in the index-two construction

The [universal index-two construction](matrix-cusp-completion.md#a-single-unit-pairing-in-index-two-is-universal) has signature $`(n,2)`$ and characteristic polynomial $`S(X)(X^2-1)`$, where $`n`$ is the Salem degree. Take the axis of negative two-planes $`\Pi`$ spanned by a moving negative unit vector in the expanding plane and the negative fixed line. For a spacelike integral vector $`v`$ of norm $`q`$, the rational quadratic divisor $`Z(v)`$ upstairs consists of the planes contained in $`v^\perp`$. [Orthogonal-domain description of special divisors](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/converse6.pdf#page=13).

Normalize the metric so two planes at hyperbolic principal angles $`t_1,t_2`$ have distance $`(t_1^2+t_2^2)^{1/2}`$. Write $`s=-J(v_\Pi,v_\Pi)`$ for the squared length of the negative projection. The positive norm obtained by reversing the form on $`\Pi`$ satisfies
```math
 \mathop{\mathrm{dist}}(\Pi,Z(v))
     =\mathop{\mathrm{arsinh}}\sqrt{s/q},\qquad
 K_\Pi(v,v)=q+2s=q\cosh\!\big(2\,\mathop{\mathrm{dist}}(\Pi,Z(v))\big).
```
For $`s>0`$ put $`r=v_\Pi/\sqrt s`$ and $`u=(v-v_\Pi)/\sqrt{q+s}`$. Replace $`r`$ in the plane by $`\cosh(t)r+\sinh(t)u`$, with $`\tanh(t)=\sqrt{s/(q+s)}`$. The other negative basis vector stays fixed and the new plane lies in $`v^\perp`$, giving the upper bound. Conversely, for any plane $`\Pi'\subset v^\perp`$ the projection of $`r`$ to the positive space $`(\Pi')^\perp`$ has norm at least $`|J(r,v)|/\sqrt q=\sqrt{s/q}`$. In principal-angle coordinates its norm is at most $`\sinh(\max(t_1,t_2))`$: the two negative basis vectors project to orthogonal positive vectors of lengths $`\sinh(t_1),\sinh(t_2)`$. This proves the lower bound. For $`s=0`$ the original plane lies in the divisor.

The isometry is normal for $`K_\Pi`$ along the axis: its two null eigenlines are orthogonal for the positive metric, the compact rotation blocks are orthogonal and the two extra lines are eigenspaces. The spectral projection argument for the Lorentz case bounds the total absolute weight of $`J(v,g^jv)`$ by $`K_\Pi(v,v)`$. Every $`v`$ with a nonzero Salem projection yields all $`n`$ Salem atoms, with at most two additional torsion atoms. Consequently, along any hypothetical sequence $`h=\log\lambda\to0`$, the distance of this entire axis from every such marked divisor of polynomially bounded $`q`$ is $`\gg h^{-1/3}\log(1/h)`$. This applies in particular to $`v=(g-I)e`$ for the marked cusp $`e`$ of the universal construction: the unit pairing gives norm two and cyclicity gives nonzero Salem projection. A divisor lift within $`O(\log(1/h))`$ of this geodesic at polynomial norm would have to come entirely from the two finite-order lines. Detecting an active divisor within that distance uniformly in $`n`$ would prove the Salem gap.
