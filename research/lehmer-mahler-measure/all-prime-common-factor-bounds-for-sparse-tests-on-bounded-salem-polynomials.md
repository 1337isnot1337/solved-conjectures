# All-prime common-factor bounds for sparse tests on bounded Salem polynomials

Fix an integer $`s\ge2`$. There exist a constant $`K_s`$ and an infinite sequence of Salem numbers $`\lambda`$ of unbounded degree $`d`$, with $`2<\lambda\le K_s`$, having the following property. Let $`P`$ be the minimal polynomial of $`\lambda`$, let $`p`$ be **any** rational prime, and let $`U\in\mathbb F_p[X]`$ be nonzero with at most $`s`$ terms in exponent width $`E`$. Then
```math
      \deg\gcd(\bar P,U)\ \ll_s
             \min\!\left(d,\;1+d(E/d^2)^{1/s}\right).                 \tag{1}
```
The same bound holds for the dimension of the kernel of multiplication by $`U(\bar\lambda)`$ on $`O_{\mathbb Q(\lambda)}/p`$. In particular the maximum common-factor degree is $`O_{s,C}(d^{1-1/s})`$ in every window of width $`Cd`$. A test detecting a fixed positive fraction of a reduction requires width of order at least $`d^2`$, even when the test and prime are selected after seeing $`P`$. Repeated factors count with their multiplicities, including at ramified primes.

The family depends on $`s`$ and has bounded total Mahler measure. Its Salem numbers actually converge to an integer greater than two. Consequently bounded total measure and Salem signature alone cannot force a fixed sparse test of positive density in a linear-width window. Whether total measure tending to one forces such a test remains open. [Mahler gap from a positive-dimensional modular kernel](a-sparse-residue-operator-can-kill-only-a-vanishing-fraction-of-the-degree.md). The [earlier quadratic-width construction](short-power-lattices-at-all-primes-for-bounded-salem-units.md) excludes a relation on the entire maximal order and accommodates prescribed local places. Here we bound the fraction of the order on which a sparse relation can hold.

## A curve with the required components in every characteristic

Choose a power $`A=3^a`$ so large that $`M=A-10>s`$ and $`M\ge3`$. Put $`N=M^2+1`$, $`T=Y+Y^{-1}`$ and $`V=T^2(T-1)(T^2+2T+2)`$, of degree five in $`T`$. Use the reciprocal Laurent polynomials
```math
 \begin{aligned}
 G(X,Y)&=(X+X^{-1}-2)^N+V
 \\ &\quad+V^2\sum_{i=1}^M
       \left(X^{N-i^2}Y^i+X^{-(N-i^2)}Y^{-i}\right),
 \\ H(X,Y)&=G(X,Y)-D(Y^A+Y^{-A}).
 \end{aligned}
```
Here $`D`$ is a power of six strictly larger than $`2\|G\|_1+2`$, with $`\|G\|_1`$ the sum of the absolute values of its integer coefficients. Both extreme $`X`$-coefficients of $`G`$ and $`H`$, at exponents $`\pm N`$, are one. The coefficient of $`Y^A`$ in $`H`$ is $`X-D`$.

Over every algebraically closed field of characteristic $`p`$ the curve $`H=0`$ in the two-dimensional torus is irreducible. Indeed $`X^NH`$ is monic of degree $`2N`$ in $`X`$, so has no vertical content in the Laurent coefficient ring in $`Y`$. In characteristic zero or $`p\ne2,3`$, take $`y_0`$ of order four. Then $`T(y_0)=0`$, $`V`$ has a double zero there and $`y_0^A+y_0^{-A}=0`$. Hence
```math
        X^NH(X,y_0)=(X-1)^{2N},\qquad
        \partial_Y H(1,y_0)=-2DA y_0^{A-1}\ne0 .                    \tag{2}
```
At $`p=2`$ or $`3`$ the term carrying $`D`$ vanishes. At two use $`T_0=1`$, and at three use either root of $`T^2+2T+2`$. In both cases $`T_0`$ is a simple root of $`V`$ distinct from $`\pm2`$ in that field. Take $`y_0+y_0^{-1}=T_0`$. The first identity in (2) persists; the derivative is now $`V'(T_0)(1-y_0^{-2})\ne0`$, since the other correction contains $`V^2`$. After replacing $`X`$ by $`X+1`$ in $`X^NH`$, the polynomial is Eisenstein at $`Y-y_0`$. Gauss's lemma proves the assertion over the Laurent ring.

In every characteristic $`H`$ has at least $`M`$ vertices in its Newton polygon. For $`1\le i\le M`$, the exponent $`(N-i^2,i+10)`$ has coefficient one and uniquely maximizes $`x+2iy`$. Among the positive summands indexed by $`k`$, their maximal weights are $`N-k^2+2i(k+10)`$; the difference from the weight at $`i`$ is $`(k-i)^2`$. Each inverse summand has strictly negative $`X`$-exponent and $`Y`$-exponent at most nine. The pure $`X`$ terms have weight at most $`N`$, the $`V`$ term at most $`10i`$, and the highest pure $`Y`$ term has weight $`2iA`$, short by $`(M-i)^2+1`$. These comparisons include both endpoints of the exposed chain.

## Irreducible Salem sections of the curve

For all sufficiently large $`j`$ the extreme exponents of $`H(X,X^j)`$ are $`\pm m`$, $`m=Aj+1`$, with coefficient one. The polynomial $`P_j(X)=X^mH(X,X^j)`$ is monic reciprocal. On the unit circle at $`X=\exp(i\ell\pi/(Aj))`$, $`0\le\ell\le Aj`$, the real value of $`H(X,X^j)`$ has the sign of $`-(-1)^\ell`$. This follows from $`\lvert G(X,X^j)\rvert\le\|G\|_1`$. The monic degree-$`m`$ polynomial in $`X+X^{-1}`$ representing $`H(X,X^j)`$ therefore has $`m-1`$ distinct roots in $`(-2,2)`$ and one above two, since its value at two is negative. The specialization has exactly one expanding root $`\lambda_j>1`$, one inverse and $`2m-2`$ simple roots on the circle. For each fixed real $`X>1`$ the value $`X^{-Aj}H(X,X^j)`$ converges to $`X-D`$. Testing on both sides of $`D`$ gives $`\lambda_j\to D`$.

One explicit dyadic progression removes every cyclotomic factor. A torsion pair $`(\zeta,\nu)`$ with $`H(\zeta,\nu)=0`$ satisfies $`\nu^{2A}=-1`$: every conjugate of the algebraic integer $`\nu^A+\nu^{-A}`$ has modulus at most $`\|G\|_1/D<1`$, so the integer vanishes. Thus the order of $`\nu`$ divides $`4A`$ and has 2-part four. The equation $`\zeta^NG(\zeta,\nu)=0`$ is monic of degree $`2N`$ over $`\mathbb Q(\nu)`$, giving
```math
             \varphi(\mathop{\mathrm{ord}}(\zeta))\le2N\varphi(4A).
```
Choose $`2^e>2N\varphi(4A)`$ and restrict to $`j`$ divisible by $`2^e`$. If $`\nu=\zeta^j`$, its 2-part forces $`2^{e+2}`$ to divide the order of $`\zeta`$, contrary to the displayed inequality. The specialization is now irreducible: any factor other than the one containing $`\lambda_j`$ would be monic integral with unit constant and all roots in the closed unit disk, hence cyclotomic by Kronecker's theorem. This proves the claimed Salem property with $`d=2Aj+2`$ throughout the progression after its initial terms.

## Simultaneous exponent approximation and the resultant

Fix $`p`$ and work over its algebraic closure. For every $`k\ge1`$, each irreducible component of $`H(X^k,Y^k)`$ has the same polygon edge directions as $`H`$. Write $`k=p^a m_0`$ with $`p\nmid m_0`$. The $`p`$-part just raises the polynomial to a power because the coefficients are in $`\mathbb F_p`$. For the remaining finite torus map $`(X,Y)\mapsto(X^{m_0},Y^{m_0})`$, its deck group $`\mu_{m_0}^2`$ is transitive on each fiber and permutes the inverse-image components transitively. Indeed each component maps onto the irreducible curve, and above a point avoiding the images of their pairwise intersections any two components are related by a deck translation. Such translations preserve Newton polygons up to choice of a Laurent monomial unit. The polygon of a product is the Minkowski sum of the polygons, and that of the pulled-back polynomial is $`k`$ times the polygon of $`H`$. Thus each component has more than $`s`$ vertices. A Laurent polynomial with at most $`s`$ terms cannot be divisible by any one of them: adding a polygon in a planar Minkowski sum preserves every edge direction of a two-dimensional summand.

Remove the initial monomial from $`U`$; it is a unit at all roots of $`\bar P_j`$. For a positive integer $`Q`$ simultaneously approximate the at most $`s-1`$ nonzero exponents $`b`$ of $`U`$ divided by $`j`$. Partition the unit cube into $`Q^{s-1}`$ boxes and apply pigeonholing to the first $`Q^{s-1}+1`$ multiples of the exponent vector modulo one. We obtain $`1\le k\le Q^{s-1}`$ and nonnegative integers $`v_b`$ including $`v_0=0`$ such that $`\lvert kb-jv_b\rvert\le j/Q`$. Define
```math
                 R(X,Y)=\sum_b [X^b]U\ X^{kb-jv_b}Y^{v_b}.
```
It has at most $`s`$ terms, $`X`$-width at most $`2j/Q`$ and $`Y`$-width at most $`kE/j+1`$. Its specialization $`R(X,X^j)=U(X^k)`$ is nonzero, so it is coprime on the torus to $`H(X^k,Y^k)`$ by the polygon test. Clear Laurent monomial factors separately to obtain a nonzero resultant in $`Y`$. The Sylvester degree bound gives
```math
       \deg_X\mathop{\mathrm{Res}}_Y
          \le (2Nk)(kE/j+1)+(2Ak)(2j/Q).                              \tag{3}
```
The Bézout identity for the resultant can be specialized at $`Y=X^j`$. Up to a power of $`X`$, the gcd of $`P_j(X^k)`$ and $`U(X^k)`$ divides that resultant, with full multiplicities. The gcd degree is exactly $`k\deg\gcd(\bar P_j,U)`$, since substitution preserves a univariate Bézout identity after the common factor is removed. These arguments allow $`p\mid k`$.

Divide (3) by $`k`$. For $`1\le E\le j^2`$ take $`Q=\max(1,\lfloor(j^2/E)^{1/s}\rfloor)`$. This gives
```math
                \deg\gcd(\bar P_j,U)\ll_H 1+j(E/j^2)^{1/s}.
```
For $`E>j^2`$ use the degree $`d`$ itself; a one-term polynomial has zero gcd degree. Since $`d=2Aj+2`$, this proves (1). Simultaneous approximation of sparse exponents also occurs in finite-field bounds for roots in a fixed multiplicative group. Here the root set is cut out by a moving Salem specialization, with no prescribed residue-field size. [Kelley, *Roots of sparse polynomials over a finite field*](https://doi.org/10.1112/S1461157016000334).

## Multiplicities at primes of the index or discriminant

Let $`L_jH=(X\partial_X+jY\partial_Y)H`$. At every prime, the exposed consecutive sites have differences of logarithmic derivative weights $`j-(2i+1)`$. At two these are odd since $`j`$ is even; at any odd prime two successive differences cannot both vanish. Thus $`L_jH`$ is nonzero and is not a scalar multiple of $`H`$. Its support lies in the polygon of $`H`$, so any Laurent divisibility by the irreducible $`H`$ would force a scalar quotient. The two curves are coprime. Their $`Y`$-resultant has $`X`$-degree bounded only in terms of the fixed polygon, in every characteristic and independently of the coefficients $`j\bmod p`$. Upon specialization, $`L_jH`$ gives $`X`$ times the derivative of $`H(X,X^j)`$. Multiplication by the normalizing monomial $`X^m`$ changes the logarithmic derivative only by a multiple of $`P_j`$. Thus
```math
                      \deg\gcd(\bar P_j,X\bar P_j')=O_s(1).             \tag{4}
```

Multiplication by $`\bar\lambda_j`$ on the maximal order modulo $`p`$ has characteristic polynomial $`\bar P_j`$, since the integral multiplication matrix has this characteristic polynomial over $`\mathbb Q`$. For each monic irreducible residue factor $`D_0`$ of multiplicity $`a`$ in $`\bar P_j`$, the primary subspace has dimension $`a\deg D_0`$. If $`D_0\nmid U`$, the action of $`U`$ on it is invertible. If $`D_0\mid U`$, the contribution to the nullity exceeds the corresponding gcd degree by at most $`(a-1)\deg D_0`$. Summing these possible losses costs at most $`\deg\gcd(\bar P_j,X\bar P_j')`$, even for multiplicities divisible by $`p`$. Equations (1) and (4) prove the asserted full-order bound. [Exact special-fiber, power-substitution and repeated-root checks](verify_all_prime_sparse_common_factor.gp).
