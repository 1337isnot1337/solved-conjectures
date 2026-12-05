# The degree cost of cancelling short traces by roots of unity

Let $`P`$ be a monic integral polynomial, with roots counted with multiplicity. Multiplying $`P`$ by cyclotomic factors preserves Mahler measure. To obtain a gap after its leading term one must cancel the sums of powers of its roots. The minimum degree of this correction grows at the exponential rate of the largest root modulus. For the alternating traces of the full exterior algebra, the same operation instead measures the complete Mahler measure. The finite-length comparison below has constants independent of dimension.

## A sharp positive-matrix obstruction for Salem polynomials

Let $`S`$ be the minimal polynomial of a Salem number $`\lambda=e^h`$. Let $`D_S(L)`$ be the smallest total degree of a cyclotomic multiple $`P=SC`$ whose first $`L`$ coefficients after the leading term vanish. Here and below a cyclotomic multiple means that $`C`$ is a product of cyclotomic polynomials with nonnegative multiplicities. Equivalently the first $`L`$ power sums vanish by Newton's identities, taking missing coefficients to be zero. Then
```math
 D_S(L)\ \ge\ L+1+\frac{\sinh((L+1)h)}{\sinh h},
 \qquad
 \limsup_{L\to\infty}\frac{D_S(L)}{\lambda^{L+1}}\le\frac1{\lambda-1}.
 \tag{1}
```
In particular the ratio of the explicit upper and lower asymptotic constants is $`1+\lambda^{-1}`$. This comparison is for each fixed $`\lambda`$.

Indeed all roots of the multiple other than $`\lambda,\lambda^{-1}`$ lie on the circle. Their positive Gram matrix on frequencies $`0,\ldots,L`$ is
```math
 D I-u v^{\mathsf T}-v u^{\mathsf T},\qquad
 u_j=\lambda^j,\quad v_j=\lambda^{-j}.
```
It has diagonal $`D-2`$ and the prescribed off-diagonal power sums. The largest eigenvalue of the subtracted matrix is $`u\cdot v+\|u\|_2\|v\|_2`$. Summing the geometric progressions proves (1)'s first assertion. It is sharp for the relaxed problem in which the compact part is any positive measure with the prescribed moments. At equality the Toeplitz matrix is positive semidefinite. Realize it by Gram vectors $`v_0,\ldots,v_L`$. The map $`v_j\mapsto v_{j+1}`$ on the first $`L`$ vectors is well defined and isometric by Toeplitz invariance. Extend it to a unitary on their full span. The spectral measure of $`v_0`$ supplies the compact moments. This argument does not impose integrality or cyclotomic support.

For a fixed ceiling $`1<B<2`$ one obtains a restriction even when **one additional coefficient** is permitted in the leading gap. If $`\lambda\le B`$ and the leading length-$`L`$ window of a degree-$`D`$ cyclotomic multiple has at most one nonzero coefficient after the monic term, then
```math
 L\le 2+\frac{\log(C_B D)}{\log\lambda}.                              \tag{2}
```
To see this, write the reciprocal power series through degree $`L`$ as $`1+cX^s`$ if the extra term exists. For $`1\le j\le L`$ its power sum is zero when $`s\nmid j`$, and equals $`s(-c)^{j/s}`$ otherwise, by logarithmic differentiation. If $`s\ge2`$, at least one of the last two indices is not divisible by $`s`$, hence $`\lambda^{L-1}\le D`$ for $`L\ge2`$. The case without an extra term follows from any index. For $`s=1`$ and $`c>0`$ take an odd index among the last two, where the power sum is negative. For $`c=-1`$ its magnitude is one. In these cases the $`D-2`$ circle roots give the claimed bound immediately. Finally for $`c\le-2`$ we have $`2^L\le B^L+D`$. For $`L`$ above a constant depending only on $`B`$ this gives $`2^L\le2D`$, proving (2). The small $`L`$ range is absorbed in $`C_B`$.

Dobrowolski's height bound applied to the minimal degree $`d\le D`$ bounds (2) by $`O_B((\log D)^4/(\log\log D)^3)`$ for large $`D`$. The monotonic decrease of $`\log\log d/\log d`$ at large $`d`$, and the finitely many small degrees, allow $`D`$ in place of $`d`$. In particular, pure Salem spectra with arbitrary cyclotomic padding cannot have two leading terms followed by a vacant interval of length proportional to the padded degree as that degree tends to infinity. For the reciprocal specialization $`X^b+X^{-b}+H(X^a)`$, with $`H`$ symmetric of width $`w\ge1`$ and coprime $`a,b`$, the first $`a-1`$ positions after the leading term contain at most one additional coefficient: the block exponents are spaced by $`a`$ and only one of the two outside terms can intervene there. Here $`a\ge2`$ excludes a coincidence at the outermost degree $`aw=b`$. Thus (2) bounds $`a`$ as well. If $`b>aw`$ the completely vacant leading interval has length $`b-aw-1`$. These restrictions apply even if the Salem factor is only a small part of the total degree. [Dobrowolski's bound](https://doi.org/10.4064/aa-34-4-391-401). [Gap for widening blocks and its specialization hypotheses](a-uniform-gap-for-widening-reciprocal-blocks.md).

## From a finite trace sequence to an integral finite-order correction

Suppose $`s_j`$ is the difference of the power sums of two monic integral polynomials. Either polynomial may have degree zero. Let $`\Delta_s(L)`$ be the minimum degree of a product of cyclotomic polynomials whose root power sums at $`j=1,\ldots,L`$ equal $`-s_j`$. Put $`K_L=\max_{1\le j\le L}|s_j|`$. Then
```math
 K_L\ \le\ \Delta_s(L)\ \le\ L(1+\log L)^2 K_L.                         \tag{3}
```
The degrees count actual roots of unity, with ordinary nonnegative multiplicities. They are also the dimensions of finite-order integral matrices, by taking direct sums of cyclotomic companion matrices.

Write the quotient of the two normalized reciprocal polynomials as a formal product $`\prod_{j\ge1}(1-X^j)^{e_j}`$ with $`e_j\in\mathbb Z`$. Cancelling its coefficients in ascending order proves integrality of these exponents, and the logarithmic derivative gives $`j e_j=\sum_{d\mid j}\mu(d)s_{j/d}`$. For $`j\le L`$ with $`e_j<0`$, multiply by $`(1-X^j)^{-e_j}`$. For $`e_j>0`$, use the polynomial
```math
 \left(\frac{1-X^{j(\lfloor L/j\rfloor+1)}}{1-X^j}\right)^{e_j}.
```
These factors are normalized reciprocal polynomials of cyclotomic products, including the normalized factor $`1-X`$ for the root one. They cancel the Euler exponents through $`L`$. For each $`j`$ their degree costs at most $`j\lfloor L/j\rfloor |e_j|`$. Since $`j|e_j|\le \tau(j)K_L`$, summing costs at most $`LK_L\sum_{j\le L}\tau(j)/j\le L(1+\log L)^2K_L`$. Every correction of degree $`d'`$ has power sums of absolute value at most $`d'`$, giving the lower bound.

For a fixed Salem polynomial, $`je_j=\lambda^j+O_S(\tau(j)(1+\lambda^{j/2}))`$ and hence $`e_j>0`$ eventually. The contribution to the construction from $`j\le L/2`$ is $`O_S(L^3\lambda^{L/2})`$. For $`L/2<j\le L`$, at large $`L`$ the cost is exactly $`je_j`$. Their sum is $`\lambda^{L+1}/(\lambda-1)+O_S(L^3\lambda^{L/2})`$. Adding the fixed original degree proves the upper bound in (1). An even multiplicity at the root one can also be obtained, if a reciprocal polynomial with positive constant term is required, by adding $`1-X^{L+1}`$ once in normalized reciprocal coordinates. Its initial $`L`$ power sums vanish.

For any fixed monic $`P`$ of house $`R>1`$ (largest root modulus), applying (3) to its ordinary power sums gives
```math
 \lim_{L\to\infty} L^{-1}\log\Delta_s(L)=\log R.                         \tag{4}
```
Indeed, for any nonzero exponential sum $`s_j=\sum_z a_z z^j`$ over distinct nonzero bases, of largest active modulus $`R>1`$, one has $`K_L\asymp_s R^L`$. For the lower bound take the $`t`$ distinct bases of modulus $`R`$ and the consecutive rows $`L,L-1,\ldots,L-t+1`$. The matrix of inverse powers of these bases is a fixed invertible Vandermonde matrix. Its product with the vector $`(a_z z^L)_{|z|=R}`$ has maximum entry $`\gg_s R^L`$, while all lower moduli contribute $`o_s(R^L)`$. The upper bound is immediate. In fact the preceding Euler construction always gives $`\Delta_s(L)=O_s(R^L)`$: for $`j>L/2`$ the cost is at most $`|s_j|+\tau(j)K_{\lfloor L/2\rfloor}`$, and smaller $`j`$ contribute only a polynomial in $`L`$ times $`K_{\lfloor L/2\rfloor}`$. Thus $`\Delta_s(L)\asymp_s R^L`$.

## How many expanding roots a long vacant interval requires

Let $`P`$ now be any degree-$`D`$ monic integral polynomial with $`r\ge1`$ exterior roots and $`L`$ initial vanishing power sums. For every positive $`m`$ with $`mr\le L`$,
```math
 M(P)^m\le \binom{D-1}{r}.                                               \tag{6}
```
Indeed, raise all roots to the $`m`$th power. Through degree $`r`$ their normalized reciprocal polynomial equals one. The product belonging to the $`r`$ exterior roots therefore agrees, through degree $`r`$, with the reciprocal formal series of the product belonging to the other $`D-r`$ roots. Its coefficient in degree $`r`$ on the exterior side has magnitude $`M(P)^m`$. On the other side it is a sum of $`\binom{D-1}{r}`$ monomials, each of modulus at most one. If $`r=D`$, a vanishing window with $`L\ge r`$ is impossible by the same argument.

For large $`D`$, any such polynomial with $`L\ge1`$ and $`M(P)>1`$ necessarily has
```math
 r\gg \sqrt L\,\frac{(\log\log D)^{3/2}}{(\log D)^2}.
```
When $`L\ge2r`$, choose $`m=\lfloor L/r\rfloor\ge L/(2r)`$ and use $`\log\binom{D-1}{r}\le r\log(eD/r)`$. Apply Dobrowolski's lower bound to one irreducible factor of positive logarithmic measure, whose degree is at most $`D`$. The case $`L<2r`$ already satisfies the inequality. If all exterior roots are **real**, an even power $`k=2\lfloor L/2\rfloor`$ gives a stronger bound as soon as $`L\ge2`$. The exterior contributions are positive and the others have aggregate modulus at most $`D-r`$. By arithmetic-geometric mean,
```math
 r M(P)^{k/r}\le D-r .
```
For $`L\ge2`$ this yields $`r\gg L(\log\log D)^3/(\log D)^4`$. These lower bounds still apply with arbitrary cyclotomic factors. They also hold, with $`2D`$ in place of $`D`$ inside the logarithms, if the leading length-$`L`$ window has one extra coefficient of absolute value one and $`L\le D`$. Indeed its normalized reciprocal prefix is a binomial $`1\pm X^s`$. Multiply by the geometric series with ratio $`\mp X^s`$ through degree $`s\lfloor L/s\rfloor`$. Its numerator after multiplication is $`1-(\mp X^s)^{\lfloor L/s\rfloor+1}`$, hence every zero of the correcting polynomial is a root of unity. This costs at most $`L`$ in degree and leaves the first $`L`$ power sums zero.

## Recovering the full Mahler measure through exterior powers

Take an integral square matrix $`A`$ with no root-of-unity eigenvalues and with monic characteristic polynomial $`P`$ of positive logarithmic Mahler measure $`h`$. The alternating trace on the exterior algebra is the integer
```math
 s_j=\sum_{k=0}^{\deg P}(-1)^k\mathop{\mathrm{tr}}\!\left((\bigwedge^k A)^j\right)
     =\det(I-A^j).
```
This is a difference of genuine integral power sums. Its largest active exponential modulus is exactly $`e^h`$. Indeed in the determinant expansion a term of this modulus uses every expanding eigenvalue, no contracting eigenvalue, and an arbitrary subset of the unit-modulus eigenvalues. Their contribution, after factoring out the expanding product to the $`j`$th power with the overall sign $`(-1)^{\#\{|\alpha|>1\}}`$, contains $`\prod_{|\alpha|=1}(1-\alpha^j)`$. It is nonzero at $`j=1`$, so grouping equal exponential bases cannot annihilate all leading coefficients. Equation (4) now gives
```math
 \Delta_s(L)\asymp_A M(P)^L,\qquad
 \max_{j\le L} |\det(I-A^j)|\ \le\ \Delta_s(L)
 \ \le\ L(1+\log L)^2\max_{j\le L}|\det(I-A^j)| .                        \tag{5}
```
The constants in the finite inequalities are universal. In particular the logarithm of the minimum correction differs from the logarithm of the largest observed fixed-point count by at most $`\log L+2\log(1+\log L)`$, independently of the matrix size. For an integral toral automorphism the absolute determinant is that fixed-point count.

At periods $`L`$ of size polynomial in $`n=\deg P`$, this multiplicative factor is $`e^{o(n)}`$ as $`n\to\infty`$. In particular an exponential-in-degree lower bound for finite-order correction at $`L=O(n)`$ would force an exponential fixed-point count by the same horizon, up to an $`o(n)`$ loss in its logarithm. The existing degree-uniform period estimate then gives the Mahler gap on the corresponding family. The fixed-polynomial growth law does not supply that degree-uniform lower bound. [Period of the first exponential fixed-point count](degree-uniform-average-of-cyclic-resultants.md#the-period-of-the-first-exponential-count).

For the quartic $`X^4-X^3-X^2-X+1`$, the construction gives total Salem degrees $`187,14269,1103494`$ at $`L=8,16,24`$. For the alternating exterior trace its **added** degrees are $`234,27768,2544048`$ at those same horizons. These are construction costs. They can be checked by Möbius inversion of the ordinary traces or the integer resultants $`\mathrm{Res}(P,X^j-1)`$ and multiplication of the correcting factors modulo $`X^{L+1}`$.

For any non-torsion toral automorphism the [short-window estimate](fixed-points-in-short-windows-and-the-sharp-salem-threshold.md#a-degree-uniform-short-window) strengthens the fixed-matrix asymptotic to $`\log\Delta_s(L)=Lh+O(n(1+h))`$ with an absolute implied constant, assuming no root-of-unity eigenvalues.
