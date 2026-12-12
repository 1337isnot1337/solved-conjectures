# Every reciprocal unit as a factor of a separated quadratic section

Let $`P`$ be a monic irreducible reciprocal integer polynomial of degree $`2d\ge4`$ and $`m(P)=L>0`$. Write $`R`$ for the maximum root modulus and $`h=\log R`$. For any prime $`N>2d+1`$ there is a monic, absolutely irreducible polynomial in $`Y`$ over $`\mathbb Q[X^{\pm1}]`$ of the form
```math
 F_N(X,Y)=Y^2-B_N(X)Y+1,\qquad
 B_N(X)=B_N(X^{-1})\in\mathbb Z[X^{\pm1}],\qquad
 \mathop{\mathrm{supp}}B_N\subseteq[1-d,d-1],
```
whose section $`S_N(T)=F_N(T,T^N)`$ is divisible by $`P(T)`$. The quadratic equation has monic outer coefficients equal to one, and the middle coefficients are determined uniquely by $`P,N`$ in the stated symmetric range. All logarithms below are natural.

For an absolute $`C`$ and $`Nh\ge1`$ the section satisfies
```math
 (N-d+1)h-Cd\le m(S_N)\le Nh+C d\big(\log(2d)+L\big).
```
In particular, a full factorwise gap even just for these quadratic sections with primes $`d^3<N<2d^3`$ would prove Lehmer's conjecture. Their complete measures have a uniform gap by the [growing-block theorem](a-mahler-gap-for-growing-blocks-in-arbitrary-reciprocal-signatures.md). For fixed $`P`$ the ratio $`m(P)/m(S_N)`$ tends to zero. The bound for the full section therefore gives no positive lower bound on the fraction carried by the specified factor.

## Constructing the quadratic equation

Write $`P(X)=X^d Q(X+X^{-1})`$ with $`Q`$ monic irreducible of degree $`d`$. For $`j>0`$, put $`D_j(z+z^{-1})=z^j+z^{-j}`$. Let $`C_N`$ be the remainder of $`D_N`$ modulo $`Q`$, which has integer coefficients since $`Q`$ is monic. Define $`B_N(X)=C_N(X+X^{-1})`$. Then for a root $`\alpha`$ of $`P`$,
```math
 B_N(\alpha)=\alpha^N+\alpha^{-N}.
```
This gives divisibility of the section and uniqueness of its symmetric middle block by the degree of $`Q`$.

The power $`\alpha^N`$ generates $`\mathbb Q(\alpha)`$. Indeed, put $`E=\mathbb Q(\alpha^N)`$, $`K=\mathbb Q(\alpha)`$ and $`e=[K:E]\le2d<N`$. Then $`\mathop{\mathrm{Norm}}_{K/E}(\alpha)^N=(\alpha^N)^e`$. Bézout for $`e,N`$ makes $`\alpha^N`$ an $`N`$th power in $`E`$. The quotient of $`\alpha`$ by that root belongs to $`K`$ and is an $`N`$th root of unity. A nontrivial one would give $`[K:\mathbb Q]\ge N-1>2d`$. Therefore $`K=E`$. In particular $`C_N`$ cannot be constant, since otherwise $`\alpha^N`$ would have degree at most two.

A root of the quadratic in $`\mathbb C(X)`$ and its inverse would both be integral over $`\mathbb C[X^{\pm1}]`$. This ring is integrally closed, and its units are $`cX^j`$. Thus a reducible quadratic would give $`B_N=cX^j+c^{-1}X^{-j}`$. Its symmetry and nonconstancy force $`c=\pm1`$, $`1\le |j|\le d-1`$. At $`\alpha`$ we would have $`\alpha^N+\alpha^{-N}=\pm(\alpha^j+\alpha^{-j})`$. The two roots of the associated reciprocal quadratic show that $`\alpha^N=\pm\alpha^{\pm j}`$, which would make $`\alpha`$ a root of unity. This proves absolute irreducibility.

## Size of the section and of its complementary factor

Write $`t_i=z_i+z_i^{-1}`$ for the $`d`$ distinct roots of $`Q`$, choosing $`|z_i|\ge1`$ in each reciprocal pair. Then $`\sum_i\log|z_i|=L`$. Expand $`C_N`$ in the integral monic basis $`1,D_1,\ldots,D_{d-1}`$. Its evaluation matrix at the $`t_i`$ has determinant equal up to sign to their Vandermonde determinant, whose squared modulus is the nonzero integer $`|\mathop{\mathrm{disc}}Q|\ge1`$. To bound a coefficient by Cramer's rule, expand the replacement column $`D_N(t_i)`$ in its determinant. Its entries have modulus at most $`2e^{Nh}`$. Each row of a complementary minor has Euclidean norm at most $`2\sqrt d\, |z_i|^{d-1}`$. Hadamard's inequality gives the coefficient bound
```math
 H(B_N)\le 2d\,e^{Nh}(2\sqrt d)^{d-1} e^{(d-1)L}.
```
Here $`H`$ is maximum coefficient modulus and the Chebyshev coefficients become precisely the Laurent coefficients. The section has at most $`2d+1`$ terms with disjoint end and middle supports, so $`m(S_N)\le\log((2d+1)\max(1,H(B_N)))`$ by the elementary circle supremum bound. This gives the stated upper estimate.

At an exterior root with $`|\alpha|=R`$, reverse triangle inequality gives $`|B_N(\alpha)|\ge R^N-R^{-N}`$, whereas the Laurent support gives $`|B_N(\alpha)|\le(2d-1)H(B_N)R^{d-1}`$. The sparse coefficient bound of Dobrowolski and Smyth yields $`m(S_N)\ge\log H(B_N)-(2d-1)\log2`$ since $`S_N`$ has at most $`2d+1`$ terms. For $`Nh\ge1`$, the factor $`1-R^{-2N}`$ is bounded below by an absolute positive constant, giving the stated lower estimate. [Dobrowolski and Smyth, Theorem 1](https://www.maths.ed.ac.uk/~chris/papers/Dobrowolski_Smyth_revision_submit0816.pdf).

For primes $`d^3<N<2d^3`$, which exist by Bertrand's postulate, the positive logarithmic measure of the specified factor excludes the zero-resultant case for $`F_N`$. Its positive torus measure transfers to the complete section as $`d\to\infty`$, since the middle width is $`2d-2=o(\sqrt N)`$. Bounded degrees already have a uniform gap for the irreducibles $`P`$ by finiteness at bounded measure. Conversely a lower bound for every positive-measure irreducible factor of these sections bounds every reciprocal $`P`$ of degree at least four. Quadratic reciprocal irreducibles are covered by finiteness at bounded measure, and Smyth's theorem covers the nonreciprocal case. [Even-degree reduction](forcing-even-degree-in-lehmers-problem.md).

There is also a height restriction on the factorwise question. Along any hypothetical sequence $`L\to0`$, the degrees tend to infinity and $`h\le L`$. The bound on $`H(B_N)`$ gives $`\log H(B_N)/N\to0`$ for the preceding prime window. Moreover the [house–measure inequality](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md) applied in degree $`2d`$ gives $`(6+20d h)L\ge1`$. In particular $`dh\to\infty`$, and both error bounds for $`m(S_N)`$ are $`o(Nh)`$. Hence
```math
 m(S_N/P)=(1+o(1))Nh,\qquad
 \frac{m(P)}{m(S_N)}\longrightarrow0 .
```
It would therefore suffice to rule out irreducible factors tending to measure one even along these sections with subexponential coefficient heights. The total logarithmic measure of their complementary factors tends to infinity on such a sequence.

[Exact checks of the Frobenius comparisons and canonical sections](verify_growing_blocks_and_quadratic_sections.gp) include Salem, two real expanding roots, and two nonreal expanding roots.

## Isolating the prescribed factor by degree

Assume no quotient of two distinct roots of $`P`$ is a root of unity. For every fixed $`D\ge2d`$, **all sufficiently large $`N`$ have $`P`$ as their unique monic irreducible section factor of degree at most $`D`$, with multiplicity one**. This conclusion holds without requiring $`N`$ prime. The quadratic is absolutely irreducible for all sufficiently large primes as above.

First every root $`\gamma`$ of $`S_N`$ has modulus at most $`R+o_P(1)`$ as $`N\to\infty`$. For $`|\gamma|\ge1`$ use
```math
 |\gamma|^N\le 1+(2d-1)H(B_N)|\gamma|^{d-1},
 \qquad H(B_N)\ll_P R^N .
```
This bounds $`|\gamma|^{N-d+1}`$ by $`1+(2d-1)H(B_N)`$. Since $`S_N`$ is monic with constant one, the bounded-degree factors are among finitely many monic integer polynomials, by the elementary symmetric coefficient bounds.

For a root $`\gamma`$ of any one of these candidates distinct from every root of $`P`$, put $`t=\gamma+\gamma^{-1}`$. Lagrange interpolation shows that the condition $`S_N(\gamma)=0`$ is
```math
 \gamma^N+\gamma^{-N}=\sum_{i=1}^d
      \left(\prod_{j\ne i}\frac{t-t_j}{t_i-t_j}\right)
      (z_i^N+z_i^{-N}).
```
Every displayed coefficient is nonzero, since $`t`$ is not a trace of $`P`$. The $`2d`$ bases on the right belong to distinct classes modulo roots of unity. The two bases on the left can meet at most two of these classes. As $`2d\ge4`$, at least one right-hand base occurs alone in its class. If equality held infinitely often, the Skolem–Mahler–Lech theorem would give an infinite arithmetic progression on which it held identically. Raising all bases to the common step of that progression leaves the singleton base distinct from all the others. After grouping the rest, the Vandermonde matrix on consecutive terms forces its nonzero coefficient to vanish. This contradiction eliminates each candidate after finitely many exponents. [Skolem–Mahler–Lech theorem, recurrence form](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D9C84E8CB2844B8570210A9F9CC896FF/S0008414X00002753a.pdf).

Finally take $`|z_i|=R`$. The derivative $`D_N'(t_i)=N(z_i^N-z_i^{-N})/(z_i-z_i^{-1})`$ has magnitude $`\gg_P N R^N`$. The derivative $`C_N'(t_i)`$ is $`O_P(R^N)`$ by differentiating the fixed Lagrange basis. Thus $`D_N-C_N`$ has a simple zero there for every sufficiently large $`N`$. Since $`z_i\ne\pm1`$, its reciprocal lift has a simple zero at $`z_i`$, proving the multiplicity assertion.

Every individual irreducible measure strictly between one and the plastic number has a representative satisfying the no-torsion-quotient hypothesis. In the conjugate orbit of an algebraic integer, group roots by whether their ratio is a root of unity. Galois acts transitively on classes of a common size; the product within a class represented by $`a`$ is a root of unity times that power of $`a`$. Products from distinct classes therefore have nontorsion ratios. They form a single conjugate orbit whose Mahler measure is the original one, since members of a class have equal modulus. Smyth gives reciprocity for the new representative, and the degree-two noncyclotomic reciprocal measures exceed the plastic number. Hence a full Lehmer proof would follow from a gap just for the **unique least-degree factor** in these separated monic quadratic sections, allowing arbitrarily large primes for each representative. A lower bound for the total section measure controls a different quantity, as the mass estimates show.

## An effective lower bound on all other factor degrees

There is a computable progression achieving isolation for every $`P`$, even with torsion ratios. For each fixed $`P`$ it gives explicit exponents $`N\to\infty`$ at which all other factors have degree greater than $`(1-o(1))\sqrt{\log_2 N}`$.

Choose $`T`$ with $`2^T>(3R)^{2d}`$. If $`C_d`$ is nonconstant, increase $`T`$ until at least one nonconstant coefficient survives modulo $`2^T`$. For $`D\ge2d`$ put
```math
 g_D=|\mathop{\mathrm{GL}}_D(\mathbb F_2)|
      =\prod_{j=0}^{D-1}(2^D-2^j),\qquad
 H_D=2^{T-1}g_D,\qquad N\equiv d\pmod{H_D}.
```
Every integral unit with a monic equation of degree at most $`D`$ and constant coefficient of absolute value one satisfies $`u^{H_D}\equiv1\bmod 2^T\mathbb Z[u]`$. Indeed multiplication by $`u`$ on the quotient by that equation is an integral invertible companion matrix. Embed its reduction into $`\mathop{\mathrm{GL}}_D(\mathbb F_2)`$ by adjoining an identity block. Its $`g_D`$th power is the identity modulo two. Each successive squaring gains at least one additional power of two by binomial expansion.

Apply this first in $`\mathbb Z[X]/P`$. It gives $`C_N(t)\equiv C_d(t)\bmod 2^T`$ at $`t=X+X^{-1}`$. This is a coefficient congruence: the reciprocal root ring is
```math
 \big(\mathbb Z[t]/Q(t)\big)[X]/(X^2-tX+1).
```
Indeed $`X^{-1}=t-X`$, and the resulting map onto $`\mathbb Z[X]/P`$ is surjective between free abelian groups of rank $`2d`$. The displayed quadratic algebra is free of rank two over the trace ring, also after reduction. As both remainders have degree less than $`d`$, their coefficients agree modulo $`2^T`$.

For every sufficiently large $`N`$, all candidate factors of degree $`e\le D`$ have house at most $`2R`$. Take a root $`\gamma`$ of any such factor of $`S_N`$. Applying the same matrix congruence in $`\mathbb Z[\gamma]`$ shows that $`S_N(\gamma)=0`$ is congruent to $`S_d(\gamma)=P(\gamma)`$ modulo $`2^T\mathbb Z[\gamma]`$, since $`D_d-C_d=Q`$. If $`P(\gamma)\ne0`$, its nonzero integer norm must have absolute value at least $`2^{Te}`$. On the other hand every difference between a conjugate of $`\gamma`$ and a root of $`P`$ has modulus at most $`3R`$, so that norm has absolute value at most $`(3R)^{2de}<2^{Te}`$. Hence the only candidate is $`P`$. The derivative bound proves simplicity for all sufficiently large $`N`$, with a computable threshold independent of $`D`$.

Finally take $`N=d+H_D`$. The product formula for $`g_D`$ gives $`\log_2 g_D=D^2+O(1)`$ since $`\prod_{i\ge1}(1-2^{-i})>0`$. This proves the degree estimate. When $`C_d`$ is nonconstant the progression ensures $`C_N`$ is nonconstant, which suffices for absolute irreducibility by the harmonic test. If $`C_d`$ were constant then $`P=X^{2d}-C_d X^d+1`$, whose positive measure is at least $`(3+\sqrt5)/2`$. Thus every small-measure input has an effective progression of absolutely irreducible quadratic equations. These exponents need not be prime.
