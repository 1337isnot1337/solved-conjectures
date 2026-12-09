# Binary occupancy for Salem numbers from cyclotomic interlacing

Let $`P`$ be the minimal polynomial of a Salem number $`\beta`$. Write $`S_m(P)`$ for the binary sums on $`1,\beta,\ldots,\beta^{m-1}`$, and $`K_m(P)`$ for the number of points of $`\mathbb Z[\beta]`$ in their convex hull in $`\mathbb Z[\beta]\otimes\mathbb R`$. Fix $`B>1`$. In the following constructions, uniformly in the degree, the input polynomials and $`1<\beta\le B`$,
```math
 \int_0^1\log^+|P(e^{2\pi it})|\,dt\le C_B,\qquad
 |S_m(P)|\ge e^{-C_Bm}K_m(P)\quad(m\ge1).                         \tag{1}
```
Each such $`P`$ has a monic multiple with only cyclotomic cofactors and with both its number of terms and sum of absolute coefficients bounded in terms of $`B`$. Consequently $`\log M(P)\ge c_B>0`$ by Dobrowolski’s sparse polynomial bound. The implication from the angular integral in (1) to occupancy is the twisted circulant inequality. [Dobrowolski, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/83526). [Binary occupancy and the angular integral](how-binary-occupancy-in-one-interval-controls-mahler-measure.md).

* For a CC-interlacing pair, $`A,B_1\in\mathbb Z[z]`$ are coprime of equal positive degree with positive leading coefficients. Their roots are simple and lie on the unit circle, alternating in circular order. The denominator $`A`$ is monic. Take the Salem output of $`B_1/A=z-z^{-1}`$ in McKee–Smyth’s Theorem 3.1. Their numerator may be nonmonic.
* Include all Salem numbers of types I and II in their Theorem 7.3. Here $`P_0,Q_0`$ are monic and among the nonzero solutions of $`Q_0/P_0=2(z-1)/(z+1)`$ the nontorsion ones are precisely $`\beta`$ and its conjugates. In type I the pair is CC. In type II, $`P_0`$ is reciprocal with one positive reciprocal pair off the circle and its other roots on it. The antireciprocal $`Q_0`$ has only circle roots and is divisible by $`z^2-1`$. The roots alternate on the circle punctured at $`1`$. They are simple except that $`1`$ may occur three times in $`Q_0`$. The proof also covers monic CS pairs producing a Salem number by their Theorem 5.1.

The Beukers–Heckman classification of interlacing cyclotomic pairs covers both-monic CC pairs. The one-monic assertion above allows a numerator with noncyclotomic roots on the circle. Types III and IV in the general classification have a nontorsion pair of poles. [McKee and Smyth, §§2–3 and Theorems 5.1, 7.3](https://doi.org/10.4153/CJM-2011-051-2). [Classification of cyclotomic pairs, Theorem 1](https://doi.org/10.2478/s11533-013-0209-9).

## A positive Fourier sequence on a finite cyclic group

In the first case set $`U=B_1/A`$, with leading ratio $`c>0`$. One polynomial is reciprocal and the other antireciprocal. On the circle $`U`$ is purely imaginary away from its poles, so $`w_\zeta=\mathop{\mathrm{Res}}_{z=\zeta}U/(2\zeta)`$ is real. The real function $`-iU(e^{it})`$ has principal part $`-2w_\zeta/(t-\arg\zeta)`$. One zero between consecutive poles gives the same sign to their weights. Subtracting their principal parts leaves a constant, which vanishes by inversion since conjugate poles have equal weights. Thus
```math
 U(z)=\sum_\zeta w_\zeta\frac{z+\zeta}{z-\zeta},\qquad
 \sum_\zeta w_\zeta=c,\qquad w_\zeta>0 .                           \tag{2}
```
For $`r>1`$, the real part at $`r`$ sums $`w_\zeta(r^2-1)/|r-\zeta|^2`$. At $`U(\beta)=\beta-\beta^{-1}`$ this gives $`c\le(\beta+1)^2/\beta`$. In type I use $`U=Q_0/P_0`$ directly, with $`c=1`$.

All poles are roots of unity by monicity and Kronecker’s theorem. Let $`q`$ be a common period. On $`\mathbb Z/q\mathbb Z`$ the function $`f(j)=2\sum w_\zeta\zeta^j`$ is integer-valued. For $`j\ge1`$ these are the coefficients of $`z^{-j}`$ in the expansion of $`U`$ at infinity, which are integral by monic division. Periodicity includes $`j=0`$. Its Fourier algebra norm is $`2c`$ by (2). Sanders’s integer-valued idempotent theorem writes $`f`$ as a signed sum of at most $`L_B`$ indicators of residue classes, uniformly in $`q`$. A class $`j\equiv r\pmod m`$, $`1\le r\le m`$, contributes $`z^{m-r}/(z^m-1)`$ on summing $`z^{-j}`$ over $`j\ge1`$. Thus $`U=c+\sum_{i=1}^L\epsilon_i z^{m_i-r_i}/(z^{m_i}-1)`$, $`L\le L_B`$. [Sanders, Theorem 1.1](https://doi.org/10.1007/s00041-020-09732-y).

Put $`D=\prod_i(z^{m_i}-1)`$. The reduced denominator divides $`D`$ and $`N=DU`$ is integral with sum of absolute coefficients at most $`2^L(c+L)`$. Clear the first equation as $`(z^2-1)D-zN`$, and the type-I equation as $`2(z-1)D-(z+1)N`$. Both are monic, have bounded coefficient sum in terms of $`B`$, and introduce only torsion roots or an initial monomial. The nontorsion root $`\beta`$ is simple. Indeed let $`u=r+r^{-1}`$ for $`r>1`$. Then $`U(r)/(r-r^{-1})=\sum w_\zeta/(u-2\mathop{\mathrm{Re}}\zeta)`$ strictly decreases in $`u`$. The ratio $`U(r)/[(r-1)/(r+1)]`$ is $`\sum w_\zeta(u+2)/(u-2\mathop{\mathrm{Re}}\zeta)`$, with strictly negative derivative unless all poles equal $`-1`$, which gives the constant $`1`$ in type I. The trimmed polynomial is therefore $`P`$ times a product of cyclotomic polynomials.

## The monic CS case

For a monic CS pair set
```math
 V(z)=(2-z-z^{-1})P_0(z)/Q_0(z)+(z-z^{-1}).                        \tag{3}
```
The terms at infinity cancel by monicity and those at zero by inversion symmetry. The reduced numerator is integral and its monic denominator divides $`Q_0`$, by clearing $`zQ_0`$ and cancelling monic factors. At all poles $`\zeta\ne1`$ of $`P_0/Q_0`$ the weights have the same sign by interlacing on the punctured circle. At $`-1`$ that sign is positive, since $`P_0(-1)>0`$ and $`Q_0'(-1)<0`$ by real factorization. Multiplication by $`2-z-z^{-1}`$ multiplies these weights by $`|1-\zeta|^2`$. A simple pole at $`1`$ is removed. A triple pole leaves weight $`-P_0(1)/(2[Q_0/(z-1)^3](1))>0`$, since the positive reciprocal pair gives $`P_0(1)<0`$ and the denominator factor is positive there. Thus (2) holds for $`V`$. On each arc between consecutive poles, $`-iV(e^{it})`$ is a sum of negative cotangents with positive weights. It increases from negative to positive infinity and has one simple zero. The reduced quotient is therefore CC.

Away from $`0,1,-1`$ and the poles, the type-II equation is equivalent to $`2V=z-z^{-1}`$. Apply the first construction with $`U=2V`$. In Theorem 5.1 the equation $`Q_0/P_0=z-z^{-1}`$ becomes $`V=z-z^{-1}-(z-1)/(z+1)`$. Its positive weights again have total at most $`(\beta+1)^2/\beta`$. For the compressed $`V=N/D`$, clearing $`z(z+1)`$ gives the monic polynomial $`[(z^2-1)(z+1)-z(z-1)]D-z(z+1)N`$ with bounded coefficient sum. All added nonzero roots are torsion. The positive root $`\beta`$ is simple since $`V(r)/(r-r^{-1})`$ strictly decreases in $`u`$, while the required value $`1-1/(u+2)`$ strictly increases.

## The full cyclotomic factor of a sparse polynomial

For an integer polynomial $`G`$ of at most $`s`$ terms with nonzero constant, let $`C`$ be its entire monic cyclotomic factor, with multiplicities. Then
```math
 \int_0^1\big|\log|C(e^{2\pi it})|\big|\,dt\le C_s .                \tag{4}
```
Write the terms as $`a_i z^{n_i}`$. At a torsion zero partition the terms into minimal vanishing subsums. In each block choose a base index $`b`$. All $`z^{n_i-n_b}`$ belong to the roots of unity of order dividing $`\prod_{p\le s}p`$ by Mann’s theorem. Enumerate the partitions and all assignments of these ratios for which each block vanishes. Each compatible system of the power equations is a single coset of a finite group of roots of unity, since its kernel is determined by the gcd of its nonzero exponents. The number of cosets depends only on $`s`$. This describes the whole torsion zero set. [Mann, Theorem 1](https://doi.org/10.1112/S0025579300005210).

A nonzero root has multiplicity at most $`s-1`$ by the Vandermonde determinant on the exponents, using $`(z\,d/dz)^jG`$. The roots of multiplicity at least $`h`$ are the intersection of the zero sets of these derivatives for $`0\le j<h`$. Each nonzero derivative has at most $`s`$ terms and the same coset argument applies. Intersecting bounded unions gives another bounded union of cosets. Inclusion–exclusion on each layer expresses its logarithmic product as a bounded signed sum of $`\log|z^a-\xi|`$, since each nonempty coset intersection has polynomial $`z^a-\xi`$ with $`|\xi|=1`$. Each has absolute log integral equal to that of $`z-1`$ by Haar invariance. Summing the layers gives (4). Finally use the presentation $`G=PC`$ constructed above. The pointwise bound $`\log^+|P|\le\log\|G\|_1+|\log|C||`$ proves (1).
