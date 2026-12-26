# The degree cost of an independent point in a repeated complex trace hull

Let $`\alpha`$ be a power-reduced nontorsion reciprocal algebraic unit of degree $`2n`$, and put $`H=\log M(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$ and $`E=\mathbb Q(\alpha)`$. For an algebraic number $`y`$ write $`K=F(y)`$ and $`d=[K:F]`$. In the list of embeddings of $`K`$ repeat the source trace $`x=\alpha^k+\alpha^{-k}`$ through its restricted embeddings. Assume the list for $`y`$ belongs to the real convex hull of all permutations of this repeated complex list. This is the common-matrix hull: real and imaginary parts are mixed with the same doubly stochastic matrix. It allows arbitrary relative degree and arbitrary signature of $`K`$. Write $`L=\log(12n)`$.

If $`y`$ is integral and the reciprocal lift $`\beta+\beta^{-1}=y`$ is multiplicatively independent of $`\alpha`$, then, for $`kH\le V`$ and $`d\le n`$,
```math
 d\gg_V \frac{n^{2/3}}{k H^2 L^{26}}.
 \tag{1}
```
For longer times set $`\rho=(e^{kH}-1)/n`$. Uniformly for $`0<\rho\le1`$ and large $`n`$, an independent integral lift requires
```math
 dH L^{26}\rho^{2/3}\gg1 \qquad(d\le n).
 \tag{2}
```
In particular, along any hypothetical sequence with $`H\to0`$, no bounded-degree extension provides an independent integral competitor at any bounded total time $`kH`$. At fixed relative degree and bounded $`H`$, (2) also excludes independence throughout $`e^{kH}\le n/L^{39+\varepsilon}`$ for each fixed $`\varepsilon>0`$. These conclusions hold at every trace, including zero.

There is always an independent *vertex* in some extension of degree at most $`n-1`$ over $`F`$ when $`n>1`$: take a conjugate of $`x`$ in a different inverse pair for $`\alpha^k`$. Its embeddings give exactly the same multiset, with repetitions. Its lift is independent because the two conjugate units have equal positive Weil height and distinct inverse pairs have no torsion quotient even after inversion. Thus (1) gives a lower bound for the least permissible extension degree at short times, while this upper bound concerns a permutation of the source. There is no conclusion that an independent interior *integer* must exist.

## How much Green function can a convex average gain?

For $`z=w+w^{-1}`$ define $`G(z)=|\log|w||`$. Write $`\mathbb E`$ for the normalized embedding average, repeating source lists as above. We prove
```math
 \mathbb E G(y)\ll_V kH n^{-2/3}\quad (kH\le V),
 \qquad \mathbb E G(y)\ll\rho^{2/3}\quad(0<\rho\le1).
 \tag{3}
```
The argument acts directly on numerical convex averages, before applying arithmetic.

For the $`n`$ inverse pairs put $`u_i=|\log|\alpha_i||`$, so $`\sum_i u_i=H`$. The function $`C(z)=\cosh G(z)=(|z-2|+|z+2|)/4`$ is convex. Apply it row by row to the common averaging matrix and sum its columns. Do the same for the absolute imaginary part. This gives
```math
 \mathbb E G(y)^2\le 2\mathbb E(C(y)-1)
 \le 2\mathbb E(\cosh(ku_i)-1)=:A^2,\qquad
 \mathbb E|\Im y|\le 2\mathbb E\sinh(ku_i)=:J.
 \tag{4}
```
In particular $`A^2\le2\rho`$ and $`J\le2\rho`$. When $`v=kH\le V`$, they satisfy the sharper bounds $`A^2\ll_V v^2/n`$ and $`J\ll_V v/n`$. These follow by summing $`(ku_i)^2`$ and $`ku_i`$ separately. [The ellipse identity and complex trace hull](the-real-and-imaginary-order-polytopes-of-complex-reciprocal-traces.md#integral-competitors-in-the-common-hull).

Write $`w_i=2\cos\theta_i`$ for the projection of each source pair onto the real interval, where $`\theta_i`$ is an argument of its powered lift. Then $`\mathbb E|\Re x_i-w_i|\le A^2`$. For $`v\le\log(2n)`$, the angular discrepancy of the full $`2n`$ projected roots is $`D\ll L/\sqrt n`$. Indeed the integral and separable minimal polynomial of $`\alpha^k`$ has all $`2n`$ powered roots by reduction. The reflected-root discriminant bound gives weighted squared Fourier mass $`O((L+v)/n)`$ up to frequency $`\lfloor\sqrt n\rfloor`$. Cauchy–Schwarz in Erdős–Turán costs $`O(\sqrt L)`$ and replacing reflected points by their phases through this cutoff costs $`O(v/\sqrt n)`$ by the total absolute log radius. Each $`w_i`$ occurs twice in the cosine list. [All-signature projected moment estimate](the-first-trace-hull-of-a-primitive-reciprocal-unit-in-every-signature.md#torsion-traces-in-every-signature).

For $`0<t\le1`$ let $`\delta_t`$ be the fraction of output labels with $`|\Re y|\ge 2-t`$. Test real majorization with the two positive parts at $`2-2t`$ and $`-2+2t`$. Each qualifying label contributes at least $`t`$. On the unit circle the supporting arcs have total length $`O(\sqrt t)`$, and each positive part is at most $`2t`$. Changing from $`w_i`$ to $`\Re x_i`$ costs $`O(A^2)`$ in the mean. Therefore
```math
 \delta_t\ll \sqrt t+D+A^2/t.
 \tag{5}
```
On this exceptional set Cauchy–Schwarz gives contribution at most $`A\sqrt{\delta_t}`$ to the full mean of $`G`$. Elsewhere write $`y=2\cosh G\cos\theta+2i\sinh G\sin\theta`$, choosing the root of larger modulus. From $`|\Re y|\le2-t`$ follows $`|\cos\theta|\le1-t/2`$, hence $`|\sin\theta|\gg\sqrt t`$ and $`G\ll |\Im y|/\sqrt t`$. Altogether,
```math
 \mathbb E G(y)\ll
 A\big(\sqrt t+D+A^2/t\big)^{1/2}+J/\sqrt t.
 \tag{6}
```
For $`v\le V`$ take $`t=n^{-2/3}`$. Then every term inside parentheses is $`O_V(n^{-1/3})`$ and (4) gives the first assertion of (3). For the second, put $`t=\rho^{2/3}`$. The degree-dependent lower bound $`H\gg L^{-3}`$ implies $`D=o(\rho^{1/3})`$ uniformly: $`\rho\ge H/n`$ and $`L^2n^{-1/6}\to0`$. Since $`A^2,J\ll\rho`$, (6) gives $`O(\rho^{2/3})`$. [Voutier's explicit height bound](https://doi.org/10.4064/aa-74-1-81-95).

## The extension degree, denominators and cyclotomic radicals

Let $`\mathfrak d(y)=\{b\in\mathcal O_K:by\in\mathcal O_K\}`$. The height identity for reciprocal roots reads
```math
 2h(\beta)=\frac{\log N\mathfrak d(y)}{nd}+\mathbb E G(y).
 \tag{7}
```
At a finite place the product of the two local positive parts of the root moduli is $`\max(1,|y|)`$, and at infinity its logarithm is $`G(y)`$. Averaging gives (7), including when the quadratic splits over $`K`$. The joint degree of $`\alpha,\beta`$ is at most $`4nd`$. For independent lifts, Pontreau's inequality and $`h(\alpha)=H/(2n)`$ give
```math
 dH\log^{26}(12nd)
 \left(\frac{\log N\mathfrak d(y)}{nd}+\mathbb E G(y)\right)
 \ge 4\cdot10^{-42}.
 \tag{8}
```
When $`d\le n`$, the logarithm here is at most $`2L`$. Substitution of (3) proves (1) and (2). The same formula gives a cost for fractional inputs. If $`kH\le V`$, $`d\le n`$ and $`d\le c_V n^{2/3}/(kH^2L^{26})`$ with sufficiently small $`c_V>0`$, independence requires $`\log N\mathfrak d(y)\gg n/(H L^{26})`$. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

In any range where independence is excluded, a further restriction holds if $`\mathrm{Tr}_{K/\mathbb Q}y\ne0`$ and $`\beta`$ is nontorsion:
```math
 E\subseteq\mathbb Q(\beta)\subseteq E\mathbb Q^{\mathrm{ab}},
 \qquad
 \beta=\frac{\mathrm{Tr}_{\mathbb Q(\beta)/E}\beta}
               {\zeta_1+\cdots+\zeta_m},\qquad m\le d .
 \tag{9}
```
Indeed $`\beta^p=\alpha^q`$ for nonzero integers $`p,q`$ after removing torsion, so $`E=\mathbb Q(\alpha^q)\subseteq\mathbb Q(\beta)`$ by power reduction. In particular $`F(y)\subseteq\mathbb Q(\beta)`$, of index at most two. Hence $`m=[\mathbb Q(\beta):E]\le d`$. The conjugates over $`E`$ are $`\beta\zeta_1,\ldots,\beta\zeta_m`$ for roots of unity $`\zeta_i`$. If their phase sum vanishes, the inverse phase sum vanishes as well by complex conjugation. Thus both relative power sums, and the absolute trace of $`y`$, are zero. Otherwise the displayed quotient proves (9). Its norm counterpart gives $`\beta^m\prod_i\zeta_i\in\mathcal O_E^\times`$. In particular, a radical extension with nonzero trace can only contribute through the cyclotomic compositum. This restriction does not assert that every such lift belongs to $`E`$.

For bounded $`H`$ in large degree the conductor in (9) is small. If $`h`$ is the order of the cyclic group generated by all $`\zeta_i`$, then $`\mathbb Q(\beta)\subseteq E(\zeta_h)`$. The splitting field over $`E`$ of the relative minimal polynomial of $`\beta`$ contains all these ratios, so $`[E(\zeta_h):E]\le m!`$. The abelian intersection $`B=E\cap\mathbb Q(\zeta_h)`$ satisfies $`[B:B\cap F]=[FB:F]\le2`$, using that $`B/\mathbb Q`$ is Galois. The field $`B\cap F`$ is a proper subfield of $`F`$: in this degree range $`F`$ has no nonidentity automorphism and cannot be abelian. The proper-subfield bound therefore gives
```math
 \varphi(h)\ll m!\,H^2 L^{26}.
```
Consequently, for every fixed bound on $`d`$ we have $`h\le L^{26+o(1)}`$, since $`h/\varphi(h)=h^{o(1)}`$. The bound for the conductor is joint over all phases of that competitor. [Proper-subfield estimate](the-first-trace-hull-of-a-primitive-reciprocal-unit-in-every-signature.md#torsion-traces-in-every-signature).

There is also a denominator bound for the exponent itself, including at trace zero. In the full unit group $`\mathcal O_E^\times`$ modulo torsion choose $`\gamma`$ primitive on the saturation of the line of $`\alpha`$, and write $`\alpha=\xi\gamma^a`$ with $`a>0`$. For a dependent lift, choose the root up to inversion so its height is a positive rational multiple $`r_0=h(\beta)/h(\alpha)`$ of the input height. Equivalently, its class modulo all roots of unity is $`r_0`$ times that of $`\alpha`$. The relative norm shows $`amr_0\in\mathbb Z`$, since it has class $`m`$ times that of $`\beta`$ and belongs to the saturated integral line in $`E`$. On an embedding of largest native radius the convex Bernstein ellipse forces $`r_0\le k`$, just as in the native field. Equality forces an actual conjugate trace by strict convexity of that ellipse. For a dependent lift this means the native algebraic value itself: every conjugate in a different inverse pair is independent by reduction. A competitor at strictly smaller slope thus has $`r_0\le k-1/(ad)`$. If $`\alpha`$ is primitive on the relative **norm-one** unit line then $`a\le2`$. Indeed relative inversion sends the class of $`\gamma`$ to its negative, and $`\gamma/\tau(\gamma)`$ is a norm-one unit of class twice this primitive generator, where $`\tau`$ is the nonidentity element of $`\mathrm{Gal}(E/F)`$.

This gives a field test for every point in the range of (1) or (2) where independence is excluded. At nonzero trace, $`F(y)/F`$ is itself abelian Galois: both $`E/F`$ and $`F(\zeta_h)/F`$ are abelian Galois, as is their compositum. A torsion trace also lies in an abelian extension. Thus an ambient extension with no nontrivial abelian subextension adds no nonzero-trace integers. In particular this applies to a nonnormal extension of prime degree.

At zero trace there remains an unconditional restriction for each dependent lift. Choose $`v>0`$ and $`w\ne0`$ with $`\beta^v=\alpha^w`$. The extension $`M=E(\mu_v,\beta)`$ is Galois over $`F`$: the two possible images of $`\alpha^w`$ are $`\alpha^{\pm w}`$, and $`M`$ contains all the roots of the two corresponding binomials. The quotient over the abelian base $`E(\mu_v)/F`$ has cyclic kernel, by the action $`\beta\mapsto\zeta\beta`$ for $`\zeta\in\mu_v`$. Hence the normal closure of $`F(y)/F`$ has **cyclic commutator subgroup**, as a quotient of this Galois group with cyclic derived subgroup. This includes torsion traces. In particular any extension with no nontrivial intermediate field whose normal closure has cyclic derived subgroup adds no integral point at any trace in this window. For example, in a bounded-degree extension with normal closure acting as $`S_b`$ or $`A_b`$ in its natural action, $`b\ge5`$, primitivity gives no proper intermediate field and the full normal closure has noncyclic derived subgroup. For a first power primitive on the relative unit line, its entire integral-point count in such an extension is therefore the [native count](the-first-trace-hull-of-a-primitive-reciprocal-unit-in-every-signature.md), also at trace zero. A native point is in the larger repeated hull exactly when it is in the original hull: average the mixing coefficients over both the input and output fibers to get a native doubly stochastic matrix, and in the other direction repeat a native mixing.

## Total Mahler measure on the whole division line

Suppose $`\alpha`$ is primitive modulo torsion on its relative norm-one unit line. Across **all finite extensions**, the positive logarithmic Mahler measures of reciprocal nontorsion numbers multiplicatively dependent on $`\alpha`$ are exactly
```math
 H,2H,3H,\ldots .
```
Indeed any dependent $`\beta`$ is already a unit since it has a nonzero power equal to a power of $`\alpha`$. Put $`m=[\mathbb Q(\beta):E]`$ and $`r_0=h(\beta)/h(\alpha)`$ as above, taking the inverse of $`\beta`$ if necessary. Then $`\log M(\beta)=mr_0H`$. If $`\beta`$ is reciprocal, its inversion automorphism on $`\mathbb Q(\beta)`$ restricts to the native relative involution on $`E`$, because it inverts $`\beta^v=\alpha^w`$ and $`\alpha^w`$ generates $`E`$. Functoriality of the norm sends $`N_{\mathbb Q(\beta)/E}\beta`$ to its inverse under this involution. Its class is $`mr_0`$ times the class of $`\alpha`$ modulo torsion. It belongs to the saturated relative norm-one line, so $`mr_0`$ is a positive integer by primitivity. All positive multiples occur through $`\alpha^j`$, which retain the native degree. This identifies the primitive coefficient even when the competitor has large degree or large torsion fibers. [Measure-preserving descent of torsion-ratio classes](one-short-unit-line-over-a-fixed-totally-real-field.md).

Consequently, if $`M(\alpha)`$ is below the plastic number, no dependent nontorsion lift of any signature can improve its measure: Smyth's lower bound handles all the nonreciprocal ones. At every repeated hull in the degree ranges excluding independence, **no integral point in the extension yields a smaller positive Mahler measure**. For bounded relative degree along a primitive sequence with $`H\to0`$, this holds at every bounded total time. If the competing unit is itself power-reduced, $`\mathbb Q(\beta)=\mathbb Q(\beta^v)=E`$. In the first hull $`r_0\le1`$, so its measure is at most the native one and Smyth forces reciprocity in the subplastic range. The norm calculation makes $`r_0`$ integral, and the strict-ellipse equality then gives exactly the native algebraic trace. [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169).

Every hypothetical sequence approaching one has power-reduced representatives primitive on their relative norm-one lines, with no greater positive measure. Thus the degree obstruction covers a full set of representatives for the Lehmer infimum. [Reduction to primitive representatives](the-first-trace-hull-of-a-primitive-reciprocal-unit-in-every-signature.md#the-finite-list-and-the-first-occurrence-of-a-trace).

## Sharpness of the geometric height bound

The order $`n^{-2/3}`$ in the first part of (3) occurs for actual integral source units with bounded positive measure. The extremizing outputs below are convex averages. They can be approximated with exact trace by fractional elements in a quadratic extension. The existence of an integral independent output at this threshold is open.

Use the Salem–Boyd sequence with seed polynomial $`X^2+2`$ and odd exponents tending to infinity. [Hironaka and Kin, Theorem 3.22](https://msp.org/agt/2006/6-2/agt-v6-n2-p10-p.pdf#page=28).

```math
 P_N(X)=X^N(X^2+2)+2X^2+1 .
```
Near each of $`\pm i\sqrt2`$ Rouché's theorem supplies one root at distance $`O(a^{-N})`$ for any fixed $`1<a<\sqrt2`$. On a circle of radius $`a^{-N}`$ around either point the first summand dominates uniformly for large $`N`$. There are no further outside roots: on the unit circle $`X^N(X^2+2)+u(2X^2+1)`$ for $`0\le u<1`$ has exactly $`N`$ inside by strict domination, so at $`u=1`$ at most two can remain outside. Reciprocity gives precisely two roots inside. The irreducible factor containing one exterior root contains its complex conjugate. Its constant is a unit, so it must contain an interior root and hence also its complex conjugate. It now coincides with its reciprocal factor by uniqueness of the exterior roots. All its remaining roots lie on the unit circle. The corresponding degree $`2n`$ tends to infinity by Northcott: a fixed limiting exterior root $`i\sqrt2`$ is not a unit. The measures tend to $`2`$.

If any two roots of this irreducible factor had torsion quotient, transitivity would give a nontrivial torsion partner for an exterior root. Its only possible partner is its complex conjugate. Their ratio differs from $`-1`$ by $`O(a^{-N})`$ and cannot equal $`-1`$, since at a purely imaginary site the two summands in $`P_N`$ are respectively purely imaginary and real, with no common zero. A root of unity of order $`h`$ and degree at most $`(N+2)^2`$ has $`h\le2(N+2)^4`$ by $`\varphi(h)\ge\sqrt{h/2}`$. Its distance to $`-1`$, when nonzero, is $`\gg1/h`$. This proves power reduction.

The trace field has one pair of nonreal embeddings (values tending to $`\pm i/\sqrt2`$) and $`n-2`$ real embeddings. The angular discrepancy estimate gives $`\asymp n^{2/3}`$ compact real traces within $`n^{-2/3}`$ of $`+2`$, since the relevant arcs have length comparable to $`n^{-1/3}`$. Pass to $`F(i)`$, of degree two over $`F`$ because $`F`$ has a real place. Each real source value now occurs at two conjugate sites. Pool one site above each of these selected real traces with one site carrying the positive imaginary trace; average the conjugate sites in a second pool and leave the rest fixed. This is a common doubly stochastic matrix on the repeated source, with output in the actual real Minkowski space of $`F(i)`$.

Each averaged site satisfies $`|2-\Re y|=O(n^{-2/3})`$ and $`|\Im y|\asymp n^{-2/3}`$. In (4) of the [ellipse calculation](the-real-and-imaginary-order-polytopes-of-complex-reciprocal-traces.md#integral-competitors-in-the-common-hull), rationalizing $`|y-2|-(2-\Re y)`$ gives $`\cosh G(y)-1\gg n^{-2/3}`$. Thus $`G(y)\gg n^{-1/3}`$ on a fraction $`\asymp n^{-1/3}`$ of the labels. This gives $`\mathbb E G(y)\gg n^{-2/3}`$, as claimed.

For the fractional approximation, the source is noncollinear as a planar list. Differences between permutations interchanging any two specified slots span the entire complex line of differences on these slots over the reals, since the available pairwise source differences span the plane. Hence the affine span of the full permutation hull is the fixed-complex-sum hyperplane. Averaging with the real embedding involution projects this onto the full native real trace hyperplane. A small perturbation of the two-pool output toward the barycenter lies in its relative interior and retains the lower bound. The trace fiber in $`F(i)`$ is a rational affine space dense in this real hyperplane. Its fractional points outside the discrete lattice of integers approximate the perturbed vector. A nonintegral trace cannot be the sum of an algebraic unit and its inverse, so its lift is independent of $`\alpha`$. For these independent fractional points (8) supplies the lower bound on their denominator ideals.
