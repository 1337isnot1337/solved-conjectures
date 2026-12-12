# Sign changes between the trace polynomials of prime powers

Let $`\lambda`$ be a Salem number and $`q=p^k`$ a prime power with $`k\ge1`$. For each inverse pair of conjugates $`z,z^{-1}`$ write down $`z^{q/p}+z^{-q/p}`$ in one list and $`z^q+z^{-q}`$ in the other. Let $`D(t)`$ count the entries at most $`t`$ in the first list minus those in the second. Write $`V=\sup|D|`$. Let $`s`$ count sign changes in the nonzero values of $`D`$ in increasing order, ignoring zero intervals. Then
```math
 q\ \le\ 4 V \cosh^{2(s+1)}\!\left(\frac{q\log\lambda}{2}\right).
```
This bound also holds with the house in place of $`\lambda`$ for every nontorsion reciprocal algebraic integer with totally real trace whenever $`q/p`$ is even. Trace values are counted with multiplicity throughout.

For a fixed prime power $`q`$ and any fixed $`0\lt v\lt q/4`$, every Salem number with $`V\le v`$ therefore satisfies
```math
 (s+1)(\log\lambda)^2\ \ge\ \frac{4}{q^2}\log\!\frac{q}{4v}.
```
Here we used $`\log\cosh u\le u^2/2`$. This gives a uniform gap on the class with both $`V`$ and $`s`$ bounded at such a scale. The two lists are prescribed by powering the same algebraic number. Other interlacing constructions for Salem numbers use auxiliary polynomials. [McKee and Smyth, *Salem numbers and Pisot numbers via interlacing*](https://arxiv.org/abs/1008.0731).

## An integral coefficient and a real root count

Take monic integral polynomials $`A,B`$ of the same degree with all roots in a real interval $`[a,b]`$. Assume $`A\ne B`$ and $`B\equiv A\bmod q`$ coefficientwise. Define $`D,V,s`$ using the roots of $`A,B`$ in that order. Set $`c=(b-a)/4`$. Let $`m`$ be the first index at which their coefficients differ, starting at index one immediately below the leading monomial. We claim
```math
         1\le m\le s+1,\qquad q\le 4V c^m.
```
Write $`x_i,y_i`$ for the roots of $`A,B`$. At infinity, the coefficient of $`z^{-m}`$ in $`\log(B(z)/A(z))`$ equals the first differing coefficient of $`B-A`$ and has absolute value at least $`q`$. Expanding the logarithms of the linear factors identifies that coefficient as
```math
 -\frac{1}{m}\sum_i(y_i^m-x_i^m)=-\int_a^b D(t)t^{m-1}\,dt.
```
The corresponding integrals with powers below $`m-1`$ vanish. A real polynomial of degree $`s`$ with one simple root between each successive pair of opposite-sign portions of $`D`$ has product with $`D`$ of constant sign and nonzero integral. This gives $`m\le s+1`$.

In the integral with exponent $`m-1`$, replace $`t^{m-1}`$ by any monic polynomial of that degree. Choose $`c^{m-1}U_{m-1}((t-(a+b)/2)/(2c))`$, where $`U`$ denotes the Chebyshev polynomial of the second kind. Its leading coefficient before rescaling is $`2^{m-1}`$. The rescaled polynomial has integral of its absolute value equal to $`4c^m`$. Indeed, substitution of $`t=(a+b)/2+2c\cos\theta`$ reduces the integral to $`2c^m\int_0^\pi|\sin(m\theta)|\,d\theta`$. Bounding $`|D|`$ by $`V`$ proves the claim.

## The characteristic polynomials of the powers

Write $`Q_j(T)=\prod_i(T-z_i^j-z_i^{-j})`$ over the inverse pairs. The coefficients are rational algebraic integers by Galois invariance. If $`C`$ is the integral companion matrix of the original minimal polynomial of degree $`2n`$, the characteristic polynomial of $`C^j`$ is $`X^n Q_j(X+X^{-1})`$. Each coefficient is, up to sign, the trace of the $`j`$th power of an exterior power of $`C`$. The integer-matrix trace congruence at successive powers of $`p`$ gives the coefficientwise congruence of the two characteristic polynomials modulo $`q`$. The pullback $`Q\mapsto X^nQ(X+X^{-1})`$ is injective over $`\mathbb Z/q\mathbb Z`$ on polynomials of degree at most $`n`$, by the highest nonzero term. Hence $`Q_q\equiv Q_{q/p}\bmod q`$. [Mazur and Petrenko, *Generalizations of Arnold’s version of Euler’s theorem for matrices*](https://researchconnect.suny.edu/en/publications/generalizations-of-arnolds-version-of-eulers-theorem-for-matrices/).

For a Salem number all the trace values lie between $`-2`$ and $`b=\lambda^q+\lambda^{-q}`$. The largest value in the second list is strictly larger than the largest in the first, so the polynomials differ. For a totally real trace, each original conjugate is real or on the unit circle. Even powers turn every real exterior conjugate positive, giving the same endpoints with the house in place of $`\lambda`$. The interval has $`c=(b+2)/4=\cosh^2(q\log\lambda/2)\ge1`$ for a Salem number. Substituting $`m\le s+1`$ gives the stated bound.

## Ordered trace lists and positive measures

Suppose $`0\le D\le r`$, where $`r`$ is a power of two including one, and $`q`$ is a power of two with $`h=q/r\ge4`$. For a Salem number,
```math
                    \lambda^q+\lambda^{-q}\ \ge\ h-1.
```
For strictly interlacing second and fourth trace lists, $`r=1`$: the larger exterior trace fixes the direction of interlacing. This gives $`\lambda\ge\exp(\mathop{\mathrm{arcosh}}(3/2)/4)=\sqrt{(1+\sqrt5)/2}`$. The same estimate holds for totally real trace and house when both powers are even.

Take $`A=Q_{q/2}`$, $`B=Q_q`$ and put $`F=(B/A)^{1/r}`$ on the upper half-plane, using the logarithm tending to zero at infinity. The imaginary part of $`\log(B/A)`$ is the integral of $`D(t)\Im z/|z-t|^2`$ over the real line. It lies between zero and $`r\pi`$. Thus $`F`$ has nonnegative imaginary part. Its Laurent expansion belongs to $`1+h z^{-1}\mathbb Z[[z^{-1}]]`$. Indeed $`B/A`$ starts in $`1+q z^{-1}\mathbb Z[[z^{-1}]]`$. Taking a square root of a series $`1+2^j H`$ with integral $`H`$ of zero constant term gives $`1+2^{j-1}J`$ with integral $`J`$ for $`j\ge2`$. Solve $`J+2^{j-2}J^2=H`$ recursively, then iterate over the square roots making up $`r`$.

The Herglotz representation at infinity gives a positive finite measure $`\mu`$ with
```math
 \frac{1-F(z)}{h}=\int\frac{d\mu(t)}{z-t}.
```
It is supported on the closed interval from the smallest root of either polynomial to $`b`$, since the chosen branch is analytic and real off this interval. All its moments are integers by the Laurent expansion. Its total mass $`K`$ is positive since $`F`$ is nonconstant, and its support lies strictly above $`-2`$: a trace equal to $`-2`$ would make an original conjugate a root of unity. At the largest root $`b`$ of $`B`$ the denominator $`A(b)`$ is nonzero. Letting $`z`$ tend to $`b`$ from above gives $`\int (b-t)^{-1}\,d\mu(t)=1/h`$ by monotone convergence. [Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Appendix B](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf).

Write $`\bar t=K^{-1}\int t\,d\mu`$. The strict support bound and integrality give $`\bar t\ge-2+1/K`$. Convexity gives $`b\ge hK+\bar t\ge hK-2+1/K\ge h-1`$. The unrestricted problem allows both the size and the number of sign changes of the trace discrepancy to grow with the degree.

For Salem numbers a second integral moment improves this to
```math
 b\ge\frac{h-2+\sqrt{h^2+4}}{2}.
```
Every positive power of a Salem number has the same degree: an embedding over the power must send the unique exterior conjugate to another conjugate with the same modulus and hence fixes it. Consequently each $`Q_j`$ is irreducible and has at least two distinct roots, since the inverse pairs remain distinct. The two trace polynomials have different largest roots, so they are coprime. If $`\mu`$ had just one atom and no other support, the representation would give $`F=1-hK/(z-t_0)`$ for that atom $`t_0`$, and $`B/A=F^r`$ would have only one distinct pole. Thus $`\mu`$ has nonzero variance.

When $`K\ge2`$ or $`\bar t\ge0`$, the preceding lower bound $`b\ge hK+\bar t`$ already implies the improvement. Otherwise $`K=1`$ and $`\bar t=-1`$. The variance $`v`$ of $`\mu`$ is a positive integer. The measure $`d\nu=(t+2)d\mu`$ has mass one and mean $`v-1\ge0`$. Its transform at $`b`$ therefore gives
```math
 \frac{b+2}{h}-1=\int\frac{d\nu(t)}{b-t}\ \ge\ \frac1b.
```
Solving the quadratic gives the displayed estimate. For the interlacing second and fourth trace lists this strengthens the required bound to $`\lambda^4+\lambda^{-4}\ge1+\sqrt5`$.

## At the critical discrepancy

For even $`q`$ and $`V\le q/4`$, the same obstruction survives at equality, where the first estimate alone gives no gap. With $`m,c`$ as above we have
```math
 c^m\ge\sqrt{3/2},\qquad
 (s+1)(\log\lambda)^2\ge\frac{2}{q^2}\log(3/2).
```
The extra geometric input is that $`D`$ is nonnegative above $`2`$ and strictly positive on an interval there. Each exterior trace moves right between the two powers. This holds for Salem numbers and for the indicated even powers in the other totally real trace signatures.

Put $`I=\int D(t)t^{m-1}\,dt`$ and $`J=\int D(t)t^m\,dt`$. Both are multiples of $`q`$, and $`I\ne0`$. Indeed the expansion of $`B/A-1`$ has coefficients divisible by $`q`$. Its square contributes to the logarithm at order $`m+1`$ only when $`m=1`$, in which case the half-square is still divisible by $`q`$ because $`q`$ is even.

Write $`U(t)=U_{m-1}(t/2)`$. This is monic of degree $`m-1`$ and has zero coefficient one degree below the leading term when $`m\ge2`$. Hence $`\int DU=I`$ and $`\int DtU=J`$. The integral over $`[-2,2]`$ of $`DU`$ is at least $`-q`$. Its integral above $`2`$ is positive, so $`I\ge q`$. Suppose $`c^m\lt\sqrt{3/2}`$. The bound $`|I|\le 4Vc^m`$ gives $`I=q`$.

Set $`D_0=(q/4)\,\mathrm{sgn}(U)`$ on $`[-2,2]`$ and zero elsewhere. Then $`\int D_0 U=q`$ and $`\int tD_0 U=0`$ by symmetry. The product $`(t-2)(D-D_0)U`$ is nonnegative everywhere and positive on a subinterval above $`2`$. Its integral equals $`J-2(I-q)=J`$, giving $`J\ge q`$.

On the enclosing interval $`[-2,b]`$, let $`a_0=(b-2)/2=2(c-1)`$, let $`P(t)=c^{m-1}U_{m-1}((t-a_0)/(2c))`$, and put $`D_1=(q/4)\,\mathrm{sgn}(P)`$. We have $`(D_1-D)P\ge0`$ and its integral equals $`q(c^m-1)`$. The integral of $`(t-a_0)D_1P`$ vanishes by symmetry. The two highest coefficients of $`(t-a_0)P`$ are $`1`$ and $`-ma_0`$, so
```math
 |J-ma_0 I|\ \le\ 2c q(c^m-1).
```
This implies $`J/q\le 2m(c-1)+2c(c^m-1)\le 2(c^{2m}-1)\lt1`$, contradicting $`J\ge q`$. This proves the critical bound. At $`q=4`$ it applies even if the two cumulative counts exchange order, provided their difference always has absolute value at most one.

## Lehmer's degree-ten example

For Lehmer’s number the second and fourth trace polynomials are
```math
 \begin{aligned}
 A(t)&=t^5-t^4-5t^3+3t^2+6t-1,
 \\ B(t)&=t^5-t^4-5t^3+3t^2+2t-1.
 \end{aligned}
```
They follow by applying $`t\mapsto t^2-2`$ twice to the conjugates of $`t=\lambda+\lambda^{-1}`$, whose polynomial is $`t^5+t^4-5t^3-5t^2+4t+3`$. Successive sign evaluations at
```math
 -2,\ -9/5,\ -7/5,\ -1,\ 0,\ 1/3,\ 1/2,\ 1,\ 2,\ 9/4,\ 5/2
```
place a root of $`B,A,A,B,A,B,B,A,A,B`$, respectively, in the ten consecutive open intervals. These account for all five roots of each polynomial. Thus $`V=1`$, $`s=3`$, and $`m=4`$ since $`A-B=4t`$. This attains $`m=s+1`$ at the critical discrepancy and exhibits the sign changes explicitly.

## A test on the original conjugate angles

For a Salem number of degree $`2n`$, put $`N=2n-1`$. Measure angles in turns, so the circle has circumference one. Suppose its $`N-1`$ compact conjugate angles can be matched bijectively to the nonzero grid points $`j/N`$ with every circular displacement strictly below $`1/(6N)`$. Then the cumulative counts at powers two and four differ by at most one everywhere.

Indeed multiplication by two or four permutes this reference grid because $`N`$ is odd. After either multiplication the compact points still match that same grid, now with errors at most $`2\epsilon/N`$ and $`4\epsilon/N`$, where $`\epsilon\lt1/6`$ is an upper bound on the original errors in units of one grid spacing. Counting traces at most $`t\in[-2,2]`$ counts half the compact points in the arc $`\{u:2\cos(2\pi u)\le t\}`$. The upper count for the first point set uses the grid in the arc enlarged at each end by $`2\epsilon/N`$. The lower count for the second uses the grid in the arc shortened by $`4\epsilon/N`$. The difference is bounded by the grid count in two endpoint strips, each of length at most $`6\epsilon/N\lt1/N`$. If the shortened arc is empty, the enlarged arc has length less than $`2/N`$ and contains at most two grid points. Near the full circle the same argument applies to its complement. Reversing the two point sets gives the other inequality. Halving the bound of two proves the claim on $`[-2,2]`$, and the unique exterior pair gives discrepancy at most one elsewhere.

The uniform gap for this discrepancy therefore gives $`\log\lambda>\mathop{\mathrm{arcosh}}(1+1/4096)/4`$ under the stated angle condition. Any Salem number below that threshold has at least one compact angle displaced by a sixth of a grid spacing in every such matching. [Uniform gap at critical trace discrepancy](a-uniform-mahler-house-gap-at-critical-prime-power-trace-discrepancy.md).

The [exact PARI/GP check](verify_prime_power_trace_discrepancy.gp) verifies the degree-ten trace ordering by Sturm counts, coefficient congruences, the integer moment prefix and the rational inequalities in the spectral bound.

## Both behaviors occur along the powers of a fixed Salem number

Fix a Salem number $`\lambda`$ of degree $`2n`$ and a finite set of prime powers. Infinitely many positive powers of $`\lambda`$ have discrepancy exactly $`n-1`$ at every specified prime power simultaneously. There are also infinitely many positive powers satisfying the sixth-of-a-spacing condition above. Each assertion holds on a set of exponents of positive asymptotic density.

Choose one angle $`\theta_i`$ in turns from each of the $`n-1`$ compact inverse pairs. The angles and one are linearly independent over the rationals. Indeed any integral relation would make a product of the corresponding unit-circle conjugates a root of unity. For each chosen conjugate send it to $`\lambda`$ by a Galois automorphism of the splitting field. Its unchosen inverse then goes to $`\lambda^{-1}`$, and all other chosen conjugates stay on the unit circle. Taking absolute values forces its exponent to vanish. By the Kronecker–Weyl theorem the vectors $`j(\theta_1,\ldots,\theta_{n-1})`$ are equidistributed on the torus. Positive powers retain the original degree, by the unique exterior conjugate. [Sumsets of Pisot and Salem numbers](https://doi.org/10.1016/j.exmath.2007.06.002).

Choose an irrational angle $`u`$. For each specified prime power $`q=p^k`$ the two numbers $`2\cos(2\pi(q/p)u)`$ and $`2\cos(2\pi q u)`$ are distinct. In a sufficiently small open interval about $`u`$, all first values lie strictly on one side of a threshold in $`(-2,2)`$ and all second values strictly on the other, simultaneously for the finitely many comparisons with their own thresholds. When every chosen compact angle of $`\lambda^j`$ is in this interval, each comparison counts all $`n-1`$ compact pairs on one side and none on the other. An interior count cannot exceed $`n-1`$ in absolute value, and an exterior count is at most one. Visits to the open box have positive density by equidistribution. For the small-discrepancy behavior, instead assign the $`n-1`$ phases to disjoint open intervals about $`i/(2n-1)`$ for $`1\le i\le n-1`$ with radius less than $`1/(6(2n-1))`$. Their product again has positive measure.

These maximal discrepancies occur within a single number field as the exterior root grows. An upper bound appropriate to Salem numbers close to one must use that small exterior root or another restriction beyond the signature.
