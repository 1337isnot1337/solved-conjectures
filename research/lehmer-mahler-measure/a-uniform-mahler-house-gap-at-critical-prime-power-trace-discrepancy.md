# A uniform house gap at critical prime-power trace discrepancy

Let $`q=p^k`$ be a prime power. For a Salem number $`\lambda`$, form the lists of inverse-pair traces for the powers $`q/p`$ and $`q`$. Write $`D(t)`$ for the first list's number of values at most $`t`$ minus the corresponding number for the second. If $`|D(t)|\le q/4`$ for every real $`t`$, then
```math
       \lambda^q+\lambda^{-q}>2+\frac1{2048},\qquad
       \log\lambda>\frac1q\mathop{\mathrm{arcosh}}\left(1+\frac1{4096}\right).
```
The degree and the number of sign changes are unrestricted. More generally replace $`\lambda`$ by the house of any nontorsion reciprocal algebraic integer with totally real trace, allowing negative real conjugates. In particular a sequence of Salem numbers tending to one must eventually have discrepancy strictly greater than $`q/4`$ at every fixed prime-power scale.

## The real-polynomial hypotheses

Write $`A`$ and $`B`$ for the monic integer polynomials of the first and second trace lists, counting multiplicities. They have equal degree, are distinct, and satisfy $`B\equiv A\bmod q`$. Indeed the maximum absolute value of the second list exceeds that of the first list, and the congruence follows from the characteristic polynomials of the successive prime powers. For $`q\lt4`$ the integral discrepancy bound would force identical lists, so assume $`q\ge4`$. Let $`R`$ be the house and $`b=R^q+R^{-q}`$. Their roots lie in $`[-b,b]`$ and neither polynomial vanishes at $`-2`$ or $`2`$, since that would give a torsion conjugate. The traces of positive real pairs grow further above $`2`$. Negative real pairs behave the same when both powers are even, and move further below $`-2`$ when both powers are odd. Thus $`D\ge0`$ on $`(2,b)`$, $`D\le0`$ on $`(-b,-2)`$, with strict inequality on some exterior subinterval from a pair of maximum modulus. The other pairs give traces in $`(-2,2)`$. These arguments apply to the Salem case with $`R=\lambda`$. [Integral characteristic-polynomial congruence and the trace lists](sign-changes-between-trace-polynomials-of-prime-power-conjugates.md#the-characteristic-polynomials-of-the-powers).

## The first differing moment in a short interval

Assume for a contradiction that $`b\le2+1/2048`$ and $`|D|\le q/4`$. Put $`c=b/2`$ and let $`m`$ be the first index of differing polynomial coefficients, counted below the leading term. We show $`m\ge67`$. Set
```math
 I=\int t^{m-1}D(t)\,dt,\qquad J=\int t^mD(t)\,dt,\qquad
 K=\int t^{m+1}D(t)\,dt .
```
In the Laurent series $`\log(B/A)`$ the first nonzero coefficient occurs at index $`m`$ and is $`-I`$; the next two are $`-J,-K`$ by integration of the root count. All lower moments of $`D`$ vanish. Write $`u=1/z`$. Because $`B/A=1+q u^m T(u)`$ for integral $`T`$, one has $`I\in q\mathbb Z\setminus\{0\}`$, $`J\in(q/2)\mathbb Z`$ and, when $`m\ge2`$, $`K\in(q/2)\mathbb Z`$. In the indicated ranges only the linear and quadratic terms of the formal logarithm can contribute.

Suppose $`m\le66`$. Put $`U(t)=U_{m-1}(t/2)`$, the monic Chebyshev polynomial of the second kind at this scale, and $`P(t)=c^{m-1}U(t/c)`$. One has $`\int_{-2}^2|U|=4`$ and $`\int_{-b}^b|P|=4c^m`$ by the substitution $`t=2\cos\theta`$ in the first integral. Hence $`|I|\le qc^m`$. Since $`1\le c\le1+1/4096`$, one has $`c^m\lt1.02`$, so $`I=\pm q`$.

For odd $`m`$, replacing both lists with their negatives if necessary replaces the root count by $`-D(-t)`$ almost everywhere, preserves the exterior sign conditions, and makes $`I=q`$. The polynomial $`U`$ is positive on both exteriors. For even $`m`$, $`U`$ is negative on the left exterior and positive on the right. Therefore $`\int DU>-q`$ by the strict exterior contribution and $`\int_{-2}^2|U|=4`$, so also in this case $`I=q`$. Define $`D_0=(q/4)\mathop{\mathrm{sign}} U`$ on $`[-2,2]`$ and zero outside.

When $`m`$ is odd the function $`(t-2)(D-D_0)U`$ is nonnegative everywhere away from the endpoints and strictly positive on an exterior interval. Since $`\int D_0 U=I=q`$, $`\int D_0tU=0`$ by symmetry, and $`\int DtU=J`$, this gives $`J>0`$. Put $`D_1=(q/4)\mathop{\mathrm{sign}} P`$ on $`[-b,b]`$. Then $`(D_1-D)P\ge0`$ and its integral is $`q(c^m-1)`$. Hence $`|J|\le bq(c^m-1)\lt q/2`$ by comparing the integrals of $`tP`$ against $`D`$ and $`D_1`$, a contradiction.

When $`m`$ is even the same sign comparison uses $`(t^2-4)(D-D_0)U`$. It yields $`K>mq`$. Indeed $`\int D t^2 U=K-(m-2)I`$ and $`\int D_0 t^2U=2q`$. The last equality uses $`\int_{-2}^2t^2|U(t)|\,dt=8`$: after the cosine substitution the extra cosine term integrates to zero by averaging $`\cos(2\theta)`$ against $`|\sin(m\theta)|`$ over its $`m\ge2`$ periods on $`[0,\pi]`$. After scaling one likewise has $`\int D_1(t^2-2c^2)P=0`$. Since $`|t^2-2c^2|\le2c^2`$ on $`[-b,b]`$,
```math
       |K-m c^2 q|\le2 c^2 q(c^m-1).
```
But $`m(c^2-1)+2c^2(c^m-1)\lt1/2`$ for $`m\le66`$, contradicting $`K\in(q/2)\mathbb Z`$ and $`K>mq`$. This proves the required moment agreement.

## A positive moment measure agreeing with the semicircle

In the upper half-plane use the branches asymptotic at infinity to $`z`$ and one, respectively, in
```math
              H(z)=\sqrt{z^2-4}\left(\frac{B(z)}{A(z)}\right)^{2/q}.
```
This function has nonnegative imaginary part. The boundary argument of $`\sqrt{z^2-4}`$ is $`\pi`$ to the left of $`-2`$, $`\pi/2`$ on $`(-2,2)`$ and zero to the right of $`2`$. The boundary imaginary part of the chosen $`\log(B/A)`$ is $`\pi D(t)`$ away from the finite root set. Their combined argument belongs to $`[0,\pi]`$ almost everywhere. On $`(-2,2)`$ use $`|D|\le q/4`$, and on both exteriors the sign of $`D`$ moves the argument into the same interval. The arguments before combining are bounded harmonic functions, being finite sums of arguments of linear factors. The Poisson formula gives the same bounds on their combination throughout the upper half-plane.

The Herglotz representation and $`H(z)=z+O(1/z)`$ at infinity give a finite positive measure $`\mu`$ with
```math
                  \frac{z-H(z)}2=\int\frac{d\mu(t)}{z-t}.
```
The measure is supported on $`[-b,b]`$ because $`H`$ is analytic and real across its complement on the real axis. Its support is infinite. At $`-2`$ the rational ratio is finite and nonzero, so the square-root branch persists. A measure of finite support would have a rational transform. [Herglotz representation and the moment problem, Teschl, Appendix B and Section 2.5](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf).

Since $`B/A=1+q u^mT(u)`$ with $`T`$ integral, the coefficients of $`(B/A)^{2/q}`$ from order $`m`$ through $`2m-1`$ are even integers, coming only from the first-order binomial term. The coefficient at $`m`$ is $`-2I/q\ne0`$. The Catalan generating series shows that $`\sqrt{1-4u^2}`$ has even integral nonconstant coefficients. Thus the moments of $`\mu`$ through order $`2m-3`$ are integral. The mass is one. All moments through order $`m-3`$ coincide with those of the standard semicircle distribution because its Cauchy transform is $`(z-\sqrt{z^2-4})/2`$. The first differing moment is of order $`m-2`$, with difference $`I/q`$.

## The first departure from the free Jacobi matrix

Let $`J_\mu`$ represent multiplication by $`t`$ in the orthonormal polynomial basis of $`\mu`$. Write $`a_j`$ for its real diagonal at site $`j\ge0`$ and $`\beta_j>0`$ for the bond joining sites $`j-1,j`$. For the semicircle measure all diagonals are zero and all bonds are one by its monic orthonormal polynomials $`U_j(t/2)`$. For $`\mu`$ the first site where an incoming bond or diagonal differs from these free values is $`n=\lfloor(m-2)/2\rfloor\ge32`$. Indeed $`\beta_j^2`$ first enters the moment of order $`2j`$ with positive coefficient from the return path reaching $`j`$ in $`j`$ steps. The diagonal $`a_j`$ first enters the moment of order $`2j+1`$, with positive coefficient once the bonds through site $`j`$ are fixed. The spectral support gives $`\|J_\mu\|\le b`$.

Let $`\Delta_l`$ be the determinant of the $`l`$ by $`l`$ moment matrix starting at moment zero, and $`\Delta_0=1`$. Infinite support makes every determinant positive. Through $`\Delta_{n+2}`$ they are integers since the largest moment used has order $`2n+2\le m\le2m-3`$. Gram orthogonalization gives $`\beta_j^2=\Delta_{j+1}\Delta_{j-1}/\Delta_j^2`$. Mass one and the initial free bonds give $`\Delta_0=\cdots=\Delta_n=1`$. Consequently
```math
       k_0=\beta_n^2=\Delta_{n+1}\in\mathbb Z_{\ge1},\qquad
       \beta_{n+1}^2\ge 1/k_0^2 .
```
If $`k_0=1`$, the orthonormal polynomial at site $`n`$ is the monic integral free polynomial. Therefore $`a_n=\int t U_n(t/2)^2\,d\mu`$ is an integer, nonzero by the definition of $`n`$.

## Finite Rayleigh quotients

Assume $`\|J_\mu\|\le2+1/2048`$, so all diagonal magnitudes are below three. Put $`N=32`$. In each trial vector the value at site $`n`$ is one, and on the $`N`$ preceding sites, from left to right, the values are $`w j/(N+1)`$ for $`1\le j\le N`$. Other values vanish apart from a specified value at site $`n+1`$. The free left chain with a final bond of weight $`w`$ contributes $`w^2N/(N+1)`$ to the quadratic form of $`J_\mu-2I`$, including the final coupling and excluding the diagonal term at site $`n`$. This follows by inserting the linear sequence in the recurrence with left boundary zero.

For $`k_0\ge2`$ let $`S`$ change signs on alternating sites. The matrix $`(J_\mu-SJ_\mu S)/2`$ has zero diagonal, the same positive bonds and norm at most $`\|J_\mu\|`$. For $`k_0=2`$ take $`w=\sqrt2`$ and right-site value $`1/4`$, whose bond is at least $`1/2`$. Its quadratic form exceeds twice the squared norm of the vector by at least
```math
                    2\frac{32}{33}+\frac18-2>\frac1{16}.
```
For $`k_0\ge3`$ use $`w=\sqrt3`$ and zero at the right site. A larger actual bond only improves this test, so the excess is at least $`3(32/33)-2`$. The respective squared norms are at most $`66`$ and $`97`$, since each left entry is at most $`w`$. Both Rayleigh quotients exceed $`2+1/2048`$.

For $`k_0=1`$ replace $`J_\mu`$ by $`-SJ_\mu S`$ if necessary to make $`a_n\ge1`$, preserving the norm and the positive bonds. Take $`w=1`$ and right-site value $`1/5`$. Its diagonal is at least $`-3`$ and its bond at least one. The excess is at least
```math
                        \frac{32}{33}+1+\frac15-2>\frac18 ,
```
with squared norm below $`34`$. This also contradicts the assumed norm. Since the support lies in $`[-b,b]`$, the endpoint bound $`b`$ must exceed $`2+1/2048`$. The general Salem gap still requires control of discrepancies above $`q/4`$.
