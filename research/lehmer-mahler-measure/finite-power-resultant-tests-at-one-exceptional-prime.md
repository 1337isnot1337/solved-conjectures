# Finite power-resultant tests at one exceptional prime

Fix a rational prime $`\ell`$, a finite set $`E`$ of distinct positive integers, and $`A>0`$. There exist monic reciprocal polynomials $`P\in\mathbb Z[1/\ell][X]`$, irreducible over $`\mathbb Q`$, of degrees $`D\to\infty`$, with the following simultaneous properties. Write $`P^{[a]}`$ for the monic polynomial with all root powers at $`a`$, including multiplicities.

* The archimedean logarithmic root product $`L_\infty=\sum_{P(\alpha)=0}\log^+|\alpha|`$ is positive and tends to zero. All expanding roots can be taken nonreal. No two distinct roots have a root of unity as quotient.
* The first $`D^{1-o(1)}`$ Newton sums vanish identically, where the exponent statement means that the logarithm of the prefix length divided by $`\log D`$ tends to one.
* For every $`a\in E`$, $`|\mathop{\mathrm{disc}}(P^{[a]})|>\exp(AD)`$. For every distinct $`a,b\in E`$, $`|\mathop{\mathrm{Res}}(P^{[a]},P^{[b]})|>\exp(AD)`$. For every positive integer $`j`$, the radial tree of segments to the $`j`$th powers of the roots has logarithmic capacity greater than one.
* All finite places away from $`\ell`$ are integral. In particular the usual Frobenius congruences $`P^{[up]}\equiv P^{[u]}\pmod p`$ for $`u\ge1`$ hold at every prime $`p\ne\ell`$, including primes outside the prescribed set of powers. The ordinary logarithmic Mahler measure of the primitive integer polynomial is $`L_\infty+v\log\ell`$, where $`\ell^v`$ is the common denominator in lowest terms and $`v\ge1`$.

Thus a fixed finite collection of archimedean power-resultant lower bounds, all powered tree tests, and integrality at all but one finite place cannot give a positive lower bound for $`L_\infty`$. This concerns a relaxation of the arithmetic problem. The [angular separation for actual integral units](angular-discrepancy-from-all-cyclotomic-divisors-for-small-reciprocal-units.md) uses integrality at every finite place. The construction extends a [single-expanding-root construction with powered tree tests](how-many-initial-newton-sums-can-hide-a-salem-pair.md) to prescribed power resultants, nearly linear logarithmic prefix length and nonreal expanding pairs.

## A compact spectrum with large cross resultants

There is a fixed simple real monic reciprocal polynomial $`F`$ with all roots on the unit circle such that, writing $`B=\deg F`$,
```math
     \log|\mathop{\mathrm{Res}}(F^{[a]},F^{[b]})|>(A+2)B
                  \qquad (a,b\in E,\ a\ne b).
```
Every listed power is simple. We may require that the roots include $`\omega,\bar\omega`$ for a primitive root of unity of fixed prime order greater than $`2\max(E\cup\{1\})`$. The coefficients of $`F`$ in this step are real.

To prove this, choose a positive smooth even probability density $`\mu`$ on the circle such that
```math
 I_{a,b}=\iint\log|z^a-w^b|\,d\mu(z)d\mu(w)
        =-\sum_{k\ge1}\frac{\widehat\mu(ak)\widehat\mu(bk)}k>0
                              \qquad(a\ne b\text{ in } E).
```
The identity follows from the Fourier series for $`\log|1-e^{i\theta}|`$, or its Abel regularization. For each distinct reduced ratio $`u/v`$ with $`u<v`$ among these pairs, take one pair of Fourier coefficients at $`Mu,Mv`$ of opposite nonzero signs. Here $`M`$ is a common multiple of all members of $`E`$, times a different prime for each ratio, each chosen larger than $`(\max(E\cup\{1\}))^2`$. Assign the same coefficients also at negative frequencies and set all other nonconstant coefficients to zero. Entries from different pairs cannot have ratio $`a/b`$, by their private prime divisors. For $`(a,b)=(gu,gv)`$ the product at $`k=M/g`$ is negative. Sufficiently small magnitudes of the coefficients give a strictly positive density. If there are no distinct pairs to test, use Haar measure.

Sample $`m`$ independent phases with density $`\mu`$, include their conjugates, and append $`\omega,\bar\omega`$. After division by the squared number of roots, the logarithm of each cross resultant converges in probability to $`I_{a,b}`$. Indeed the terms from different independent samples have that mean, and finite second moments since logarithmic singularities are square integrable against smooth densities. Terms with disjoint sample indices are independent, leaving $`O(m^3)`$ contributions to the variance of the unnormalized sum. The $`O(m)`$ terms with the same sample or a fixed phase have bounded absolute first moment, apart from finitely many fixed finite terms. Here the distinct exponents ensure that the same-sample angle maps are nonconstant and the designated fixed phases do not collide. Coincidences among other selected root powers have probability zero. For sufficiently large $`m`$ there is a sample with all the desired strict bounds.

## Two substitutions and all powered capacities

For $`\epsilon>0`$ let $`G`$ have the four roots $`e^{\pm\epsilon}\omega^{\pm1}`$. Choose a large integer $`n\equiv1`$ modulo the order of $`\omega`$ and modulo every exponent in $`E`$. Form $`J(X)=F(X^n)G(X)`$. For $`a\in E`$ its powered polynomial is $`F^{[a]}(X^n)G^{[a]}(X)`$. In a pair of distinct powers the part from the two copies of $`F`$ has resultant of absolute value $`|\mathop{\mathrm{Res}}(F^{[a]},F^{[b]})|^n`$. In each mixed resultant, evaluations at the contracting roots of the powered $`G`$ tend in modulus to one; those at the expanding roots grow exponentially with $`n`$, since the polynomial evaluated there is fixed and monic in the argument raised to $`n`$. The $`G,G`$ part is fixed and nonzero, since its two sets of root moduli are disjoint. Thus for sufficiently large $`n`$ every required log resultant exceeds $`(A+1)\deg J`$. Each listed power is simple, as the $`F`$ roots are compact and the $`G`$ roots are off the circle.

Now choose an arbitrarily large prime $`k`$ coprime to $`n`$, $`\ell`$ and the listed powers. Let $`P_0(X)=J(X^k)`$. Inflation multiplies the logarithms of all the listed cross resultants by $`k`$. The absolute discriminant at power $`a`$ is
```math
 k^{k\deg J}|\mathop{\mathrm{disc}}(J^{[a]})|^k ,
```
by the derivative formula and the unit constant term. This gives the discriminant bounds for large $`k`$. The measure from infinity is $`2\epsilon`$, and the first $`k-1`$ Newton sums vanish.

For each $`j\ge1`$, set $`g=\gcd(k,j)`$ and $`v=n/\gcd(n,j)`$. A rotated regular star of $`(k/g)v`$ unit rays is supplied by the roots above the fixed phase $`\omega`$ of $`F`$. Above the phase $`\omega`$ of $`G`$ there are $`k/g`$ equally spaced rays of radii $`\exp(j\epsilon/k)`$ at power $`j`$. Their directions are among the unit rays since $`\omega^n=\omega`$. Retain just those regular rays and these extensions. After rotation the selected tree is the full polynomial preimage, under $`X^{k/g}`$, of a regular $`v`$-star with one spoke extended to radius $`\exp(j\epsilon/g)`$. Its capacity exceeds one if the latter radius exceeds
```math
                  T_v(2^{1/v})^{2/v}\le\exp(C/\sqrt v)
```
for an absolute $`C`$, where $`T_v(\cosh x)=\cosh(vx)`$. The inequality follows using $`\mathop{\mathrm{arcosh}}(2^{1/v})=O(v^{-1/2})`$. Since $`\gcd(n,j)\mid j/g`$, one has $`(j/g)\sqrt v\ge\sqrt n`$. Choosing $`\epsilon\sqrt n>C`$ suffices simultaneously at every power. [Exact regular-star formula](the-exact-finite-degree-hedgehog-extremum.md#the-arc-maxima-problem).

All strict archimedean tests persist on a sufficiently small real coefficient neighborhood within reciprocal polynomials of fixed degree. For capacity only finitely many powers need control, since a single radius larger than four suffices and the original largest modulus is $`e^{\epsilon/k}>1`$. At each of the remaining powers retain one representative of every selected ray, using the extended representative whenever available. The directions stay cyclically ordered under small perturbation. A piecewise linear change in angle and a slight uniform radial contraction carry the selected reference segments inside the perturbed tree, with lower Lipschitz constant tending to one. The transfinite diameter then gives the needed lower bound. The compact simple roots away from $`\pm1`$ stay on the unit circle under reciprocal real perturbations, since each small root neighborhood contains a unique root and is preserved locally by inverse conjugation in logarithmic polar coordinates. The four groups of off-circle roots in $`P_0`$ stay off the real axis. When a listed power set is empty, take $`F`$ with its simple phases distinct from $`\pm1`$ as in the same construction.

## Preserving the zero prefix and irreducibility

Put $`D=2d=k\deg J`$. Write candidates as $`X^dQ(X+X^{-1})`$, with $`C_j(z+z^{-1})=z^j+z^{-j}`$ for $`j\ge1`$ and use $`1`$ for degree zero. In the monic Chebyshev expansion of $`Q`$ vary coefficients only in degrees $`0,\ldots,d-k`$. This affine slice contains $`P_0`$ and preserves the first $`k-1`$ zero coefficients after the leading coefficient.

At the prime $`k`$ we can choose $`Q\equiv T^d\bmod k`$ in this slice. Indeed expand $`T^{d/k}`$ in the integral monic Chebyshev basis and raise to the $`k`$th power modulo $`k`$. Each $`C_i^k\equiv C_{ik}`$ and every lower index $`ik`$ is available. Adjust the constant term modulo $`k^2`$ to make $`Q`$ Eisenstein. At a different odd prime $`q\ne\ell,k`$ prescribe $`v_q(Q(2))=1`$ and $`v_q(Q(-2))=0`$. The two evaluations of the constant and linear terms have determinant of absolute value four, a unit at $`q`$. These conditions give irreducibility of $`Q`$ and then of its reciprocal lift, since the rational norm of $`t^2-4`$ for $`Q(t)=0`$ is $`Q(2)Q(-2)`$, a nonsquare.

One may also avoid every torsion ratio between distinct roots. For roots of a rational polynomial of degree $`D`$ the degree of any such root of unity is at most $`D^2`$, giving finitely many possibilities. For each $`\xi\ne1`$ among them the common-root condition between the polynomial at $`X`$ and $`\xi X`$ is a proper algebraic condition on the slice. In fact the Laurent family $`C_d(X+X^{-1})+u(X+X^{-1})+w`$ already avoids it generically. For generic $`u`$ the difference on replacing $`X`$ by $`\xi X`$ is a nonzero Laurent polynomial, as seen from the coefficient of $`u`$. Its finitely many nonzero roots exclude at most finitely many values of $`w`$.

All these finite congruences and open real conditions can be imposed in $`\mathbb Z[1/\ell]`$. To see this, approximate the free coefficients on the grid with denominator $`\ell^v`$ for large $`v`$, prescribing each numerator in its required classes modulo $`k^2q^2`$. Prescribe one numerator nonzero modulo $`\ell`$ as well. The mesh tends to zero and a nonempty open neighborhood may first be chosen away from the finitely many forbidden algebraic sets. The primitive integer polynomial then has leading coefficient exactly $`\ell^v`$. The contribution of the exceptional finite prime to its logarithmic Mahler measure is exactly $`v\log\ell`$. This holds for every sufficiently large chosen $`v`$ for the fixed real neighborhood. At all other primes the Frobenius congruences follow by reducing the full multisets of roots, with multiplicities.

Finally, let $`\epsilon\to0`$, choose admissible $`n`$ successively and choose $`k`$ so large that $`\log n=o(\log k)`$. Preserve $`\epsilon<L_\infty<3\epsilon`$ at the approximation. Then $`\log(k-1)/\log D\to1`$ and all the asserted properties hold.
