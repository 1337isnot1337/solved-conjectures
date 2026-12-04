# Positive integral moments on the critical trace interval

Let $`\mu`$ be a positive probability measure on $`[-2,2]`$ with integral power moments in every degree. Lift it to the symmetric probability measure $`\nu`$ on the circle by distributing each trace equally over the inverse images under $`z\mapsto z+z^{-1}`$. Write $`dm`$ for Haar probability on the circle and write $`z=e^{i\theta}`$.

* If $`\nu`$ has no atoms, it has density $`1`$ or $`1\pm\cos(k\theta)`$ against $`dm`$, for some positive integer $`k`$.
* If it has both atoms and a continuous part, it equals half of $`dm`$ plus half of the uniform probability on the roots of $`z^N=\epsilon`$, for some $`N\ge1`$ and $`\epsilon\in\{1,-1\}`$.
* If it is purely atomic, it is supported on finitely many roots of unity. The possible orders of these roots are unbounded.

In particular the spectral measure at the critical interval cannot have a singular continuous part. The input is the integer moment condition. The circle lift also applies to limits in varying dimensions.

## Fourier coefficients and their periodic part

Let $`C_j(z+z^{-1})=z^j+z^{-j}`$. These Chebyshev polynomials have integral coefficients. Hence the Fourier coefficients $`c_j=2\widehat\nu(j)`$ are real integers between $`-2`$ and $`2`$, with $`c_0=2`$. For each of the five possible values, use an interpolation polynomial that equals one at that value and zero at the others. Applied to the sequence $`c_j`$, it is the Fourier transform of a finite measure, since products of Fourier transforms correspond to convolutions. Each level-set indicator is therefore an idempotent Fourier–Stieltjes transform. The Cohen–Helson–Rudin idempotent theorem places each level set in the coset ring of $`\mathbb Z`$. Every member of this ring agrees with a periodic set except at finitely many integers: cosets are arithmetic progressions or singletons, and this description is preserved by finite Boolean operations. [Green and Sanders, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n3-p09.pdf).

It follows that $`c_j=b_j+e_j`$ with $`b_j`$ periodic, $`e_j`$ finitely supported, and both integral and even in $`j`$. The measure with Fourier coefficients $`b_j`$ is a linear combination of atoms at roots of unity of order dividing a period, by finite Fourier inversion. The coefficients $`e_j`$ give a real Laurent polynomial density $`E`$ against $`dm`$. Uniqueness of Fourier transforms identifies their sum with $`2\nu`$. Positivity of $`2\nu`$ implies that the atomic coefficients and the density are separately nonnegative. In particular the mass of each part is an integer, since the masses are $`b_0,e_0`$.

If $`E`$ is nonconstant with largest frequency $`k`$, Fejér–Riesz factorization writes $`E(z)=|\sum_{j=0}^k a_j z^j|^2`$ on the circle. Its top coefficient has absolute value $`|a_0a_k|\ge1`$ by integrality. Consequently its constant coefficient satisfies
```math
       e_0=\sum_j|a_j|^2\ \ge\ |a_0|^2+|a_k|^2\ \ge\ 2.
```
As $`e_0\le2`$, equality holds throughout. Only the two endpoint coefficients survive, so $`E(z)=2\pm(z^k+z^{-k})`$. If $`e_0=1`$ the density is therefore constant one. In that case the remaining atomic measure is a probability with real integer Fourier coefficients. The indices at which its Fourier coefficient has modulus one form a subgroup of $`\mathbb Z`$: those characters are constant on its support, and the constants multiply. The subgroup is $`N\mathbb Z`$ for some $`N\ge1`$ since the measure is supported at roots of unity of bounded order. Its transform vanishes on the complement and takes the value $`\epsilon^m`$ at $`mN`$ for some sign $`\epsilon`$. Fourier uniqueness identifies it with the uniform probability on $`z^N=\epsilon`$. This proves the classification. [Dritschel and Rovnyak on Fejér–Riesz factorization](https://arxiv.org/abs/0903.3639).

## What an integral positive reweighting can correct

Let $`d\sigma(t)=\sqrt{4-t^2}\,dt/(2\pi)`$ on $`[-2,2]`$ be semicircle probability. If a real rational function $`P`$ gives a positive probability $`P\,d\sigma`$ with integral power moments, its circle lift is absolutely continuous. The theorem forces the following complete list of rational functions:
```math
 P(t)=\frac{2}{4-t^2}
 \quad\text{or}\quad
 P(t)=\frac{2\pm C_k(t)}{4-t^2},\qquad k\ge1 .
```
Indeed the lift of $`\sigma`$ has density $`1-\cos(2\theta)=(4-t^2)/2`$. Equality almost everywhere on the interval gives rational identity. None of these multipliers changes sign on $`(2,\infty)`$. If $`P`$ must be a polynomial, cancellation at both endpoints requires the minus sign and $`k=2j`$ even. The polynomial is then exactly $`U_{j-1}(t/2)^2`$, by the sine identity for the second-kind Chebyshev polynomial. All the displayed weights have integral moments, since their doubled circle Fourier coefficients are integral and every $`t^n`$ is a sum with integer coefficients of the $`C_j(t)`$ and a constant.

This rules out correcting an alternating exterior sign by a rational multiplier while preserving positivity, mass one and integral moments for the semicircle reference measure. For the absolutely continuous case alone the idempotent theorem is unnecessary: the Riemann–Lebesgue lemma makes the integral Fourier coefficients eventually zero, and the same Fejér–Riesz argument applies.

## Finite moment restrictions near the interval

The [Fourier curvature estimate](a-uniform-spectral-gap-for-positive-integral-moment-measures.md) excludes exterior support in a fixed neighborhood of the interval under full integrality. The following Jacobi argument gives a much larger explicit neighborhood from agreement with a specific finite moment prefix under the same integrality assumption. Its intermediate limiting classification explains which cases the Jacobi argument detects.

Suppose positive probabilities $`\mu_j`$ have integral moments in every degree, support in $`[-2-\delta_j,2+\delta_j]`$ for $`\delta_j\to0`$, and at least one support point outside $`[-2,2]`$ for every $`j`$. Every weak limit has circle lift equal to Haar measure or to half Haar measure plus half the uniform probability on a finite coset as above.

Indeed every fixed moment converges to an integer and is eventually equal to it. A purely atomic limit has finite support among traces of roots of unity. Choose a nonzero integer polynomial vanishing on those traces with all its roots in $`[-2,2]`$, for instance $`C_N(t)-2`$ for a common order $`N`$. Its squared integral against $`\mu_j`$ is eventually zero. This would put the whole support of $`\mu_j`$ in that same interval.

To exclude a limit with density $`1+\epsilon\cos(k\theta)`$, push the measures forward by $`C_k`$. This preserves integral moments, sends each point outside $`[-2,2]`$ outside again, and keeps the supports in intervals tending to $`[-2,2]`$. The limiting density is now $`1+\epsilon\cos\theta`$. Its Jacobi matrix has first diagonal $`\epsilon`$, subsequent diagonals zero and all off-diagonals one. Indeed $`U_n(t/2)-\epsilon U_{n-1}(t/2)`$, with $`U_{-1}=0`$, are integral monic orthonormal polynomials for this weight, as follows directly from their sine and cosine formulas.

Here is the rigidity needed for this last limit. A measure with integral moments agreeing with this reference through degree 68 has support contained in $`[-2,2]`$ or has a support point of absolute value greater than $`2+1/2048`$. Assume a norm at most $`2+1/2048`$ and form its finite or infinite Jacobi matrix. Its initial block agrees with the reference far enough that a first departure occurs at site $`n\ge34`$, numbering sites from zero. If there is no departure before a finite truncation, all absolute row sums of the truncation are at most two. The infinite reference also has norm two.

At the first differing site the squared incoming bond is an integer $`K\ge1`$. All earlier monic orthogonal polynomials have squared norm one. The integer Hankel determinant formula gives a following squared bond of at least $`1/K^2`$ whenever a following site exists. If $`K=1`$ the diagonal is a nonzero integer because the monic polynomial at that site is still the integral reference polynomial. The [finite Rayleigh tests](a-uniform-mahler-house-gap-at-critical-prime-power-trace-discrepancy.md#finite-rayleigh-quotients) on the preceding 32 free sites, the differing site and its neighbor apply without touching site zero. They give norm greater than $`2+1/2048`$ if a following site exists. For $`K\ge3`$ the same test uses no following site.

It remains to cover a differing terminal site. When $`K=1`$ and the terminal diagonal has absolute value at most one, the row sum bound applies. An absolute value at least two gives excess at least $`32/33`$ above twice the squared norm using the same left trial vector with endpoint value one, after choosing the sign of the diagonal. When $`K=2`$, the terminal diagonal belongs to $`\frac12\mathbb Z`$ by the integral monic polynomial at the terminal site, now of squared norm two. If the diagonal is nonzero, the trial with final bond $`\sqrt2`$ gives excess at least $`2(32/33)+1/2-2`$, with squared norm at most 65. If the diagonal is zero, give the terminal site weight $`1/\sqrt2`$ and the other sites weight one. The absolute row sums after diagonal similarity by these weights are at most two, so the norm is at most two by the spectral radius bound. These alternatives prove the rigidity assertion and exclude this type of weak limit.

There is a further restriction for a sequence supported in $`[-2,2+\delta_j]`$ with some exterior support above two. A mixed limit with atoms on $`z^N=-1`$ is impossible. Multiply each measure by $`2+C_N(t)`$. This is nonnegative on the supports and strictly positive above two. The mass is an integer tending to one, because the multiplier kills the limiting atoms and has mean two under the Haar component of mass one half. For large $`j`$ this gives positive probabilities with integral moments and with exterior support retained. Their limiting circle density is $`1+\cos(N\theta)`$, excluded by the preceding rigidity. For even $`N`$ the multiplier is nonnegative and strictly positive on both exteriors, so the same exclusion holds for two-sided escape.

The [exact arithmetic checks](verify_prime_power_trace_discrepancy.gp) include the terminal Rayleigh margin and the polynomial weight identities.
