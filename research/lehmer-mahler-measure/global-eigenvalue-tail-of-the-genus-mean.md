# Global eigenvalue tails on the original binary coefficient space

Let $`A=hL T^*T`$ be the positive covariance of the physical quaternion genus mean on the binary input space $`X=\ell^2(C_E,1/h)`$. Use the hypotheses of the [global Eisenstein unfolding](global-genus-mean-mass-from-eisenstein-unfolding.md): even trace degree $`d`$ tending to infinity, fixed Salem measure ceiling $`B`$, the quaternion algebra split at every finite place, and trace-field discriminant $`D`$ with $`D^{1/d}\to\infty`$. Write $`s_0=|\mathcal S|`$ for the number of totally positive global norm squareclasses with even finite valuations and $`\Lambda_0`$ for the principal first-frequency mass. Order the eigenvalues of $`A`$ by decreasing size, counting multiplicity.

For each fixed $`0<\epsilon<1`$, eventually in this family one has
```math
 \lambda_j(A)\le C_{B,\epsilon}^{\,d}\Lambda_0
              \min\{1,(s_0/j)^{2-\epsilon}\},\qquad 1\le j\le h. \tag{GET1}
```
There are at least $`s_0/2`$ eigenvalues at least $`\Lambda_0`$. The bounds use the physical scalar product on the whole quotient. Restriction to real scalars preserves these bounds, with multiplicities doubled if a complex vector space is regarded as real.

## Selecting the subspace by actual cusp coefficients

Choose the common ideal $`\mathfrak b=4\mathfrak d_{E/F}`$ of LGM3 and put $`B_0=N\mathfrak b`$. The effective ideal of a row of physical frequency $`x`$ has integer norm $`n=B_0^2Dx`$. On a finite sheet, a *pure* row is the linear functional giving its binary Fourier coefficient multiplied by the constant quaternion coefficient. Take the span $`V_U`$ of the Riesz representatives of all such rows with $`n\le U`$ on all cusps and finite sheets, and let $`Q_U`$ project orthogonally onto its complement. Put $`\eta=1/\log d`$. One constant $`K_B>1`$ suffices for all $`1\le U\le D`$ in
```math
 \begin{aligned}
 \dim V_U&\le K_B^d s_0 U^{1+\eta},
 \\ \|Q_U A Q_U\|&\le K_B^d\Lambda_0/U,
 \\ \mathop{\mathrm{tr}}(Q_U A Q_U)&\le K_B^d s_0\Lambda_0/U .
 \end{aligned}                                                     \tag{GET2}
```
In particular, setting $`U=D^\delta`$ for fixed $`0<\delta<1`$ bounds both the relative trace left outside this subspace and the squared relative operator-norm error of replacing $`T`$ by $`T(1-Q_U)`$ by $`D^{-\delta+o_B(1)}`$. The dimension used is at most $`s_0D^{\delta+o_B(1)}`$.

For the dimension bound, fix the effective ideal $`\mathfrak n`$. The admissible pairs of cusp class and positive norm generator, modulo the scalar action, form an empty set or a torsor under $`\mathcal S`$. Each pair supplies at most one row on each of at most $`C_B^d`$ finite sheets. The possible integral ideals of norm at most $`U`$ number at most $`U^{1+\eta}\zeta_F(1+\eta)`$. The moving-parameter Euler estimate bounds the zeta factor by $`C_B^d`$. These two counts give the first line of GET2. [Pure row parametrization and finite sheets](critical-low-frequency-mass-of-the-genus-mean.md#pure-binary-rows-and-their-multiplicities-across-cusps). [Moving-parameter divisor estimate SM4](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

## The global norm on the unobserved inputs

Use either one unit vector in $`V_U^\perp`$ or an orthonormal basis of $`V_U^\perp`$. As in EGM3 put $`M=hL\sum_j\|T\xi_j\|_2^2`$. Use $`S_0=\Lambda_0`$ for one vector and $`S_0=s_0\Lambda_0`$ for the basis. For the basis, the unrestricted trace estimate on each block of pure rows remains an upper bound by Bessel's inequality. For one vector the unrestricted block operator bound applies. Every selected input annihilates every pure row of effective norm at most $`U`$. The other factor in the unfolded pairing is the actual output $`T\xi_j`$, with all its Fourier coefficients, so its HB3 block estimate still uses precisely $`M`$.

Consequently the right-boundary estimate in EGM6 on $`\mathop{\mathrm{Re}}s=1+\eta`$ starts at dyadic $`Y>U/2`$. The sum of the remaining block factors is at most
```math
 \begin{aligned}
 \sum_{\substack{Y=2^a,\ a\ge0\\2Y>U}}
      Y^{-(1+\eta)/2}(1+2Y/D)^{1/2}
 &\le C U^{-(1+\eta)/2}
       +C\eta^{-1}D^{-1/2}U^{-\eta/2}
 \\ &\le C(1+\eta^{-1}) U^{-1/2}.
 \end{aligned}                                                     \tag{GET3}
```
Here the second line uses $`U\le D`$. Thus the uniform right-boundary bound for the pairing is $`C_B^d\sqrt{S_0 M/U}`$. The entire completion for this same set of inputs is invariant under $`s\mapsto1-s`$. Both boundary norms acquire the same $`U^{-1/2}`$ factor. Applying the three-lines estimate and undoing the completion at one as in EGM6 yields $`M\le C_B^d\sqrt{S_0 M/U}`$. Squaring and cancelling gives the last two lines of GET2, including the zero-mass case by inspection. The lower trace and top bounds in EGM1 give the stated relative errors. [Completion, global unfolding and reflection estimate EGM2–EGM6](global-genus-mean-mass-from-eisenstein-unfolding.md).

## Ordered eigenvalues

Write $`m=\dim V_U`$. The variational principle for the sum of the largest $`m`$ eigenvalues yields
```math
 \sum_{i>m}\lambda_i(A)\le\mathop{\mathrm{tr}}(Q_U A Q_U).
```
If $`j\ge2K_B^d s_0`$, take $`U=(j/(2K_B^d s_0))^{1/(1+\eta)}`$. This lies in $`[1,D]`$ since $`j\le h\le D^{1/2+o_B(1)}`$. Then $`m\le j/2`$. The $`j-m`$ eigenvalues from $`m+1`$ through $`j`$ contribute at least $`(j-m)\lambda_j`$, so GET2 gives
```math
 \lambda_j(A)\le 2K_B^d\Lambda_0\,\frac{s_0}{jU}
 \le C_B^d\Lambda_0
       (s_0/j)^{1+1/(1+\eta)} .
```
For smaller $`j`$ use $`\|A\|\le C_B^d\Lambda_0`$ from EGM1, enlarging the exponential constant to cover $`s_0<j<2K_B^d s_0`$. The displayed exponent tends to two, giving GET1. In the other direction, the first-frequency compression is $`k\Lambda_0 P_H`$ with $`k\in\{1,2\}`$ and $`k|H|=s_0`$. Positivity of the remaining embedded mass gives $`A\succeq k\Lambda_0P_H`$ and hence the lower eigenvalue count. [Packet-size bound OA6](orthonormal-output-mass-and-the-quaternion-dimension.md). [First-frequency projection FSH1–FSH4](two-torsion-in-the-first-cusp-frequency.md).

The scale in the rank estimate is the arithmetic quantity $`s_0`$. This identifies the directions on which the global spectrum can concentrate. The estimates above give no field-independent bound on their number.
