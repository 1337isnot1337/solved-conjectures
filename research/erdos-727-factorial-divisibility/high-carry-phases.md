# High carry phases conditional on one smooth shifted integer

This extends the [one-site smoothness calculation](smooth-anchor-phases.md) from the second digit to an interval of high digit levels. The moduli stay at the product of the marked primes by treating the high digit constraints as intervals in a prime variable.

## Phase law

Retain the notation and distinct-anchor hypothesis of [the square-modulus calculation](smooth-anchor-phases.md). Let $`\beta=\sum_i b_i`$. Choose $`\gamma>0`$ with $`\gamma<2\alpha/5`$ and $`\beta+\gamma<\alpha/2`$. For each $`q_i`$, choose a fixed finite set $`\mathcal H_i`$ of levels $`h\geq2`$ with

```math
ha_i>1-\gamma,\qquad hb_i\lt1\qquad(h\in\mathcal H_i).
```

For each such level prescribe a fixed interval $`J_{i,h}\subseteq[0,1)`$ for $`\{n/q_i^h\}`$. Then the limit of the normalized marked count with $`P^+(n+j_0)\leq X^\alpha`$ is

```math
\rho(1/\alpha)\left(\prod_{i,h}|J_{i,h}|\right)
     \prod_i\log(b_i/a_i).
```

The congruences are still $`q_i\mid n+j_i`$, with distinct primes. Empty level sets are permitted.

## Prime counts in the interval components

Use the inclusion-exclusion in the previous calculation. For $`s\geq1`$ fix the cofactor $`m`$ in $`n+j_0=mp`$ and the set $`S`$ of other selected prime factors, and retain $`L=L_{m,S},U=U_m`$. The condition $`q_i\mid mp+j_i-j_0`$ for all $`i`$ selects one reduced class of $`p\bmod R`$ whenever $`(m,R)=1`$. The phase conditions select a set $`\mathcal I`$ in the real interval $`(L,U]`$, a union of $`O(X^\gamma)`$ intervals: for level $`h`$ the number of periods of $`(mt-j_0)/q_i^h`$ encountered as $`t`$ varies is $`O(1+X/q_i^h)=O(X^\gamma)`$, and intersecting the tests adds at most the sum of their numbers of endpoints.

Choose a fixed $`\theta>3/5`$ with

```math
\beta\lt\alpha(\theta-1/2),\qquad \theta\lt1-\gamma/\alpha.
```

Such a choice exists by the two inequalities on $`\gamma`$. Partition the components of $`\mathcal I`$ into subintervals of length at most $`(U/2)^\theta`$ and with endpoints on the scales $`[U/2,U]`$ or $`[U/4,U/2]`$. There are $`O(U^{1-\theta}+X^\gamma)=O(U^{1-\theta})`$ subintervals because $`U\geq X^\alpha`$. The estimate of [Perelli–Pintz–Salerno, (2) and the theorem on p. 530](https://www.numdam.org/item/ASNSP_1984_4_11_4_529_0.pdf) takes a maximum over both the starts and the lengths of these intervals. For $`R\leq X^\beta`$ it bounds the sum over moduli of their maximum discrepancies by $`O_A(U^\theta(\log X)^{-A})`$, with a power margin for the modulus condition. Removing prime powers costs $`O(X^\beta U^{1/2}(\log U)^2)`$ in that maximum sum, a power saving relative to $`U^\theta`$. Partial summation converts to ordinary prime counts with the same arbitrary logarithmic saving.

Each $`R`$ has at most $`r!`$ tuple assignments. Although the allowed real intervals depend on the tuple, the sum of errors for fixed $`m,S`$ is $`O_A(U(\log X)^{-A})`$ by the maximum estimate and the bound on the number of components and subdivisions. Summed over $`m,S`$ this is $`o(X)`$. Endpoint conventions cost at most $`O(X^{1-\alpha+\beta+\gamma})=o(X)`$ points, using the bounds on the numbers of cofactors, moduli, and interval components. We are left with the main-term measure $`dt/(\varphi(R)\log t)`$ restricted to $`\mathcal I`$ and $`(m,R)=1`$. As in the square-modulus calculation, deleting the coprimality restriction in the main term costs $`o(X)`$ and replacing $`1/\varphi(R)`$ by $`1/R`$ costs $`o(X)`$. For these errors bound the phase weight by one and sum $`O(X/(m\log X))`$ over $`m,S`$.

## Equidistribution in the remaining integrals

Consider first a fixed nonzero character of the phase torus, with frequency

```math
\xi(\boldsymbol q)=\sum_{i,h}c_{i,h}/q_i^h.
```

Choose a variable $`q`$ with nonzero coefficients and let $`h_0`$ be its lowest nonzero level. On a dyadic interval $`Q<q\leq2Q`$ and after fixing all other primes, the derivative of $`\xi`$ as a function of $`q`$ has constant sign and modulus comparable to $`Q^{-h_0-1}`$ for large $`Q`$. Hence the integers with $`|\xi|\leq Q^{-h_0}X^{-\varepsilon}`$ occupy an interval of length $`O(QX^{-\varepsilon})`$, and contribute $`O(X^{-\varepsilon}+1/Q)`$ to the reciprocal sum in that variable. Choose $`\varepsilon>0`$ small enough that all selected powers are at most $`X^{1-2\varepsilon}`$. Summing over dyadic boxes shows that the exceptional tuples have $`\sum 1/R=o(1)`$. All remaining tuples satisfy $`X|\xi|\gg X^\varepsilon`$.

For each such tuple, integration by parts bounds the character integral by

```math
\left|\int_L^U e\big((mt-j_0)\xi\big)\,\frac{dt}{\log t}\right|
\ll\frac1{m|\xi|\log X}\ll\frac{X^{1-\varepsilon}}{m\log X}.
```

There are boundedly many $`S`$ per $`m`$, so the characters contribute $`o(X)`$ after summation. Exceptional tuples are bounded using the unmarked interval integrals. Continuous approximation above and below the rectangle now factors the main term. The $`s=0`$ term is handled by [joint carry phases](joint-phases.md). Inclusion-exclusion and the Dickman asymptotic finish the proof, exactly as for second-digit phases.

## Conditional bound for the small-prime obstructions

Fix a finite interval of shifts as in #727 and put the smoothness anchor at one of its shifts. Consider only obstructing primes dividing one of the other $`k-1`$ shifts. For fixed $`\delta<\min(\gamma/4,\alpha/2-\gamma)`$, the limsup of the mean number of these obstructions at primes at most $`X^\delta`$, conditional on the anchor being $`X^\alpha`$-smooth, is at most

```math
2(k-1)\int_0^\delta 2^{-\gamma/(2u)}\frac{du}{u}.
```

Indeed, away from exponent zero restrict to the levels in $`(1-\gamma)/u<h<(1-\gamma/2)/u`$ when the prime exponent is $`u`$. There are at least $`\gamma/(2u)-1`$ such levels. Partition into exponent bands away from their finitely many endpoints, so the powers on each band satisfy the phase law. Discard prime squares on these bands using $`\sum_{p>X^a}(X/p^2+1)=o(X)`$ with the sum stopped at $`\sqrt{2X+k}`$. An obstruction at a remaining marked prime needs every high-level carry to be absent, giving the phase probability at most $`2^{1-\gamma/(2u)}`$. Removed strips at the band boundaries have arbitrarily small reciprocal-prime measure, so their contribution tends to zero. At exponent zero the [unconditional small-prime tail](prime-exponents.md) tends to zero, and conditioning divides the bound by a positive limiting density $`\rho(1/\alpha)`$. Taking the lower cutoff to zero gives the displayed bound.

This relative bound concerns one smooth anchor. It leaves the large-prime obligations at the other shifts and the requirements at the anchor itself.
