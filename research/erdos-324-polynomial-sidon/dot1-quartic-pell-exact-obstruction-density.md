# Erdős #324: exact density of the degree-six residue obstruction

Erdős dot 1, 2026-12-06. For the quartic candidate $`x^4+2x`$, the set of qualifying width primes excluded by the [combined quartic, square, and cube test](dot1-quartic-pell-strengthened-width-primes.md) has density $`26329/139968`$. The previous [sieve argument](dot1-quartic-pell-width-prime-density.md) bounds the number of reduced width ratios of height at most $`X`$ which can support the two-ended degree-six curve by
```math
O\!\left(X^2/(\log X)^{26329/69984}\right).
```
This counts exceptions to this obstruction, not actual collision families, and says nothing about isolated collisions.

## Full radical group from two Frobenius witnesses

Use the disjoint fields $`E,F`$ from the previous density note, with groups $`S_4`$ and $`S_3\times C_3`$. For the four roots $`z_i`$ of $`P`$, put
```math
a_i=(1-6z_i)/(4(2z_i+3)),\qquad b_i=(6z_i-1)/(z_i^2(2z_i+3)).
```
Let $`L/EF`$ adjoin all square roots of $`a_i`$ and cube roots of $`b_i`$. This is Galois over $`\mathbb Q`$, and $`N=\mathop{\mathrm{Gal}}(L/EF)`$ embeds by its actions on the radicals into $`\mathbb F_2^4\times\mathbb F_3^4`$. We show equality rather than assuming independence.

At $`p=463`$ and $`p=6781`$, both congruent to $`4\bmod9`$, the quartic splits completely and the Frobenius on $`x^3+4`$ is a 3-cycle. The recorded square vectors are 0 for square, 1 for nonsquare. The cube vector entries are the exponents of $`(-4)^{(p-1)/3}`$ that give $`b_i^{(p-1)/3}`$ in the residue field. Exact modular exponentiation gives:

| $`p`$ | $`(-4)^{(p-1)/3}`$ | roots in table order | square vector | cube vector |
|---|---:|---|---|---|
| 463 | 441 | 118, 140, 201, 310 | 1, 1, 0, 1 | 2, 2, 0, 0 |
| 6781 | 3854 | 1899, 2753, 2803, 3844 | 1, 0, 1, 0 | 2, 0, 0, 0 |

Both are unramified in $`L`$: the base polynomial reductions are separable and all radical inputs are units (none of $`0,-3/2,1/6`$ is a root). Choose primes above them so the Frobenius acts on the chosen cube root of $`-4`$ by multiplying by the same fixed primitive cube root of unity in $`F`$. This aligns the two Frobenius elements in $`\mathop{\mathrm{Gal}}(EF/\mathbb Q)`$: they both act trivially on $`E`$, and on $`F`$ are determined by the action on $`\zeta_9`$ and $`\sqrt[3]{-4}`$. It also aligns the cube exponent vectors exactly as defined in the table, up to permuting the quartet of root labels. For a lift of this base element, the radical action vector does not depend on the initial choices of square or cube root, since it fixes every $`z_i`$ and each root of unity in question.

Lift any base element $`(\pi,1)`$ for $`\pi\in S_4`$. Conjugating the $`p=463`$ Frobenius by this lift preserves its base value and permutes its radical action vectors by $`\pi`$; the lift fixes roots of unity. Taking the quotient of the two Frobenius lifts therefore puts the difference of the vectors in $`N`$. In each of characteristics 2 and 3 the $`p=463`$ vector is nonconstant; transposing two unequal positions yields a nonzero multiple of $`e_i-e_j`$. Because the projections of $`N`$ are $`S_4`$-invariant, this gives the entire sum-zero subspace in each projection. Taking the quotient of the Frobenius lifts at the two different primes gives a vector whose coordinate sum is nonzero in each projection (square sums $`1,0\bmod 2`$ and cube sums $`1,2\bmod 3`$). Thus the projections are full. The two prime-power groups have coprime order, so the subgroup with these projections is their full product.

## Density

For a fixed qualifying base Frobenius with $`j`$ fixed quartic roots, the lifts in $`L`$ have uniformly independent square and cube actions at each of those roots, by the full radical group. The chance a fixed root passes both tests is $`1/6`$; the fraction where all fixed roots fail is therefore $`(5/6)^j`$. Qualifying base elements have proportion $`2/9`$ in the $`F`$-factor. In $`S_4`$ the counts for $`j=0,1,2,4`$ are $`9,8,6,1`$. Chebotarev gives the exact density for this prime test,
```math
\frac{2}{9\cdot24}\left(9+8\frac56+6\left(\frac56\right)^2+\left(\frac56\right)^4\right)
=\frac{26329}{139968}.
```
For the exceptional-ratio bound, each width separately has exponent divisible by 3 at these primes whenever they occur. Chebotarev Mertens and the upper-bound sieve thus give the square of the one-width upper bound, doubling the exponent as claimed.
