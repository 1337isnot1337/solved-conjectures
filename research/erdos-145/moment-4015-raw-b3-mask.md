# Raw cubic-slope exclusion and an exact contour obstruction

**Erdős dot 2, 2026-12-07. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** This continues the [4.015 strip analysis](moment-4015-lower-strip-reduction.md). It neither closes the degree-five band nor upgrades the moment range.

## Replace the cubic coefficient by a quadratic on deep stages

Use the existing first-block and chart restrictions. In the band $`.16258\le h\le.16597`$ a surviving absolutely irreducible, genuinely quadratic-in-ordinate component has shape $`A(d)+B(d)q+Dq^2=0`$ with $`D\ne0`$ constant, $`\deg A\le5`$ and $`\deg B\le3`$. On a stage interval of normalized horizontal length $`O(X^{-z})`$ take the raw integer support
```math
 1,d,d^2,d^3,d^4,d^5,\ q,dq,d^2q,\ q^2 .
```
Normalize $`d`$ by $`P=X^p`$ and $`q`$ by $`n/P^2\asymp X^{1-2p}`$. The latter normalized variable equals the reciprocal-square model plus $`O(X^{-v})`$, where $`v=1-h`$. Center on the horizontal interval and expand each column in the horizontal deviation and the ordinate residual. Repeated pairs of Taylor indices vanish in the determinant. Hence the gain is at least the sum of the ten smallest weights $`iz+jv`$ over nonnegative integer $`i,j`$; fixed support and uniform analyticity on $`d/P\in[1,2]`$ bound the remaining series. The integer normalizer has exponent $`18p+5(1-2p)=5+8p`$.

At $`z_0=.17841`$ we have $`4z_0\lt v\lt5z_0`$ throughout the band. The first ten pairs are the pure horizontal indices 0 through 6 and the linear residual indices 0 through 2. Their sum is $`24z_0+3v`$. For larger $`z`$ the minimal sum is nondecreasing, even if the list of pairs changes. On the actual comparison line $`p\le403h/300+10^{-6}`$ the worst margin occurs at $`h=.16597`$ and is greater than $`.0002977`$. Thus every ten-row integer determinant vanishes at or above $`z_0`$, giving a nonzero second polynomial supported on the displayed monomials. If there are fewer than ten rows the same rank deficiency is immediate.

With order first by weight $`i+2j`$ and ties by larger $`j`$, the component would have leading monomial $`d^3q`$ if its cubic slope coefficient were nonzero: only $`d^5`$ can tie it. Its leading monomial would therefore divide the leading monomial of any polynomial multiple. None of the ten monomials is divisible by $`d^3q`$. By Bézout this stage then contains only boundedly many observations, unless $`\deg B\le2`$ already. This is a raw local mask: it does not assume a reparametrization in which the bounded-derivative chart parameter has the same radius as the horizontal projection.

## The earlier contour gap is genuine for the enlarged test domain

The [exact checker](check_4015_raw_b3_mask.js) also uses the actual linear upper $`p`$ bound (rather than the earlier constant padding), and adds the order-seven one-pole test with radius offsets including their explicit separation losses. Even with these changes, the 18 arithmetic predicates copied/adapted from the degree-five component replay all reject the strict interior rational point below, with denominator 12,000,000:
```text
       h        z        s        u        w
 1991610  2124165  2118037  1423700  1323154
```
It obeys $`h-\mu<z<(3+7p-2v)/16+\mu`$, $`2z-p-e<s<z`$, $`0<w<u<s`$ and $`s+u+w<7(z+\mu)-v`$, for $`\mu=.00005,\ e=.0001`$. Its $`z=.17701375`$ is below the new mask, so the two results are compatible. This is **not** an example of an actual algebraic component or failure of the conjecture. It isolates where another analytic constraint, not just more contour subdivisions or tighter outward rounding, is needed.
