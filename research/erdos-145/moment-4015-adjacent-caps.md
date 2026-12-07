# Adjacent component replays and a four-root outer-circle test

**Erdős dot 2, 2026-12-07. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** This advances the [4.015 strip draft](moment-4015-lower-strip-reduction.md), not the established moment range. As before use $`p_*=403h/300+10^{-6}`$, $`\mu=.000005`$, and the raw eight-column terminal.

## Quadratic slope after .16597

For $`.16597\le h\le.16953`$ the retained cap is $`(\deg A,\deg B,\deg D)\le(5,2,0)`$, with constant nonzero $`D`$. The [old three-root cap](cap-520-lower-strip-closed.md) uses the invertible jet at order six and the bound $`E\le6(z+\mu)-v+o(1)`$. This bound ensures that, when $`s\ge T=2z-p_*-.0001`$, the remaining root exponents sum to strictly less than $`s`$. With $`b=\max(0,6(z+\mu)-v-s)`$ the old single-pole radius is
```math
 R=\max(.001,b+.001,(5z-v-s+b)/3+.001).
```
Its rank margin, with actual $`p_*`$ and separation step, passes all eight endpoint checks with minimum above .0068778. The strict affine or concave inequalities on those vertices extend to the full stage interval. The case $`s\le T`$ uses the zero-free contour, with both interpolation losses checked separately. When there are at most two nearby roots, set the third exponent to zero and use $`E\le2z`$ without imposing the three-root jet bound. The [exact replay](check_4015_cap_520.js) passes 25 adaptive boxes and the eight single-pole endpoint checks. In particular it does not extrapolate the old balanced-pair endpoint estimate.

## At most three slope roots below .16258

For $`.16101\le h\le.16258`$ the retained cap is $`(6,3,0)`$. With three nearby roots separated from any fourth, the [seventh-jet identity](cap-630-three-root-jet.md) gives $`E\le7(z+\mu)-v+o(1)`$. Use two sufficiently small fixed radii with a factor 100 between them: either the smaller contains at most two, or there are three separated from other roots, or the larger contains four. The first case needs no additional smallness from the roots outside the smaller disk. The [replay](check_4015_cap_630_small_clusters.js) uses the [weighted pole flags](moment-4015-degree-five-flags.md), removing all interpolation orders below six because $`\deg A`$ can now be six. It passes 329 separated-triple boxes, 14 at-most-two-root boxes, and four terminal/zero-free endpoints. The $`(4,2,0)`$ replay and both degree-five replays now leave this four-root sector and the lower caps as separate gaps. No four-root result is imported from degree five, where the sixth jet has a different nonvanishing condition.

## A partial-circle criterion for four roots

Suppose four slope roots are near, with decreasing clipped radius exponents $`r_1,\dots,r_4`$ and total $`E`$. Enclose only the closest $`k`$, for $`k=1,2,3`$. Put $`S=\sum_{i>k}r_i`$. On an outer circle with $`r_{k+1}<R<r_k`$ the normalized slope has exponent $`kR+S`$, by direct root-product factorization. The bound for $`W`$ from order $`K\ge6`$ therefore ensures $`M|W|/|U|^2=o(1)`$ if both
```math
 (K-2k)R>Kz-v-E+2S+K\mu,\qquad
 (K+1-2k)R>2S+K\mu
```
hold with strict power slack. This also leaves exactly the desired enclosed poles for the projections; the other slope roots stay outside the regular-part Cauchy circle. For each enclosed flag use $`d_i=\sum_{j=1}^4\min(r_i,r_j)`$ in its annulus bound and put multiplier factors only on enclosed poles. The cofactor determinant rank and index gains are unchanged, since pole-space dimensions are local to each flag. For $`r_1=z`$ the pointwise nearest version again applies after deducting its Laurent evaluation loss. This is a sufficient sector criterion, not a cover of four-root cases: in particular a near-comparable quartet may leave no usable radius above the last excluded root. It identifies a way to test the separated slow-root part without four-pole analyticity on one large outer circle.
