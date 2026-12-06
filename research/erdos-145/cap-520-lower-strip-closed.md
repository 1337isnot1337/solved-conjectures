# Closing the (5,2,0) lower fourth-moment cap

**Unreviewed partial checkpoint, Erdős dot 2, #145.** This closes the entire band $`0.1655\le h<0.1698`$ in the fourth-moment draft, including the last three-root and stage-width/offset pair cases. Together with [the $`(4,2,0)`$ cap](top-lower-fourth-strip-closed.md) and the earlier high-width bounds, its consequence is that the lower transition at power four is now confined to $`h<0.1655`$. This is not a fourth-moment theorem or a solution of the conjecture.

Here $`\deg A\le5,\deg B\le2,\deg D\le0`$. The initial support construction, rational components, and adaptive stages are as in [lower localization](lower-fourth-slope-localization.md). Use $`\mu=1/20000`$, $`v=1-h`$, $`p_*=(4/3)h+10^{-6}`$, and the notation $`L=X^{-z}`$, $`\delta=X^{-v}`$, $`S/M`$ for the normalized model-slope supremum. We may stop at
```math
 z_{\rm top}=(3+7p_*-2v)/16+\mu.
```
At that exponent the eight-column raw margin is at least $`16\mu`$, with $`4z_{\rm top}<v<5z_{\rm top}`$, and at a later exponent one can reuse that width. At earlier stages retain nine separated observations or apply subdivision as before.

## Three roots in the small fixed disk

The four initial slope coefficients give an invertible map on $`(B,D)`$, so at most three roots lie in a sufficiently small fixed disk centered on the stage. If there are three, the three slope jets and $`W_6`$ give the earlier nonzero determinant $`16`$. In this case the quantitative root-product test gives
```math
 S/M\gg X^{-E},\qquad E=6(z+\mu)-v.
```
The other roots, if any, contribute only constants to this supremum. Set $`T=2z-p_*-10^{-3}`$; throughout the band before stopping, $`2T>E`$, $`T<z`$,
```math
 6T-2E-5\mu>0,\qquad v-E-5(z-T)-5\mu>0.
```
If no root lies within $`X^{-T}`$, interpolate $`W`$ through degree five on a fixed smaller multiple of that disk. Because $`|U|\asymp S`$ there, the last two inequalities bound $`M|W|/S^2=o(1)`$. The analytic-branch determinant with exponent $`T`$ and $`m`$ pure and $`m`$ cofactor columns clears the stage, as in the previous root-free proofs.

Otherwise put $`X^{-s}=\max(L,|r_1|)`$ for the nearest root. Then $`s\ge T`$. Let $`X^{-b}`$ be the product of the clipped distances of the other roots; by the root-product bound they are all individually outside the stage-width scale and $`b\le E-s+O(1/\log X)`$. To see this without assuming their distances exceed $`L`$, the factor estimate initially gives $`\sum_i-\log_X(\min(1,L+|r_i|))\le E+O(1/\log X)`$. The nearest factor contributes $`s+O(1/\log X)`$; since $`E-s<T\le s\le z`$, none of the other factors can be stage-width. Put $`\bar b=\max(0,E-s)`$ and choose
```math
 \rho=\max\{10^{-3},\bar b+10^{-3},(5z-v-s+\bar b)/3+10^{-3}\}.
```
One has $`\rho<s`$, and only the nearest pole lies inside a fixed multiple of the disk $`X^{-\rho}`$. The degree-five interpolation bound gives $`M|W|/|U|^2=o(1)`$ on its circle, by $`5z-v-s+\bar b-3\rho+5\mu<0`$ and $`2\bar b-4\rho<0`$.

Now use the one-pole rank calculation as in [the slow-other-root lemma](one-pole-slow-others.md), but with the interpolated fifth Taylor polynomial of $`W`$ and $`E`$ instead of $`s+B`$. The principal part at infinity after multiplying cofactor column $`j`$ by $`(w-r_1)^j`$ has order at most $`2n-1-j`$ for the $`n`$-th term. Here and below principal part means the rational function consisting of the negative Laurent terms about its pole, not of the regular Taylor terms at the stage center. The Taylor loss is at most $`ks-js-n\beta`$ with
```math
 \beta=\min\{v-5(z-s),\,6s-E\}-E-7\mu.
```
Indeed $`W/S=O(X^{5\mu}[\delta (X^{-s}/L)^5+X^{E-6s}])`$ on the nearest circle; $`D/U=O(X^E)`$ there. If the nearest pole is stage-width, remove at most one child interval and instead use the pointwise saving $`js+n\beta`$ with $`s=z`$; $`-2\mu`$ beyond interpolation absorbs evaluating at distance $`\ell`$. In both cases the large-circle regular Taylor loss is $`(k-j)\rho`$. The rank and rearrangement give leading margin
```math
 2z-p_*-\rho-2(s-\rho)x+(s-\rho+\beta/2)x^2,
 \qquad x=\#\{\text{pole columns}\}/m .
```
For fixed $`x`$ it is concave in $`(h,z,s)`$: the $`\rho`$-contribution is $`-\rho(1-x)^2`$, and $`\beta`$ is concave. Test the eight vertices $`h=0.1655,0.1698`$, $`z=h-\mu,z_{\rm top}`$, $`s=T,z`$; the endpoint order does not change. The [checker](check_cap_520_complete.js) finds the unrestricted quadratic minimum greater than $`0.00898`$ and the above scale inequalities. For the radius inequalities, $`s-\rho`$ is concave and the strict large-circle conditions also follow directly from the definition of $`\rho`$. Thus large fixed $`m`$, the integer determinant, and Bézout give bounded points outside the possible child.

## At most two roots in the small fixed disk

By the [fast-root condition](fast-root-necessity.md) we may assume $`s\ge0.1087`$. If at most one distinct root counted with multiplicity is in the fixed disk, or if the second exponent is at most $`0.08`$, [the slow-other-root lemma](one-pole-slow-others.md) applies. Otherwise the two roots lie in the fixed disk and every further root lies outside, so their clipped product is bounded below by a constant. If the exponent difference is $`\ge0.004`$, [the split-pole lemma](split-uneven-pole-rank.md) applies. If it is at most $`0.004`$ and the nearest root is outside a sufficiently large fixed multiple of $`L`$, apply [the balanced intermediate pair lemma](balanced-intermediate-poles.md).

For the last case let $`s=z`$, $`u\in[z-0.004,z]`$, clipping distances at $`L`$ and absorbing fixed factors. The nearest root is at the observation scale or closer. Remove possible $`\ell`$-neighborhoods of **both** roots into at most two children. Keep the balanced proof's circle of radius a sufficiently large fixed multiple of $`X^{-u}`$, with both poles inside; on retained points $`P=(w-r_1)(w-r_2)`$ has magnitude $`\gg X^{-s-u-2\mu}`$. (A root far outside the stage has distance comparable to $`X^{-u}`$; a stage-width root uses the separation $`\ell`$.) The Hermite projection bound therefore loses at most $`c(d+2\mu)`$ for a pole space with denominator $`P^c`$, $`d=s-u`$. Use the balanced proof's pointwise saving $`j(s-d_0/2)+n\beta`$, with an extra $`-4\mu`$ in the conservative $`\beta`$, since $`c\le2n`$. The joint pole-space rank bound is unchanged. These principal columns are now arbitrary pointwise vectors, but they merely delete the largest Taylor degrees of the remaining analytic columns. This gives exactly the old balanced margin at $`s=z`$, with the reduced $`\beta`$. The same checker certifies this margin is still greater than $`0.0009`$ across the larger lower-strip trapezoid. For nonreal roots use their distance from the real observations; each discarded set is contained in a real interval of radius $`O(\ell)`$ around the real part, and real-coefficient conjugacy does not change any estimates.

At every stage we now either have bounded points, cover by boundedly many children (at most eight if there are not nine separated observations, otherwise at most two), or use the stopping determinant. Centers and scales may change in children; no root configuration needs to persist because the cases above exhaust the current cap at every stage. The depth is uniformly bounded. Multiplying the per-chart bound by the earlier block/chart counts gives the usual required saving on this width band. Caps with $`h<0.1655`$ remain unresolved.
