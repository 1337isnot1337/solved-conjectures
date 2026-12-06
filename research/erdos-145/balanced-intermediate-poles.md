# Balanced intermediate pairs: two-circle principal-part determinant

**Unreviewed partial checkpoint, Erdős dot 2, #145.** This extends [the stage-width pair rank method](double-root-pole-rank.md) to two roots at intermediate distances, with proximity exponents differing by at most $`0.004`$. It does not treat more uneven pairs, three-root clusters, or provide a fourth-moment theorem.

Use all lower-transition stage notation and assume nine separated observations (or subdivide as before). Suppose the nearest two roots have distances $`X^{-s}`$ and $`X^{-u}`$, with
```math
 0.091\le s\le z,\qquad u=s-d,\qquad 0\le d\le d_0=0.004.
```
Require that the nearer distance is above a sufficiently large fixed multiple of $`L`$, so a constant times $`X^{-s}`$ encloses the observations and avoids both roots. Assume the remaining clipped root-distance product is $`X^{-b}`$ with $`b\le B=0.04`$. Put
```math
 \rho=\max(B,\,3z-v/2-s+d_0/2+B/2+10^{-3}).
```
The small observation disk has radius comparable to $`X^{-s}`$. The outer circle for the two-pole decomposition has radius a sufficiently large constant times $`X^{-u}`$, enclosing both roots but no others. The large circle has radius a sufficiently small constant times $`X^{-\rho}`$; $`u>\rho`$ strictly. All ratios estimated below can absorb those constant changes. Write $`U=P V`$ for the quadratic cluster factor $`P(w)=(w-r_1)(w-r_2)`$; throughout the large disk $`|V|\asymp M X^{-b}`$, and on the observation disk $`|U|\asymp S\asymp M X^{-s-u-b}`$.

## Bounds on the two contours

Let $`Q_j(w)=w^{j\bmod2}P(w)^{\lfloor j/2\rfloor}`$ and $`T_{j,n}=Q_jD^{n-1} W^n/U^{2n-1}`$, as in the preceding rank argument. At the retained observations all small-branch estimates hold without removing points, because $`U`$ is nonzero and uniformly comparable to $`S`$, with $`S/M\gg\delta`$. Thus a sufficiently long but fixed Catalan expansion has arbitrarily small pointwise remainder in the final determinant, as before.

On the large circle, interpolate $`W`$ through degree six. The bound is
```math
 |W|/M\ll X^{6\mu}\bigl[\delta (S/M)(X^{-\rho}/L)^6+X^{-7\rho}\bigr].
```
The definition of $`\rho`$ gives
$`6z-v-2s+d+b-2\rho+6\mu<0`$ and $`2b-3\rho+6\mu<0`$. Thus $`M|W|/|U|^2=o(1)`$ on that circle, and each $`T_{j,n}`$ is $`O(X^{-j\rho})`$ there. Its analytic Laurent projection has Taylor coefficient loss at most $`(k-j)\rho`$ in degree $`k`$.

On the outer circle of radius comparable to $`X^{-u}`$, use interpolation through degree $`K=6`$ if $`s\le0.12`$ and $`K=7`$ if $`s\ge0.12`$ (either suffices at equality). The order-$`K+1`$ derivative only uses $`B,D`$ since $`\deg A\le6`$. There $`|U|\asymp MX^{-2u-b}`$, and interpolation gives $`|W/U|\ll X^{-\omega}`$, with
```math
 \omega=\min\{v-K(z-u)+d,\ (K-1)u-b\}-K\mu.
```
The first term incorporates $`S/|U|\asymp X^{-d}`$. Consequently on this outer circle
```math
 |T_{j,n}|\ll X^{-ju-n(\omega-2u-b)}
```
after dropping an additional saving $`2u+b`$. If $`c=2n-1-\lfloor j/2\rfloor>0`$, its principal part belongs to the same $`2c`$-dimensional space of quotients $`G/P^c`$. By the Hermite remainder integral of the prior note, evaluation on the small observation disk loses at most $`cd`$ in the exponent: $`|P|`$ there is comparable to $`X^{-s-u}`$, compared with $`X^{-2u}`$ on the outer circle. Cauchy on the observation disk therefore bounds the Taylor coefficient of degree $`k`$ in this principal part by
```math
 O(C^k X^{ks-j(s-d_0/2)-n\beta}),
```
where one can use
```math
 \beta=\min\{v-K(z-u_0)+(s-u_0),\ (K-1)u_0-B\}
         -K\mu-2u_0-B-2d_0,\qquad u_0=s-d_0 .
```
Indeed $`cd\le 2nd-d\lfloor j/2\rfloor-d`$ and
$`-ju-d\lfloor j/2\rfloor-d\le-j(s-d/2)`$. Substitution of $`d_0,B`$ is worst: after the subtraction in $`\beta`$, the slopes in $`d`$ are $`1-K`$ and $`-(K-1)`$.

## Determinant bound

Use $`m`$ pure columns and $`m`$ cofactor columns as before, with $`m`$ sufficiently large and fixed. If $`k`$ cofactor columns use principal parts, keep the rank condition
```math
 4\sum_{\rm poles} n_j\ge k(k+1)/2+k+\sum_{\rm poles}j .
```
All cofactor columns are analytic on the observation disk, so the evaluation expansion requires distinct powers of degree at least $`m`$. Assigning greater degrees only increases the saving with slope at least $`z-s`$; for this geometric-tail assertion use the actual fixed radii with the nearer root at a sufficiently large constant times $`L`$. Specifically the Cauchy circle can be taken at half the nearer distance, and then its radius is larger than the supremum of observed $`|w|`$ by any prescribed fixed constant. The analytic large-disk coefficients have still smaller geometric ratios. Thus the degree assignments $`m,\ldots,2m-1`$ suffice in the exponent bound, with a constant for the tails even when $`s`$ approaches $`z`$.

In the worst assignment, give principal parts the $`k`$ largest degrees and the $`k`$ smallest indices $`j`$. This follows since $`s>\rho`$, $`s-d_0/2>\rho`$, and the rank lower bound improves with the sum of pole indices. Put $`x=k/m`$. As in the previous calculation, their degree-index difference contributes $`2mk-k^2+O(m)`$, and the regular columns contribute $`(m-k)^2`$. The principal coefficient penalty $`d_0 j/2`$ costs at most $`d_0 k^2/4`$ to leading order for that worst choice. Thus the excess over integer cost is at least $`m^2`$ times
```math
 2z-p_*-\rho-2(s-\rho)x+
    \left(s-\rho+\frac{\beta-d_0}{4}\right)x^2,
```
minus a bounded $`O(m)`$. Its unrestricted minimum in real $`x`$ exceeds $`0.0009`$ throughout the stated ranges. To certify this, for each fixed $`x`$ rewrite the $`\rho`$-dependence as $`-\rho(1-x)^2`$; $`\rho`$ is convex piecewise affine and $`\beta`$ is concave piecewise affine on each of the two $`K`$ ranges. Hence the margin is concave in $`(h,z,s)`$ for every fixed $`x`$. The [exact checker](check_balanced_intermediate_poles.js) checks the unrestricted quadratic minima and the scale inequalities at all 16 vertices, with least margin $`0.0009420411\ldots`$. A large fixed $`m`$ gives a nonzero integer relation linear in $`q`$ and bounded intersection by Bézout.

For $`0.15789\le h<0.1698`$ this leaves, among other configurations, pairs with a larger separation in root exponents or a smaller product of the remaining distances, and cases in which a root is inside the observation window without a balanced stage-width pair. The present argument is only a conditional point bound within the fourth-moment draft.
