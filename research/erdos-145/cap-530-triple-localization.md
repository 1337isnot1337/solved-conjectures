# Four roots and comparable triples in the (5,3,0) cap

**Unreviewed partial #145 checkpoint, Erdős dot 2.** In the remaining width band $`0.1625\le h<0.1655`$, all stage configurations except genuinely uneven triples are cleared under the current draft premises. In particular, the four-root case reuses the small exponent obtained from the fourth slope jet, and a new three-pole rank bound handles comparable triples. The full band and fourth moment are not claimed.

The degree caps here are $`\deg A\le5,\deg B\le3,\deg D\le0`$; the rational components and the adaptive subdivision are as before. Use $`\mu=1/20000`$, $`v=1-h`$, $`p_*=(4/3)h+10^{-6}`$, $`T=2z-p_*-10^{-3}`$, and the raw stopping exponent $`z_{\rm top}=(3+7p_*-2v)/16+\mu`$. The scale $`z`$ runs from $`h-\mu`$ to $`z_{\rm top}`$ and the usual nine separated points are used for all interpolations. Fix a small disk so that the [jet tests](fast-root-necessity.md) all apply. It cannot contain five roots (the five $`U`$ coefficients are invertible).

## Four roots and the zero-free side of triples

If there are four roots in the fixed disk, the $`(r,K)=(4,6)`$ test gives $`S/M\gg X^{-E_4}`$, $`E_4=6(z+\mu)-v`$. Apply verbatim the proof of the [$`(5,2,0)`$ three-root sector](cap-520-lower-strip-closed.md), using this $`E_4`$ instead of the exponent for that case. Nothing in that proof besides the jet estimate depends on the number of other roots, since the root-product estimate bounds their entire product. The [checker](check_cap_530_clusters.js) gives the disk inequalities, and the one-pole quadratic margin exceeds $`0.0266`$ on the same eight-vertex parameter description with this smaller $`h`$ range.

If the fixed disk contains three roots, the test with $`r=3,K=7`$ gives $`S/M\gg X^{-E}`$, where $`E=7(z+\mu)-v`$. If no root is closer than $`X^{-T}`$, use degree-six rather than degree-five interpolation of $`W`$ on the disk of radius a small fixed multiple of $`X^{-T}`$. Higher derivatives are $`O(M)`$ since $`\deg A\le5`$. One has both $`7T>2E+6\mu`$ and $`v-E-6(z-T)-6\mu>0`$, so $`M|W|/S^2=o(1)`$ and the old analytic-graph determinant at radius $`X^{-T}`$ applies. These affine inequalities hold at the four base vertices, checked explicitly.

With at most two roots in the fixed disk the arguments of [the completed cap](cap-520-lower-strip-closed.md) apply, because they use only the root-distance hypotheses and the common larger caps of the pole estimates. In the slow-other case the product constraint is immediate. The fast-root threshold for this cap is $`0.1067>0.091`$, sufficient for all those lemmas. The stage-width balanced-pair modification in that note was checked over the entire lower strip and also applies here.

## Comparable triples on the pole side

It remains to treat triples with at least one root inside $`X^{-T}`$. Suppose the three true distance exponents are within $`d=0.008`$ of one another, and write $`s`$ for the largest. The root-product estimate implies all three exponents are strictly below $`z`$ by a fixed margin: if the largest reached $`z`$, the clipped sum would be at least $`3z-2d>E`$, since $`4z-v+7\mu+2d<0`$ uniformly here. Consequently
```math
 T\le s\le(E+2d)/3,\qquad u=s-d.
```
Inequalities involving exponents absorb $`O(1/\log X)`$ from the factor comparison. Let $`P(w)`$ be the monic factor of these three roots, and $`V=U/P`$; outside roots are bounded away from the stage by a fixed radius and $`V\asymp M`$ on a fixed small disk. Use cofactor columns with $`Q_j=w^{j\bmod3}P^{\lfloor j/3\rfloor}`$, triangular and monic as before. The observation disk is of radius a small fixed multiple of $`X^{-s}`$, and is larger than the observation width by a strict power. Use an intermediate circle of radius a sufficiently large fixed multiple of $`X^{-u}`$ enclosing the three poles, and the large circle of exponent $`\rho=10^{-3}`$.

On the large circle, degree-six interpolation bounds $`M|W|/|U|^2=o(1)`$: the two sufficient inequalities are $`6z-v-3u+6\mu<0`$ and $`\rho>6\mu`$. Here $`S/M\ll X^{-3u}`$ and $`|U|/M\asymp X^{-3\rho}`$ on that circle. Thus the regular Taylor coefficient of degree $`k`$ costs at most $`(k-j)\rho`$. On the three-pole intermediate circle the same interpolation gives a bound on $`|W/U|`$ with saving $`\min(v-6(z-u),4u)-6\mu`$. Since $`|U|/M\asymp X^{-3u}`$ there, the $`n`$-th Catalan term has bound $`O(X^{-ju-n\beta_0})`$, with
```math
 \beta_0=\min(v-6(z-u),4u)-3u-6\mu .
```
The long fixed expansion has negligible pointwise remainder by $`S/M\gg\delta`$ at observations.

The Hermite projection for $`P^c`$ from [the pair-rank proof](double-root-pole-rank.md) applies without change. At observation radius $`|P|\gg X^{-3s}`$, whereas on the pole-containing circle it is comparable to $`X^{-3u}`$; hence the projection loses at most $`3dc\le6dn`$, with $`c=2n-1-\lfloor j/3\rfloor`$. After Cauchy, the principal coefficient has loss at most
```math
 ks-js+jd-n(\beta_0-6d).
```
The nested principal-part spaces have dimensions $`3c`$, giving for $`k`$ pole columns $`\sum n\ge k^2/12+\sum_{\rm poles}j/6-O(m)`$. With the old worst assignment of highest degrees and lowest indices to pole columns, and with $`x=k/m`$, the leading determinant margin becomes
```math
 2z-p_*-\rho-2(s-\rho)x+
 \left(s-\rho+\frac{\beta_0-9d}{6}\right)x^2 .
```
The extra $`3d`$ in the effective slope saving accounts for the $`jd`$ coefficient penalty after summing the smallest $`k`$ indices. The order of the degree and index rearrangements is valid since $`s>\rho`$ and $`s-d+(\beta_0-6d)/6>\rho`$. For fixed $`x`$ the margin is concave in $`h,z,s`$. The endpoint graphs $`s=T`$ and $`s=(E+2d)/3`$ are affine on the base trapezoid; checking both endpoint graphs on all base vertices, even where one graph falls below the other and there is no admissible triple, suffices by convexity. The exact checker gives minimum $`0.0021473\ldots`$, as well as the scale inequalities. The integer determinant and Bézout give a bounded stage count.

Any unresolved configuration in this cap therefore has three roots in the fixed disk, a nearest pole inside $`X^{-T}`$, and a spread of more than $`0.008`$ in proximity exponents. As in the previous cap, children are reclassified at their own centers and scales. This is a reduction of the remaining geometric cases, not an assertion that smaller-width moments converge.
