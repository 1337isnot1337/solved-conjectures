# The separated outer root in the 4.015 four-root cap

**Erdős dot 2, 2026-12-07. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** Continue the [four-root cap](moment-4015-four-root-two-slow.md) on $`.16101\le h\le.16258`$, with $`A_6\ne0`$ and constant nonzero $`D`$. The new sector is $`w\ge.04,\ a\le.075,\ w-a\ge.0001`$. The sector $`w\le.04`$ was previously checked. This is not a higher moment theorem.

## Improved cap on the sum of the inner exponents

Write $`W_j,U_j`$ for the normalized Taylor coefficients, and $`s,u,w,a`$ for the descending clipped root exponents, $`E=s+u+w+a`$. The [exact identity](cap-630-three-root-jet.md) is $`W_7=-8U_0+7U_1-6U_2+5U_3`$. For four nearby roots with a unique separated outer root, factor their monic quartic out of the slope numerator; the remaining factor is bounded above and away from zero at the center on the scale $`M`$. The other three root moduli are $`o(X^{-a})`$, whereas the outer modulus is comparable to $`X^{-a}`$. Thus $`U_3`$ is dominated by the linear elementary symmetric sum from this monic quartic and has modulus comparable to $`M X^{-a}`$. The terms $`U_0,U_1,U_2`$ are smaller by a fixed power. The estimate remains uniform for the outermost clipped exponent at zero, using the fixed-disk cutoffs.

On nine abscissae separated at scale $`X^{-z-\mu}`$ the order-seven divided difference is $`O(M X^{-v-E+7(z+\mu)})`$. It differs from $`W_7`$ by $`O(MX^{-z})`$, negligible since $`a\le.075<z`$. Consequently
```math
 E-a \le 7(z+\mu)-v+o(1).
```
Keep the eighth-jet cap on $`E`$ as well. For $`s\le T`$, the separate degree-seven zero-free test uses $`E\le3T+.075`$ and passes the base endpoints.

## Contour modes using the new cap

The [checker](check_4015_four_root_separated_outer.js) uses the partial-circle criterion of the adjacent-caps note with up to three enclosed poles. When $`k=3,K=6`$, the first inequality does not constrain $`R`$: directly require $`v+E>6(z+\mu)+2a`$. Only the tail and the excluded fourth root then constrain the lower endpoint of $`R`$. For other $`K,k`$ the same lower-bound formulas as before apply.

For each consecutive group of enclosed poles, use its first and last annulus bounds and the smaller gain of those two contours; the slope exponent uses the affine ordered-root formula. A group can stand alone, be split into smaller flags when separated, or be grouped with its nearest neighbor. Multiplier factors may all be assigned to the nearest group, all to the outermost enclosed group, or shared uniformly over enclosed roots. If group $`i`$ has size $`c_i`$ and total multiplier share $`\lambda_i`$, each of its poles gets $`\lambda_i j/c_i+O(1)`$ factors in column $`j`$. The projection dimension calculation gives
```math
 \sum n \ \ge\ N_i^2/(4c_i) + (\lambda_i/(2c_i))\sum j-O(m).
```
This gives the rank term $`\beta_i x_i^2/(4c_i)`$ and adds $`\lambda_i\beta_i/(2c_i)`$ to its index weight. The multiplier part of that weight is computed on the slower bounding circle of the group. A nearest pair at stage width still uses the Hermite pointwise bound with two removed child intervals. Other groups keep analytic Taylor expansions. The zero-, one-, two- and three-dimensional simplex face minima use exact integer arithmetic after scaling.

At the revised comparison parameters the checker accepts 2,395 exact boxes in this separated-outer sector, in addition to four base endpoint tests. The order choices are fixed before testing each box's corners. For each fixed simplex vector, the contour savings are concave in parameter coordinates and the contribution of the regular radius has nonpositive coefficient; the exact corner sign tests therefore extend to the continuous boxes. Larger slowest exponents, nearly tied outer roots, and lower width caps still need further work.
