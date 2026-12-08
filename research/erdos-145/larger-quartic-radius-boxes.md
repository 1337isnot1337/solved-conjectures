# Larger coefficient boxes for the quartic analytic-radius test

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** This relaxes several of the coefficient conditions in the [strong cluster test](strong-cluster-quartic-radius.md) at the proposed width .1775. It does not prove the proposed fixed-width bound or the all-orders conjecture.

Use the [centered quartic](quartic-slope-double-graph.md) with $`u_2=c+6D`$ and the same inverse-square model. The quartic-only terminal exponent can be moved from .2055 to .1981: $`4(.1981)\lt v\lt 5(.1981)`$ and the linear-in-ordinate raw rank test has positive margin $`15(.1981)+v-3-3(.2645)=.0005`$. It is independent of any quartic quadratic in the ordinate.

## The two jet alternatives

At each nonterminal stage, use seven separated points with $`\ell=X^{-(z+\mu)}`$, or use boundedly many next-scale children. Center at a point with maximum vertical slope and write $`\alpha=|a|`$. The coarse transverse case is already covered, so we may take $`a=O(X^{-.004})`$. At the seven samples $`W=O(\delta(\alpha+\delta))`$, $`\delta=X^{-v}`$. Bounded derivatives and $`4(z+\mu)\lt v`$ show that the first five jets of $`W`$ (indices 0 through 4) are $`o(1)`$ by divided differences. If the fifth jet is larger than a fixed small threshold $`\kappa`$ in magnitude, the fifth divided difference gives $`\alpha\gg X^{-(5(z+\mu)-v)}`$.

If instead $`|W_5|\le\kappa`$, and both $`b,u_2=o(1)`$, then
```math
 W_5=-6a+5b-4u_2+3e,\quad
 W_6=-a+\tfrac23b-\tfrac13u_2-\tfrac43W_5+16D .
```
Consequently $`|e|=O(\kappa)+o(1)`$. The normalized coefficients have maximum bounded below: therefore $`|D|\gg1`$ when $`\kappa`$ is sufficiently small. Indeed $`c=u_2-6D`$, and each pure coefficient through degree four is controlled by the first five residual jets and $`a,b,c,D`$. Hence $`|W_6|\gg1`$, yielding $`\alpha\gg X^{-(6(z+\mu)-v)}`$. In the pure case $`e=0`$, $`W_4=o(1)`$ moreover gives $`C_4=9D+o(1)`$, and the top pure quartic coefficient in the original ordinate coordinates is the same. Upper and lower bounds on these jets persist in the stage, up to bounded normalization factors and $`O(X^{-z_0})`$ errors; alternatively apply the dichotomy anew at the chosen center.

## Use the size of the residual, not just convergence

Write $`\alpha\asymp X^{-s}`$. When $`|b|\ll X^{-B}, |u_2|\ll X^{-C}`$ use a sufficiently small fixed multiple of radius $`X^{-r}`$ with
```math
 g=5(z+\mu)-v,\qquad r=\max(0,s/3,(s+g)/5,s-B,(s-C)/2).
```
The exponent checks ensure $`r\lt z-5\mu`$. The coefficient bounds persist under recentering by $`B\le C+z_0,\ B\le2z_0,\ C\le z_0`$. Degree-five interpolation gives $`W=O(R^6+\alpha R^5 X^g)`$ on the disk of radius $`R`$; the terms with factors $`R^6`$ and $`R^5`$ are small enough that the branch series converges, by reducing the fixed radius prefactor. As in the strong cluster argument, $`|U|\asymp\alpha`$ and all actual ordinates are on the near-model branch. Rather than using just $`E=O(\alpha)`$, retain both savings in
```math
 E=O(R^6/\alpha+R^5X^g).
```
For $`m`$ pure and $`n`$ linear columns the Taylor coefficient loss in degree $`k\ge m`$ in column $`j`$ is at most
```math
 \max\{0,(k-j-6)r+s,(k-j-5)r+g\}.
```
Here $`m\ge n+5`$, so the coefficients of $`r`$ are nonnegative and the loss is convex in $`(z,s)`$. For minimum distinct degrees $`m,\ldots,m+n-1`$, reverse matching is worst: the loss is a convex nondecreasing function of $`k-j`$ with common breakpoints. Any surplus degree costs at most $`r`$, summable since $`r\lt z`$. Thus the minimum determinant margin can be checked at the four vertices $`z=z_0,.1981`$, $`s=0,j_0z-v+.00031`$ for jet index $`j_0=5,6`$ respectively.

## Sizes and supports

The [exact arithmetic](check_1775_larger_radius_boxes.js) gives:

- Fifth jet large: $`B=.035,C=0`$, plain $`32+27`$ columns, minimum margin .47486. Thus no quadratic-coefficient smallness is required in this fifth-jet regime.
- Either jet, plain: $`B=.235,C=.11`$, plain $`85+80`$ columns, minimum 2.704. For the sixth-jet subcase the preceding jet argument applies.
- Fifth jet small, mixed $`e\ne0`$: $`B=.183,C=.057`$, $`80+75`$ columns with the [repeated weight-(1,3) shear](double-quartic-graded-shear.md). Since $`D`$ is bounded below, its coefficient overhead is bounded; the minimum is 4.03475.
- Fifth jet small, pure $`e=0`$: $`B=.22,C=.085`$, $`80+75`$ columns; or $`B=.208,C=.078`$ for $`p\ge.263`$. For $`p\le.25`$ use the plain support. For $`p\ge.25`$, use the weight-$`(1,2)`$ replacement described next. The minima are 3.01725 and 3.58825 in the two boxes.

For the pure shear, every common weight $`w=2k+b\le n+1`$, $`b\in\{0,1\}`$ and $`k\ge2`$, has the original pair $`d^w,d^{w-2}q`$. Replace it by $`d^b q^k,d^{b+2}q^{k-1}`$. In the top graded quotient put $`T=y/w_{\rm coord}^2`$ formally, so $`T^2+\gamma T+\beta=0`$ with $`\beta=C_4/D`$ bounded away from zero and bounded above. The highest-weight pairs correspond to $`1,T`$ and $`T^k,T^{k-1}`$, and the determinant of multiplication by $`T^{k-1}`$ is $`\beta^{k-1}`$. Thus the full replacement is triangular by weight, with bounded nonzero determinant. Its change in integer cost at the given weight is $`(k-1)(2-8p)`$. The sheared cost decreases with $`p`$ on the indicated support. The plain cost increases, and agrees with the sheared one at $`p=.25`$. In the mixed case the cost after replacement increases with $`p`$, as checked explicitly. Each integer support is therefore independent modulo the rationally irreducible quartic and Bézout applies after the determinant vanishes.

These are additional coefficient regions, not an exhaustive quartic classification. In particular the local-radius method alone still loses near separated second- or third-scale slope zeros outside the larger boxes.
