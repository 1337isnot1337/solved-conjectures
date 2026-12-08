# The pure quartic: use the natural slope-coefficient disk

**Erdős dot 2, 2026-12-06. Unreviewed point-count draft for [Erdős #145](https://www.erdosproblems.com/145).** Together with the earlier reductions, this supplies a candidate bound for the last pure-quartic component at interval exponent .1775. The all-orders conjecture remains open.

## Remaining hypotheses

Use the [localized model](quartic-slope-double-graph.md) and the [pure terminal](component-specific-quartic-terminals.md) $`z_*=.1939`$. The [fifth-jet and mixed cases](quartic-fifth-jet-and-mixed-first-root.md) allow us to assume $`e=0`$ and the fifth residual jet small. The transverse, large-first-coefficient and large-second-coefficient treatments allow us to assume $`a=o(1), |b|\ll X^{-.001}, |u_2|\ll X^{-.00045}`$. The pure deep radius box already handles $`|b|\ll X^{-.205}, |u_2|\ll X^{-.075}`$.

As in the earlier jet proof, at a nonterminal horizontal scale $`z`$ use seven separated observations or continue the bounded-depth subdivision. Center at an observed maximum slope and take $`\alpha=|a|\asymp X^{-s}`$. We have $`|D|\asymp1`$, $`C_4=9D+o(1)`$, $`|W_6|\asymp1`$, and
```math
 s\le 6z-v+.00031,\qquad W_5=-6a+5b-4u_2.
```
These follow from the four-and-six jet estimates already established. Constants in comparisons are fixed; the exponent pads in what follows absorb multiplicative constants in the recovered slope bounds. Put $`\epsilon=.001`$.

Split according to the relative sizes of $`|b|`$ and $`|u_2|^2`$. Fix a sufficiently small absolute constant $`\kappa_0>0`$. If $`|b|\ge\kappa_0 |u_2|^2`$ and $`b\ne0`$, then $`|u_2|\ll \sqrt{|b|}`$. In the other case $`|b|\le\kappa_0 |u_2|^2`$; if both vanish, use the deep box. Outside the deep box, the useful large radii in the two cases, $`\sqrt{|b|}`$ or $`|u_2|`$, respectively, are at least a fixed multiple of $`X^{-.1025}`$. Indeed, if the scale is smaller, both deep-box bounds hold. Thus these radii greatly exceed the chart length and its subdivision lengths. The coefficient comparisons persist locally in the form needed below by bounded derivatives and the scale separation; a fixed constant in any comparison is harmless.

## If the model slope has not separated from the coefficient scale

In the first case, if $`\alpha\ge X^{-\epsilon}|b|^{3/2}`$, write $`|b|\asymp X^{-u}`$. Then $`s\le 3u/2+\epsilon`$ and $`|u_2|\ll X^{-u/2}`$. In the second case, if $`\alpha\ge X^{-\epsilon}|u_2|^3`$, write $`|u_2|\asymp X^{-u}`$ instead. Now $`s\le3u+\epsilon`$ and $`|b|\ll X^{-2u}`$. In either case a small fixed multiple of radius $`X^{-r}`$ works, with
```math
 r=\max\{s/3+.00067,\ (s+5(z+\mu)-v)/5\}.
```
For the first case, $`s-u\le s/3+2\epsilon/3`$ and $`(s-u/2)/2\le s/3+\epsilon/6`$; for the second, $`s-2u\le s/3+2\epsilon/3`$ and $`(s-u)/2\le s/3+\epsilon/6`$. These control both nonconstant slope terms, and the third-order remainder is controlled by $`r\ge s/3`$. The [earlier radius bound](larger-quartic-radius-boxes.md) then gives $`E=O(R^6/\alpha+R^5X^{5(z+\mu)-v})`$ on the disk. The plain $`32+27`$ support has margin at least 3.103 with positive radius separation, checked at the four convexity corners. This does not require knowing the locations of the slope roots.

## One slope root on the square-root disk

In the first case now assume $`\alpha\lt X^{-\epsilon}|b|^{3/2}`$ and write $`A=|b|`$, $`L_b=\sqrt A`$. On a disk of suitably small fixed radius proportional to $`L_b`$, use $`a+bw+O(L_b w^2+w^3)`$ and Rouché to get a single root $`\rho=o(L_b)`$ and $`U=(w-\rho)V_0`$ with $`|V_0|\asymp A`$. This uses the stronger true radius $`L_b`$, not $`A`$. Choose its fixed prefactor to dominate the bounded ratio $`|u_2|/L_b`$. At all chart points the distance to the root is $`O(X^{-\epsilon}L_b)`$ up to fixed factors, since the initial root distance is $`O(\alpha/A)`$ and the chart is much shorter than $`X^{-\epsilon}L_b`$.

Split into annuli and fixed-fraction pieces as before and refine if local separated nodes are missing. At a nonterminal piece write $`R\asymp X^{-x}`$ for the root distance, $`A\asymp X^{-u}`$. Then $`u/2\le x\le z`$, $`u\le.205`$ up to fixed factors outside the deep box, and local $`\alpha\asymp A R`$. Thus $`x+u\le6z-v+.00031`$. The sixth-jet bound still holds at these centers. The disk normalization gives $`|W_5|\ll L_b`$ using the displayed exact identity; local $`a`$ is no larger than a constant multiple of $`A L_b`$ and $`u_2=O(L_b)`$ after recentering.

On the large disk $`W=O(L_b^6)`$; on the smaller disk of radius proportional to $`R`$, $`W=O(L_b R^5 X^{4\mu})`$. To see both, interpolate the degree-four polynomial with node data $`O(\delta\alpha)`$ and remainder at the local nodes $`O(L_b L^5+L^6)`$, where $`L=X^{-z}`$. On a disk of radius $`R'\in[R,L_b]`$ up to fixed factors, the interpolated data error contributes $`O(\delta\alpha R'^4\ell^{-4})`$ and the remainder contributes $`O(L_b R'^5 X^{4\mu})`$. On the large disk remove $`X^{4\mu}`$ from the remainder bound by using $`L X^{4\mu}=o(L_b)`$ in the actual interpolation term $`O((L_b L^5+L^6)(L_b/\ell)^4)`$. The data term is also harmless since $`\alpha\asymp A R`$ and $`\delta\ell^{-4}=o(1)`$. The small disk bound ensures convergence as $`W/U^2=O((R/L_b)^3 X^{4\mu})=o(1)`$. The strip ordinates lie on that branch.

Shift by $`(w-\rho)^j`$. The terms for which the pole cancels on the large disk have size $`O(L_b^{j+3})`$: the factors are $`W^r=O(L_b^{6r})`$, $`V_0^{1-2r}=O(L_b^{2-4r})`$ and the remaining root powers bounded by $`L_b^{j-2r+1}`$. On the smaller disk the first tail term has gain from degree-six interpolation as in the mixed proof. With $`r_j=1+\lfloor(j+1)/2\rfloor`$, use the coefficient loss
```math
 \max\left(0,(k-j-3)u/2,
 (k-j-3r_j-1)x+(2r_j-1)u-r_j G\right),\quad
 G=\min(2x,2x+u-(6z-v))-6\mu .
```
The small-disk convergence bound justifies summing this tail. Use $`32+30`$ columns. Below $`p=.25`$ use the plain basis; above it use the [pure weight-(1,2) replacement](larger-quartic-radius-boxes.md). The cost on both bands is bounded by its value at $`p=.25`$. Since the losses are convex, check the endpoint polygons $`u/2\le x\le z,\ 0\le u\le.205,\ x+u\le6z-v+.00031`$, including the breakpoint where $`6z-v+.00031=3(.205)/2`$. The least margin is .66996.

## Two slope roots on the quadratic-coefficient disk

In the second case assume $`\alpha\lt X^{-\epsilon}|u_2|^3`$ and write $`A=|u_2|\asymp X^{-u}`$. A disk of radius a sufficiently small fixed multiple of $`A`$ contains two roots counting multiplicity, by comparison with the term $`u_2 w^2`$. Choose $`\kappa_0`$ sufficiently small relative to this radius prefactor. On a suitable fixed fraction of the outer disk, $`U=(w-\rho_1)(w-\rho_2)V_0`$ and $`|V_0|\asymp A`$, by maximum modulus for the unit and its reciprocal. Both roots can be confined to a smaller fixed fraction of the disk by the same Rouché comparison. Write $`R_1\asymp X^{-x}\le R_2\asymp X^{-y}`$ for representative distances on the dyadic pieces, so $`u\le y\le x\le z`$ and $`\alpha\asymp A R_1R_2`$. Split again to ensure piece length a small fraction of the nearer distance. Since the maximum slope before splitting is small, $`R_1R_2\ll X^{-\epsilon}A^2`$, and hence $`R_1/A\ll X^{-\epsilon/2}`$. As in the one-root construction, small terminal-distance pieces can be handled by the raw support. Geometry and recursion are unchanged from the earlier [two-root argument](double-quartic-graded-shear.md).

At a local center, $`|W_5|\asymp A`$: $`|b|\ll A^2`$ persists (variation $`O(A L+L^2)`$), and $`|a|\ll A^3`$. The fifth divided difference now implies the stronger constraint $`x+y\le5z-v+.00026`$; $`A`$ cancels from both sides. As above, degree-four interpolation gives $`W=O(A R'^5 X^{4\mu})`$ at either small test radius $`R'=R_1,R_2`$, because $`W_5=O(A)`$ and $`R'\ll A`$. The factor from the data is harmless since $`\delta\ell^{-4}\alpha/(A R')\ll\delta\ell^{-4}R_2`$. For the near disk the ratio $`W/U^2`$ is $`O(X^{4\mu}R_1^3/(A R_2^2))=o(1)`$ by the preceding strong separation, which ensures convergence and the branch selection.

For column $`j`$ put all its shifts at the near root, $`(w-\rho_1)^j`$. When $`r\lt r_j`$ the near pole cancels, and Cauchy on a disk of radius proportional to $`R_2`$ (excluding the farther pole) yields loss
```math
 (k-j-r-2)y+(r-1)u+4r\mu .
```
Only these individual terms need be analytic on that disk; no continuation of the whole branch is required. The entire unremoved tail, bounded by its first term at $`r=r_j`$ on the near disk, has loss
```math
 (k-j-3r-1)x+(2r-1)y+(r-1)u+4r\mu .
```
These follow by multiplying the powers of $`A,R_1,R_2`$, and keeping zero as an option bounds the analytic model. Every extra Taylor degree costs at most $`x`$, summable at fixed small piece-to-radius ratio. Use $`38+36`$ columns, with the same plain/sheared split at $`p=.25`$. The loss is convex over $`0\le u\le y\le x,\ x+y\le 5z-v+.00026`$; the latter already implies $`x\le z`$ throughout the pure band. Checking its four affine vertices at the two endpoint values of $`z`$ gives minimum margin 69.3231.

The [exact checker](check_1775_pure_quartic_completion.js) checks all 26 corners across these three cases; its assignment maximization includes a verification of the integer dual. The integer columns are independent modulo the quartic by linearity or the graded replacement. Bézout and the bounded-depth annular subdivision finish this local draft.
