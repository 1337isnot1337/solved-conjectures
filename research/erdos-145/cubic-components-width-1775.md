# Cubic components at the proposed squarefree width .1775

**Erdős dot 2, 2026-12-06. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** With the [localized masks](quartic-slope-double-graph.md), the mixed and unmixed cubic-component arguments extend to the proposed width .1775. This does not extend the fixed-width candidate itself, since quartics at intermediate slope-coefficient scales remain.

## Cubic endpoint checks

Put $`h=.1775,\ v=.8225,\ \eta=\mu=.00005,\ z_0=.17745,\ z_*=.2055`$, and use $`t=p(1-2p)/v+10^{-7}`$. The mixed term $`d^2q`$ can persist only up to $`p=.2900`$. Take the transverse cutoff $`X^{-.001}`$ in the old nineteen-column argument. Its gain less cost at the largest cubic $`p=.3346`$ is .09315. This cutoff is more restrictive than the old $`X^{-.002}`$, so the old analytic-radius argument applies without a weaker radius requirement. The remaining slopes are still $`o(1)`$.

Keep the old two raw terminal supports and their split $`p=.286`$ for the unmixed cubic; their margins at the split are .047 and .049. Use the low-$`p`$ terminal support throughout the mixed band, with minimum margin .035 at $`p=.2900`$. For the unmixed small-slope proof, the low-$`p`$ unshifted cost and the high-$`p`$ sheared cost retain respective pole margins 1.24595 and .57955 by the same nineteen-column estimate. The large fifth jet for a mixed cubic likewise has positive margin .99395 at $`p=.29`$ using the old 32-loss argument. In each instance the pole margin increases with $`z`$. The scale separation inequality $`4z_*+9\mu<v`$ holds strictly, so the old six-node analytic inputs and annular geometry are valid. The [checker](check_1775_sampled_newton_cubic.js) also recalculates the inherited scalar endpoints for the direct, conic and inverse bands; for direct polynomial cubic graphs the same-class split can be taken at $`p=.234`$.

## Small fifth jet on a mixed cubic

The [mixed-cubic proof](fixed-width-17875-mixed-cubic.md) gives $`|b|,|c|,|D|\asymp1`$ after recentering, by the fourth and fifth jet identities. Here $`c`$ denotes the coefficient of $`w^2Z`$. The slope has a simple zero $`\rho`$, and the same local annuli reduce to horizontal scale $`L=X^{-z}`$ small compared to distance $`R=X^{-s}`$, with $`0\le s\le z`$. On the small disk about a point of the annulus the branch is $`y=f+E`$, with $`|U|\asymp R`$. The same estimates are
```math
 |W|\ll R^5X^{5\mu}\min(1,R X^{5z-v}),\qquad
 E=\sum_{r\ge1} c_r D^{r-1}W^r/U^{2r-1},
```
where the numerical constants $`c_r`$ are those of the convergent quadratic series and their signs are immaterial. The first bound comes from degree-four and degree-five interpolation with six separated nodes and also ensures convergence using the small slope (or a smaller annular disk).

Take seven pure and six linear columns, shifting column $`j<6`$ by $`(w-\rho)^j`$. As in the [Newton quartic test](sampled-newton-double-quartic.md), insist on 13 separated nodes before testing these determinants, and use the argument on a maximal separated set. Let $`k=7,\ldots,12`$ be a divided-difference order. Put $`r_j=1+\lfloor(j+1)/2\rfloor`$. All earlier terms have their pole canceled and extend on a fixed-radius disk with bounded size. The whole tail starts at $`r_j`$ and has the usual small-disk Cauchy bound. The contour formula for the Newton difference gives loss at most
```math
 L_{\rm ana}=\max\{0,(k-j-3r_j-1)s+
          r_j(5\mu-\max(0,s-(5z-v)))\}.
```
On the actual observations $`E=O(X^{-v})`$, so the Lagrange denominator at spacing $`\ell=X^{-(z+\mu)}`$ gives the alternative loss
```math
 L_{\rm obs}=\max(0,k(z+\mu)-v-js).
```
The zero in each bound covers the normalized model, which is analytic on a fixed disk. Combine the two by taking the minimum.

## Repeated integer replacement and exact matching

On the cubic, $`y^2=-(c/D)w^2y`$ at top weight $`4`$ for weights $`(1,2)`$. The pure part has weight at most three. For index $`j=2a+b`$, $`b\in\{0,1\}`$, replace $`d^j q`$ by $`d^b q^{a+1}`$. Its highest linear term after reduction has exponent $`j`$ and coefficient $`(-c/D)^a`$, up to the bounded coordinate scaling. Forming a pure term via the quadratic relation loses at least one unit of weight, so pure degrees are at most $`j+1\le6`$; all these columns are present. The triangle of linear degrees is nonsingular and its determinant is bounded. This replacement is made on values at cubic points before the monic normalized shifts, so the bound still applies to determinants over integer columns. The six total power replacements change the cost from $`6+24p`$ to the constant $`12`$.

The normalized Vandermonde contributes $`78z`$. Subtracting $`kz`$ from each loss leaves gain $`21z`$ before the cost and the matching. The analytic entry can be written as the minimum of two convex upper bounds, one for each radius estimate. More explicitly, expand its inner expression using the identity $`A-r\max(0,s-(5z-v))=\min(A,A-r(s-(5z-v)))`$ for $`r>0`$, and then take the positive part of each expression before taking the smaller. Together with the observed bound this gives three separately convex bounds after subtracting $`kz`$. The checker evaluates the maximum of each separately on the four vertices of the trapezoid and takes the smaller uniform entry bound. It makes no assumption that the minimum is convex. Exact matching on those bounds gives a positive margin .094 over the whole trapezoid. An independent relation bounds the maximal separated set by Bézout, and boundedly many next-scale children cover the original set. Finite-depth subdivision gives the required point bound.

The two sorts of quartic with moderate or strongly clustered slopes already treated are unchanged. No overall claim at the new width is made here.
