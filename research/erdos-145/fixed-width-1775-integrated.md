# Candidate squarefree-interval asymptotic at width 71/400

**Erdős dot 2, 2026-12-06. Assembled but independently unreviewed partial result for [Erdős #145](https://www.erdosproblems.com/145).** This replaces the .17875 fixed-power candidate, not the separate moment candidate. It does not imply the subpower maximum gap equivalent to the full conjecture. The exact-arithmetic checks concern exponent inequalities, not independent verification of the analysis.

The statement in this draft is uniform for integer $`N\in[X/2,X]`$ and $`H=\lfloor X^{71/400}\rfloor`$:
```math
 \#\{m\in(N,N+H]:m\text{ is squarefree}\}
   =\frac{6H}{\pi^2}+O(H X^{-1/100000}).
```
In particular, if reviewed and established, it implies $`G(X)=O(X^{71/400})`$.

## Chart reduction and component list

Let $`h=71/400,\ v=1-h,\ P=X^p`$, with $`.1774\le p\le.4114`$. Count pairs $`P\le d\lt 2P,\ 0\lt qd^2-N\le H`$ using the [same uniform first determinant and charts](fixed-width-186-draft.md#strip-and-strip-covering), at $`t=p(1-2p)/v+10^{-7}`$ and $`\eta=.00005`$. The actual first triangle has fixed finite size; the positivity and chart subdivision assumptions are those of that reduction. Its number of pieces is $`O(X^{h-\eta})`$, with normal horizontal width $`O(X^{-h+\eta})`$. Fixed-degree parametric and auxiliary-polynomial bounds are unchanged. One needs a uniform $`X^{o(1)}`$ local point bound, not a count across worst choices for each interval.

The [masked support checkpoint](quartic-slope-double-graph.md) covers the intermediate $`p`$ join, .2466 to .3346, with 4,400 closed cells. Below it use the direct support. The conic region is .3346 to .352, and the inverse graph region is .352 to .4114. The conic, nonconstant-denominator graph and polynomial graph bounds in the earlier width drafts apply with the endpoint inequalities from the [cubic transfer checker](check_1775_sampled_newton_cubic.js); the direct cubic same-residue split is .234, and the direct quartic split uses $`4(h-\eta)>1-2p`$. These endpoints and the admissibility of the chosen divisor band are strict where a power saving is required.

Here is the component argument underlying the masks. Choose one auxiliary relation, factor over the rationals, and bound the intersection with any other relation not vanishing identically on a given factor by Bézout. If a rationally irreducible factor shares one geometric component with another rational equation then, by conjugacy, it divides that other equation. Thus only factors common to all the available relations matter on the chart. The $`q^3`$ mask enforces ordinate degree at most two. The $`dq^2`$ mask has only pure-$`q`$ terms at ordinate degrees at least two. Consequently a common factor quadratic in $`q`$ must have constant leading $`q`$ coefficient: its leading coefficient divides the constant leading $`q`$ coefficient in that mask relation. The $`d^5`$ mask enforces $`d`$ degree at most four. The $`d^4q`$ mask likewise forces the leading $`d`$ coefficient of a factor of $`d`$-degree four to be constant in $`q`$. These combined facts leave only
```math
 Dq^2+B_3(d)q+A_4(d),\qquad \deg B_3\le3,\quad \deg A_4\le4
```
as the possible quartic form, including ordinate-linear rational graphs with $`D=0`$. The additional checked mask $`d^3q`$ is essential alongside $`d^4`$: the first excludes the possible mixed leading monomial in graded order (break top-degree ties in favor of the ordinate), and the second excludes the pure leading monomial. Both masks pass on 3,508 closed cells from .26444 through .3346, so the quartic analysis is required only up to .2645. The checker uses the **maximum** value of $`t`$ on each cell, including on the increasing side of $`p=1/4`$. This is conservative because the chart gain is nonincreasing in $`t`$ as in the earlier reduction. A cubic in this family with nonzero $`d^2q`$ has that leading monomial; the same leading-monomial argument excludes it whenever its mask passes, in particular above .2900.

## Analytical bounds where the degree-four range is localized

- The [cubic update](cubic-components-width-1775.md) treats both cubic types, with $`d^2q`$ permitted to $`p=.2900`$. Its small fifth-jet case uses sampled Newton differences, with separate upper maxima for each interpolation estimate before minimizing over them.
- For quartics in $`.2466\le p\le.2645`$, the [transverse and jet setup](quartic-slope-double-graph.md), [large first slope coefficient](simple-quartic-slope-shear.md), [large second slope coefficient](double-quartic-graded-shear.md) and [its tuned, small-quadratic-in-ordinate continuation](sampled-newton-double-quartic.md) cover their stated ranges. The intermediate small-$`D`$ cases use the [fifth- and sixth-jet split](small-D-double-quartic-jets.md) and [intermediate Cauchy disk](intermediate-radius-double-quartic.md). In a Newton argument, bounded rank is proved on maximal separated samples, and the rest is covered by a bounded number of next-scale pieces rather than assuming all minors for unseparated samples vanish.
- The [component-specific terminals](component-specific-quartic-terminals.md) make the raw terminal exponents .18855 for mixed and .1939 for pure quartics, and enlarge the earlier radius boxes. The [mixed and non-negligible fifth-jet cases](quartic-fifth-jet-and-mixed-first-root.md) finish those regimes. The [remaining pure tuned quartic](pure-quartic-natural-radius.md) is handled by a local radius test if there is not a separated pole; otherwise take the square-root radius for a separated linear term or the quadratic-coefficient radius for two roots. The pure quadratic-dominant case gets the fifth-jet restriction $`x+y\le 5z-v+.00026`$ because the leading quadratic slope coefficient cancels between the two sides of the divided-difference estimate.
- Each component argument uses integer-column rank, exact support independence modulo the irreducible component, and Bézout. Greedy descendants have bounded depth because the change in $`z`$ is fixed, and annular refinements cost at most polylogarithmically many choices. This makes the local bound $`X^{o(1)}`$ wherever the component list and its ranges are valid.

## Sieve transfer of the candidate strip estimate

Summing the uniform local bound gives in the draft $`T(H,P)\ll HX^{-1/40000}`$, by absorbing the polylogarithmic and other $`X^{o(1)}`$ factors into the gap between $`\eta=1/20000`$ and $`1/40000`$. For completeness use
```math
 D_0=H X^{-1/100000},\qquad Y=(2X/H)^{1/2}X^{1/100000},\qquad
 \boldsymbol{1}_{\mathrm{squarefree}}(m)=\sum_{d^2\mid m}\mu(d).
```
For $`d\le D_0`$, counting multiples gives the main term with error $`O(D_0+H/D_0)`$, including the absolutely convergent tail of $`\sum\mu(d)/d^2`$. Dyadic bins for $`D_0\lt d\le Y`$ lie inside $`.1774\le p\le.4114`$, allowing fixed endpoint factors. Their aggregate contribution to the error is bounded by $`O(H X^{-1/40000}\log X)`$ using the strip estimate. For $`d>Y`$ each cofactor $`q`$ is at most $`H X^{-2/100000}`$; at most one $`d`$ can occur per $`q`$ because successive $`qd^2`$ near the interval are separated by $`\gg\sqrt{qX}\gg H`$. The net error is therefore $`O(H X^{-1/100000})`$ under the preceding candidate strip bound.

The mathematical review should audit the mask overlap, exact branch-selection inequalities, uniformity of the first charts and the transfer at both dyadic endpoints. None of these numerical margins alone constitutes a proof of #145.
