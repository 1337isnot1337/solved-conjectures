# One isolated model-slope root for every lower-transition degree cap

**Unreviewed partial checkpoint, Erdős dot 2.** The [highest degree-cap band is already cleared](top-lower-fourth-strip-closed.md). This lemma applies even at the smallest fourth-moment transition widths, $`0.15789\le h\le0.1715`$, with the largest caps $`\deg A\le6,\deg B\le3,\deg D\le1`$. It shows that a surviving quadratic needs at least two model-slope roots within distance $`O(X^{-1/800})`$ of the stage center. It does not handle that cluster, nor imply the fourth moment or the conjecture.

Use the adaptive stages of [the earlier draft](lower-fourth-slope-localization.md), with $`h-\mu\le z<0.186`$, separation $`\ell=X^{-(z+\mu)}`$, $`L=X^{-z}`$, $`\mu=1/20000`$, and at least nine separated observations (otherwise use the earlier subdivision). As before, $`\delta=X^{-v}`$, $`v=1-h`$, $`W=A+B f+D f^2`$, $`U=B+2D f`$, $`f=(1+w)^{-2}`$, $`N=(1+w)^2 U`$, and $`M`$ is the coefficient norm of $`B,D`$. Write $`S`$ for the stage-width supremum of $`|U|`$. The factor comparisons in [the near-root note](lower-fourth-close-root-cancellation.md) apply, since $`N`$ has degree at most five and coefficient norm comparable to $`M`$.

Suppose that at most one root lies in the disk of radius $`X^{-\sigma}`$, $`\sigma=1/800`$. Fixed positive constants in this cutoff are immaterial. Set $`s_0=0.09`$.

## Disk of radius $`X^{-s_0}`$ has no nearby pole

If the closest root is at distance at least a fixed multiple of $`X^{-s_0}`$, then on a sufficiently small constant times this disk $`|U|\asymp S\gg M X^{-(s_0+4\sigma)}`$. The comparability follows root by root. Interpolate $`W`$ through degree six at seven separated observations; its seventh derivative is bounded by $`O(M)`$ since $`\deg A\le6`$. For $`R=X^{-s_0}`$ on this smaller disk this yields
```math
 |W|/M\ll X^{6\mu}\bigl[\delta(R/L)^6+R^7\bigr],
```
using the trivial $`S\ll M`$ and absorbing the term $`M\delta^2`$ at observations. The quotient $`M|W|/S^2`$ tends to zero: the two needed margins are $`v-2s_0-6(z-s_0)-6\mu>8\sigma`$ and $`5s_0-6\mu>8\sigma`$, valid with room throughout the strip. Thus the solution near the model has a bounded analytic correction, with the other root excluded at observations by $`S/M\gg\delta`$.

The large pure/cofactor-linear determinant on this disk gives a saving: the leading normalized margin per squared half-dimension is $`2z-p-s_0>0.015`$. Indeed the $`m`$ chosen cofactor exponents $`k_j\ge m`$ cost at most $`s_0\sum(k_j-j)`$ by Cauchy, with the minimum sum $`m^2`$; all higher exponents sum geometrically. A sufficiently large fixed $`m`$ yields a linear-in-cofactor relation. Bézout clears the piece.

## One pole inside the small disk

Otherwise let $`r_0`$ be the close root of $`N`$, put $`X^{-s}=\max(L,|r_0|)`$, and write $`U=(w-r_0)V`$. Fixed changes of radii leave the same estimates. All other roots are outside $`X^{-\sigma}`$, so on a sufficiently small constant times this disk, $`|V|\gg M X^{-4\sigma}`$. The unique close root is real because the coefficients are real. Discard temporarily the observations within $`\ell`$ of $`r_0`$; they fit in one child stage. At all other observations $`|w-r_0|\gg X^{-s-\mu}`$ and $`|U|\gg M X^{-(s+\mu+4\sigma)}`$. To check the first inequality, if $`|r_0|`$ is larger than twice the stage radius the distance is comparable to $`|r_0|`$, and otherwise $`X^{-s}\asymp L`$ and we use the exclusion. In either case $`S/M\ll X^{-s}`$.

The degree-six interpolation gives $`|W|/M\ll X^\lambda`$ on the large disk of radius a constant times $`X^{-\sigma}`$, where $`\lambda=\max(0,6z-v-s+6\mu)`$. In fact, the observed bound is $`O(\delta S+M\delta^2)`$, and the order-seven interpolation error at a node is $`O(ML^7)`$; the coefficient estimate from Lagrange denominators is $`O((\delta S+M\delta^2+ML^7)L^{-k}X^{6\mu})`$ for $`0\le k\le6`$. The terms besides $`\delta S`$ and the analytic Taylor tail contribute $`O(M)`$ on the large disk.

Take 22 pure columns and 16 cofactor columns. In the shifted cofactor column $`(w-r_0)^j(f+e)`$ keep the first $`n_j=\lfloor(j+1)/2\rfloor`$ terms of the quadratic series from [the top-band proof](top-lower-fourth-strip-closed.md); these are analytic on the large disk since $`j\ge2n_j-1`$. The analytic coefficient of degree $`k`$ loses at most
```math
 n_j\lambda+4\sigma(2n_j-1)_+ + k\sigma.
```
Here the $`n`$-th kept term has numerator $`D^{n-1}W^n`$ and denominator $`V^{2n-1}`$ after removing the pole; the inequality uses $`n\le n_j`$. The pointwise arbitrary remainder has saving
```math
 (n_j+1)v+(j-n_j)s-n_j\mu-4n_j\sigma
```
because $`W/U=O(\delta)`$ on the retained observations. The observed branch is the small one, since $`v>s+\mu+4\sigma`$.

Ignore the $`\sigma`$ losses first, and bound all $`s`$-dependent expressions at $`s=s_0`$ (both savings and losses then worsen). For each choice of error columns, assign the lowest available Taylor degrees from $`22,\ldots,37`$ to the analytic columns, in arbitrary order, since the degree loss is independent of the assignment up to a common $`k\sigma`$. Increasing the degrees gives geometric convergence with $`z-\sigma>0`$. The integer exponent is $`351p+16(1-2p)`$, maximal at the upper $`p`$ boundary. In common denominator $`3{,}000{,}000`$, the [checker](check_single_slope_root_all_lower.js) checks all 262,144 assignments across the four $`(h,z)`$ vertices, minimum margin $`3{,}801{,}643/3{,}000{,}000>1.267`$; each margin is concave piecewise affine. Reinstating $`\sigma`$ costs at most
```math
 \sigma\left(4\sum_{j=0}^{15}(2n_j-1)_+ + \sum_{k=22}^{37} k\right)
 =924\sigma=1.155.
```
For a remainder column this uses $`n_j\le(2n_j-1)_+`$, including $`n_j=0`$. The remaining positive power saving clears the outer points by the integer determinant and Bézout. The child around the root is handled with the same argument or the raw terminal bound; the original radius cutoff persists up to fixed factors because the centers move by $`O(L)`$ through a bounded number of stages. The usual other branches with fewer than nine separated points have bounded branching and depth.

Thus one slow root is not the difficulty anywhere in the lower band. The residual problem is the simultaneous cluster of at least two slope roots, with the size and multiplicity constraints of the earlier jet tests.
