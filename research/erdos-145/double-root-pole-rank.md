# Rank of principal parts for two stage-width slope roots

**Unreviewed partial #145 checkpoint, Erdős dot 2.** Treat the lower fourth-moment stages with two slope roots within $`O(L)`$ of the stage center, and with the product of the other clipped distances at least $`X^{-0.04}`$. All but boundedly many points on the surviving quadratic then lie in at most two child intervals of radius $`O(\ell)`$. The point of this estimate is that several principal parts cannot be treated as independent arbitrary errors: their common nested rational spaces give an extra determinant saving. This does not settle the intermediate-distance clusters, stages with three strongly clustered roots, or the fourth moment.

## Setup and two circles

Use $`L=X^{-z}`$, $`\ell=X^{-(z+\mu)}`$, $`\mu=1/20000`$, $`\delta=X^{-v}`$, $`v=1-h`$, and the stage strip $`0.15789\le h\le0.1715,\ h-\mu\le z\le0.186`$. Keep at least nine separated observations; otherwise subdivide as in the earlier drafts. Let $`A,B,D,f,W,U,N,M,S`$ be as in [lower-strip localization](lower-fourth-slope-localization.md). Write $`U=P V`$ with $`P=\prod_{i=1}^r(w-r_i)`$, $`r=2`$, for the two stage-width roots. Multiplicity is allowed. The product of the remaining clipped root distances is $`X^{-b}`$, $`0\le b\le b_0=0.04`$; put $`\rho=b_0`$ and $`R=X^{-\rho}`$. Thus $`|V|\asymp MX^{-b}`$ in a constant times the large disk, and $`S\asymp MX^{-(rz+b)}`$. If the pair is nonreal its roots are conjugate, since no other root is nearby on the stage-width scale.

Remove observations within a constant times $`\ell`$ of either root (cover by at most two real child intervals). The remaining points have $`|P|\gg\ell^r`$. On the small circle of radius a sufficiently large constant times $`L`$, $`|U|\asymp S`$; both roots lie well inside that circle, all other roots well outside. Interpolation through degree eight, at the nine separated observations of the original stage, gives
```math
 |W|/S\ll \delta X^{8\mu}
```
on this small circle. At nodes $`W=O(\delta S+M\delta^2)`$; the Taylor error in order eight is $`O(ML^9)`$ because $`\deg A\le6`$, and $`ML^9/S=o(\delta)`$ by $`7z-v-b_0>0`$. The factor $`X^{8\mu}`$ is from Lagrange denominators. On the large circle, separately interpolate through degree six to get
```math
 |W|/M\ll X^{-7\rho+6\mu}.
```
The contribution from $`\delta S(R/L)^6/M`$ is dominated by $`R^7`$ since $`4z-v+\rho<0`$.

## Principal parts enter nested rational spaces

Use $`m`$ pure columns $`1,w,\ldots,w^{m-1}`$ and $`m`$ cofactor columns with monic multipliers
```math
 Q_j(w)=w^{j\bmod r}P(w)^{\lfloor j/r\rfloor},
 \qquad 0\le j\lt m.
```
These triangular column changes have determinant one after the original normalization, so the determinant has the same integer normalizer exponent $`p m(m-1)+(1-2p)m`$. In each cofactor column expand the small quadratic branch at observations into the model term and the first $`N_0`$ terms of the Catalan series. Its $`n`$-th term is a constant times
```math
 T_{j,n}=Q_j D^{n-1} W^n/U^{2n-1}.
```
At the retained observations $`|U|\gg M X^{-(r(z+\mu)+b)}`$, much larger than $`M\delta`$, and $`W/U=O(\delta)`$. Hence the pointwise remainder after $`N_0`$ terms is bounded by $`O(L^j\delta^{N_0+1}(X^{r(z+\mu)+b})^{N_0})`$. For fixed $`m`$, choose $`N_0`$ sufficiently large so terms in the determinant containing a remainder have a strict saving, even with all other rows bounded only by a constant. All other summands below are indeed bounded.

Split each $`T_{j,n}`$ into its analytic part on the large disk and its principal part $`\Pi_{j,n}`$. Write $`c_{j,n}=2n-1-\lfloor j/r\rfloor`$; if nonpositive there is no principal part. Otherwise $`\Pi_{j,n}`$ lies in
```math
 \mathcal P_{c_{j,n}}
 =\{G(w)/P(w)^{c_{j,n}}:\ \deg G\lt r c_{j,n}\}.
```
These spaces are nested and have dimensions $`r c`$, even for repeated roots. On the large circle $`T_{j,n}=O(R^j)`$, since the rest of its exponent is
```math
 -(b+r\rho)+n(2b+(2r-7)\rho+6\mu)<0 .
```
The analytic part is its nonnegative Laurent projection, so its Taylor coefficient of degree $`k`$ costs at most $`(k-j)\rho`$ in exponents, with fixed multiplicative constants exponential in $`k`$. The model $`Q_j f`$ obeys the same bound.

For the principal part, write $`T=G_0/P^c`$, with $`G_0`$ analytic. The numerator of $`\Pi`$ is the Hermite remainder $`G`$ of $`G_0`$ modulo $`P^c`$. On points in the stage, the small-circle integral
```math
 G(w)=\frac1{2\pi i}\int G_0(\xi)
       \frac{P(\xi)^c-P(w)^c}{(\xi-w)P(\xi)^c}\,d\xi
```
bounds $`|G(w)|`$ by $`O(L^{rc}\sup|T|)`$ there. The formula follows by subtracting the Cauchy formula for $`G_0(w)`$; the divided polynomial shows degree less than $`rc`$, and the difference is a multiple of $`P^c`$ with analytic quotient. Thus $`|\Pi(w)|\ll X^{rc\mu}\sup|T|`$ at retained observations. On the small circle, $`|W/U|\ll\delta X^{8\mu}`$, $`|D/U|\ll X^{rz+b}`$ and $`|Q_j|\ll L^j`$. With $`rc\le2rn`$, this gives the principal-part size
```math
 |\Pi_{j,n}(w)|\ll X^{-jz-n\beta},\qquad
 \beta=v-rz-b_0-(2r+8)\mu>0.
```
We have dropped an additional nonnegative saving $`rz+b`$. All constants may depend on the fixed choices $`N_0,m`$.

## Determinant saving from pole rank

In a nonzero multilinear term with $`k`$ principal-part columns, their ordered nesting dimensions $`rc_{j,n}`$ must be at least $`1,\ldots,k`$: otherwise a subset of columns is linearly dependent before evaluation. Therefore
```math
 2r\sum_{\rm poles}n_j\ge k(k+1)/2+k+\sum_{\rm poles}j .
```
Here the estimate uses $`r\lfloor j/r\rfloor\ge j-(r-1)`$. This is the additional saving over regarding each pole column as an arbitrary error.

The remaining analytic cofactor columns use distinct Taylor degrees at least $`m`$, since the $`m`$ pure columns are already present. It suffices to assign the smallest degrees $`m,\ldots,2m-k-1`$; larger exponents sum geometrically since $`z>\rho`$. The combined exponent of the determinant is worst when the $`k`$ pole indices have the smallest possible sum, i.e. $`j=0,\ldots,k-1`$: their coefficient in the saving is $`z+\beta/(2r)`$, compared with $`\rho`$ for analytic indices. In this case the analytic loss is at most $`\rho(m-k)^2`$, and $`\sum_{\rm poles} n_j\ge k^2/(2r)`$. Putting $`x=k/m`$ and discarding only uniformly bounded $`O(m)`$ terms, the saving minus integer cost is at least
```math
 m^2\left[2z-2zx+\left(z+\frac{\beta}{2r}\right)x^2-\rho(1-x)^2-p\right]-O(m).
```
Even minimization over real $`x`$ gives the positive margin
```math
 2z-\rho-p_*-\frac{(z-\rho)^2}{z+\beta/(2r)-\rho}.
```
It is concave in $`(h,z)`$, by convexity of quadratic over positive linear, and the [exact check](check_double_root_pole_rank.js) verifies it exceeds $`0.003`$ at the four vertices, together with the required radius inequalities. Take $`m`$ sufficiently large and fixed. Every determinant vanishes, yielding a new relation linear in $`q`$ and a bounded point count by Bézout outside the two child intervals.

This argument works uniformly for root pairs (including coincident roots) satisfying the stated scale separation. The possible child intervals must still be classified anew; the same scale separation need not hold after recentering and shrinking. In particular this result does not eliminate all configurations allowed by the fast-root and product necessary conditions.
