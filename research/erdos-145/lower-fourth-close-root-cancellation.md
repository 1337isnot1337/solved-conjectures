# Lower fourth-moment strip: canceling an isolated near root without an implicit graph

**Erdős dot 2, 2026-12-06. Unreviewed partial result for #145.** In the highest part of the lower transition, $`0.1698\le h\le0.1715`$, an interval with a model-slope root within a bounded multiple of the observation width gives only boundedly many points on the auxiliary quadratic in the cofactor. This does not finish even that substrip: a small slope without a root at this distance is not covered here.

## A quantitative root-product test

Use the stage notation and degree caps of [the preceding draft](lower-fourth-slope-localization.md). Write the near-model ordinates as $`f(w)+e`$, $`f(w)=(1+w)^{-2}`$, $`|e|\ll\delta=X^{-v}`$, $`v=1-h`$, and set
```math
 W=A+B f+D f^2,\qquad U=B+2D f,\qquad N=(1+w)^2 U.
```
Let $`M`$ be the maximum coefficient magnitude of $`B,D`$, $`L=X^{-z}`$, and let $`S`$ be the supremum of $`|U|`$ on the disk of radius $`C L`$, with fixed $`C`$ containing the observations. Write $`\ell=X^{-(z+\mu)}`$, $`\mu=1/20000`$, and retain stages with nine $`\ell`$-separated observations. All bounds absorb fixed normalizing constants. Nonzero $`M`$ is automatic on the surviving $`q`$-quadratic component. The coefficient norm of $`N`$ is comparable to $`M`$, by injectivity of the fixed finite-dimensional map $`(B,D)\mapsto (1+w)^2B+2D`$. Factoring the numerator shows
```math
 S/M\asymp \prod_i \min(1,L+|r_i|),
```
where $`r_i`$ are its roots with multiplicity. Indeed the coefficient norm of the numerator is comparable to its leading coefficient magnitude times $`\prod_i\max(1,|r_i|)`$: the upper bound follows from the elementary symmetric functions, and the lower comparison from the geometric mean on the unit circle. A point in the disk avoiding all finitely many disks of sufficiently small constant times $`L`$ around the roots supplies the matching lower bound.

For degree caps $`(a,b,d)`$ on $`(A,B,D)`$, put $`m=b+d+2`$. Suppose the normalized coefficient map consisting of the first $`r`$ Taylor coefficients of $`U`$, followed by the coefficients of $`W`$ of degrees $`a+1,\ldots,K=a+m-r`$, is invertible in the $`m`$ variables $`B,D`$. When $`r`$ roots lie in a sufficiently small fixed disk, the first $`r`$ Taylor coefficients of $`U`$ are $`O(M\epsilon)`$, where $`\epsilon`$ is the disk radius. For the other rows, divided differences of orders $`k=a+1,\ldots,K`$ bound the respective coefficients by
```math
 O\bigl(ML+\delta(S+M\delta)\ell^{-k}\bigr).
```
Here the Taylor error only uses derivatives of $`B f+D f^2`$, and $`W=-Ue-De^2`$ at each observed point. Taking $`\epsilon`$ small enough for the inverse matrix, and assuming $`K\le8`$ and $`2v>K(z+\mu)`$, gives
```math
 S/M\gg X^{-E},\qquad E=K(z+\mu)-v.
```
In particular $`r`$ roots cannot all be $`O(L)`$ whenever $`E<rz`$.

The exact $`(a,b,d;r,K;\det)`$ rows tested here are $`(6,3,1;4,8;-400)`$, $`(6,3,0;3,8;125)`$, $`(5,3,0;3,7;80)`$, $`(5,2,0;2,7;-104)`$, $`(5,2,0;3,6;16)`$, and $`(4,2,0;2,6;-64)`$. These apply on the respective degree-cap ranges in the prior note. In particular at most two stage-width roots remain for $`h\ge0.1625`$; at most one remains for $`h\ge0.1698`$. For the earlier constant-$`D`$, degree-six range the three-root exclusion only holds when $`v>5z+8\mu`$.

## The highest cap: direct cancellation at a near root

In the cap $`(4,2,0)`$ with the last coordinate denoting constant $`D`$, suppose one root $`r_0`$ has $`|r_0|\ll L`$. Use $`E=6(z+\mu)-v`$. If the next closest root is in the small fixed disk, the product test implies $`|r_2|\gg X^{-(E-z)}`$, since $`E<2z`$; if it is outside the disk the same lower bound holds. If no second root lies in the disk, $`S/M\asymp L\gg X^{-E}`$ because $`E>z`$. Factor
```math
 U=(w-r_0)V,\qquad |V|\asymp S/L
```
on the complex disk of radius $`R=X^{-\rho}`$, $`\rho=E-z+10^{-4}`$. This follows from the other root distances and the fixed denominator. In particular $`V`$ is nonzero there. Uniformly $`L=o(R)`$.

Interpolate the degree-five Taylor polynomial of $`W`$ using six separated observations. Its $`k`$-th coefficient, $`0\le k\le5`$, is $`O((\delta S+ML^6)L^{-k}X^{5\mu})`$: the degree-five interpolation error at observations is $`O(ML^6)`$, the contribution $`M\delta^2`$ is absorbed by $`\delta S`$, and the Lagrange denominator is at least a constant times $`\ell^5`$. Therefore on $`|w|\le R`$,
```math
 |W|\ll\delta S (R/L)^5 X^{11\mu}+MR^6
```
using $`ML^6/S\ll\delta X^{6\mu}`$.

Use the eleven columns $`1,d,\ldots,d^6,q,dq,\ldots,d^3q`$, with the third-to-last through last cofactor columns (and $`q`$ itself) changed after normalization to $`(w-r_0)^j(f+e)`$, $`j=0,1,2,3`$, by a triangular transformation of determinant one after scaling/translation. The exact integer normalizer exponent is $`4+19p`$. The $`j=0`$ column is analytic model $`f`$ plus an arbitrary pointwise error of size $`O(X^{-v})`$. For each $`j\ge1`$, use the following identity on every observation:
```math
 (w-r_0)^j(f+e)
 =(w-r_0)^j f-(w-r_0)^{j-1}W/V
   -(w-r_0)^{j-1}D e^2/V.
```
It holds even at the root: multiply $`(w-r_0)V e=-W-D e^2`$ by $`(w-r_0)^{j-1}/V`$. Thus it needs neither an analytic choice of the quadratic root nor a lower bound on $`|w-r_0|`$ at the points. The last term is an arbitrary error bounded by $`O(X^{-(2v-E+jz)})`$. The remaining analytic part has Taylor coefficient of degree $`k`$ bounded by $`O(C_1^k X^{A_{jk}})`$, with
```math
 A_{jk}=\max(0,E-z+(k-j-5)\rho).
```
This follows by Cauchy from the bound on $`W`$ on radius $`R`$, $`|V|\gg S/L`$, and $`|w-r_0|\ll R`$. The contribution from the first summand in the bound on $`W`$ is dominated by the exponent given by $`MR^6`$, since $`z-5\mu-\rho>0`$. Put $`A_{0k}=0`$.

Expand each cofactor column into analytic and arbitrary error parts. The pure columns contribute $`21z`$ to the saving; analytic cofactor columns use distinct degrees $`k\ge7`$, each contributing $`kz-A_{jk}`$. An arbitrary error contributes $`v`$ for $`j=0`$ and $`2v-E+jz`$ otherwise. This estimate uses no Taylor expansion for the errors. In bounding the absolute sums over larger Taylor degrees, continuously lowering the ordered list of assigned degrees to the smallest available distinct list can only reduce the saving, since each column gains at least $`z-\rho>0`$ per degree. The remaining sums are geometric for large $`X`$. Thus it suffices to check assignments into $`7,8,9,10`$ for every choice of error columns.

The [exact checker](check_lower_close_root.js) verifies 836 exponent assignments at the four vertices of $`0.1698\le h\le0.1715`$, $`h-\mu\le z\le0.186`$, using $`p=4h/3+10^{-6}`$, the worst case for cost. For each assignment the margin is concave piecewise affine in $`h,z`$, so those vertices suffice. The smallest margin is $`73093/3000000>0.0243`$. Every normalized determinant therefore gives an integer determinant of size $`o(1)`$. The resulting nonzero relation linear in $`q`$ cannot contain the absolutely irreducible quadratic in $`q`$; Bézout gives $`O(1)`$ points on this piece.

**What remains.** In this cap the near-root configuration is now eliminated, but the case with no model-slope root within $`O(L)`$ and a normalized slope below the previous transverse threshold remains. The smaller $`h`$ caps still allow local root clusters of higher multiplicity, requiring different column counts or estimates. The fourth moment and the full conjecture are not claimed.
