# The roots other than the closest one must have a small distance product

**Unreviewed partial checkpoint, Erdős dot 2.** This sharpens [one isolated root](single-slope-root-all-lower.md) in the whole lower fourth-moment strip. It complements [the fast-root necessity](fast-root-necessity.md). It still does not settle clustered roots or Erdős #145.

Use the previous stage notation $`0.15789\le h\le0.1715`$, $`h-\mu\le z<0.186`$, $`L=X^{-z}`$, $`\ell=X^{-(z+\mu)}`$, $`\mu=1/20000`$, $`\delta=X^{-v}`$, with at least nine $`\ell`$-separated observations. Let $`r_0`$ be the closest root of $`N=(1+w)^2 U`$. If there are no roots, the analytic root-free argument applies. We prove that this stage is clearable whenever
```math
 P_2=\prod_{i\ne0}\min(1,|r_i|)\ge X^{-B},\qquad B=0.03.
```
An empty product is 1. Thus a residual stage must have $`P_2<X^{-0.03}`$, in addition to having a fast root at the stronger cap-dependent radius. In particular a second root must then satisfy $`|r_2|<X^{-0.0075}`$ since there are at most four other roots.

Write $`P_2=X^{-b}`$ with $`0\le b\le B`$, set $`s_0=0.101`$, and take $`\rho=B`$. The hypothesis guarantees each other root has distance at least $`X^{-B}`$, including multiplicities. For the branch with $`|r_0|\ge X^{-s_0}`$, on a sufficiently small constant times that disk $`|U|\asymp S\gg M X^{-s_0-b}`$. Interpolating $`W`$ through order six as before makes the quadratic series converge there: $`v-s_0-B-6(z-s_0)-6\mu>0`$ and $`7s_0-2(s_0+B)-6\mu>0`$. All actual observations lie on its small branch. The leading determinant gain in the large cofactor-linear support is $`2z-p-s_0>0`$, with the same proof as in the earlier isolated-root draft.

If $`|r_0|<X^{-s_0}`$, put $`X^{-s}=\max(L,|r_0|)`$ and factor $`U=(w-r_0)V`$. On a sufficiently small fixed multiple of the disk of radius $`R=X^{-\rho}`$, $`|V|\asymp M X^{-b}`$, while $`S\asymp M X^{-(s+b)}`$. The closest root is real since a conjugate root would violate the product hypothesis. Temporarily remove observations within $`\ell`$ of $`r_0`$ into a child stage. On the retained observations $`|U|\gg M X^{-s-b-\mu}`$, enough for the small-branch expansion at observations. The stage recursion, including the possible single child around $`r_0`$, is as in the earlier proof; center changes are $`O(L)`$, so the product lower bound persists up to fixed factors and the estimates are unchanged.

On the large disk interpolate $`W`$ through degree six, using its order-seven derivatives bounded by $`M`$ and the bound $`W=O(\delta S+M\delta^2)`$ at the separated observations. This gives $`|W|/M\ll X^\lambda`$, where
```math
 \lambda=\max(6(z-\rho)-v-s-b+6\mu,\,-7\rho+6\mu).
```
The contribution from $`M\delta^2`$ is absorbed since $`S/M\gg\delta`$.

Use 25 pure columns and 20 cofactor columns. In cofactor column $`j`$, $`0\le j<20`$, multiply the quadratic series by $`(w-r_0)^j`$ and keep its first $`n_j=\lfloor(j+1)/2\rfloor`$ terms. Each is analytic on the large disk. The $`n`$-th kept term has size
```math
 O\bigl(R^{j-2n+1} X^{(2n-1)b+n\lambda}\bigr)
```
there, by cancellation of its factor $`(w-r_0)^{-(2n-1)}`$. Thus the analytic coefficient of degree $`k`$ costs at most $`k\rho+A_j`$, where
```math
 A_j=\max\bigl(0,\max_{1\le n\le n_j}
       [-j\rho+(2n-1)(b+\rho)+n\lambda]\bigr).
```
The retained arbitrary remainder costs the negative of the saving
```math
 (n_j+1)v+(j-n_j)s-n_j\mu-n_j b .
```
In both bounds use $`s=s_0,\ b=B`$ as the worst case: $`j\ge n_j`$, and $`(2n-1)b+n\lambda`$ is a maximum of affine functions with nonnegative slope in $`b`$ (the smaller slope is $`n-1`$). In particular this last replacement must be done jointly with the improvement of $`\lambda`$ from the product bound.

The normalizing integer cost is $`(\binom{25}2+\binom{20}2)p+20(1-2p)`$, maximal at $`p_*`$. For any number $`r`$ of arbitrary remainder columns, let $`k=20-r`$. Use the degrees $`25,\ldots,25+k-1`$ for the analytic columns (higher assignments sum geometrically because $`z>\rho`$). Starting by deducting all analytic $`A_j`$, convert any column to its remainder by adding $`A_j`$ plus that column's remainder saving. Thus the least saving among masks with $`r`$ remainders is found by sorting these twenty differences and using the $`r`$ smallest. The [exact checker](check_second_root_product.js) checks the resulting 84 inequalities across the four vertices, with margin $`722820/3000000=0.24094`$. This finite reduction suffices since every individual mask margin is concave piecewise affine in $`h,z`$, and since sorting gives the minimum over masks at the vertices. The integer determinant and Bézout clear the retained points.

This does not say two roots both lie at the stage-width scale. What remains is a quantitative cluster: at least one fast root, and enough additional nearby roots to make the product $`P_2`$ smaller than $`X^{-0.03}`$.
