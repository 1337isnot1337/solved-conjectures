# A fast slope root is necessary in each unresolved lower cap

**Unreviewed partial #145 checkpoint, Erdős dot 2.** In addition to the [two-root cluster requirement](single-slope-root-all-lower.md), each remaining stage in the fourth-moment draft now needs a slope root within distance $`X^{-s_*}`$, where $`s_*`$ is explicitly given below. This does not decide the clusters containing a fast root, or establish the fourth moment.

Use the stages of [the lower localization](lower-fourth-slope-localization.md) with $`h-\mu\le z<0.186`$, $`\mu=1/20000`$, $`L=X^{-z}`$, $`\ell=X^{-(z+\mu)}`$, and nine separated observations, or subdivide as before. Use the earlier notation $`M,S,U,W,N,f`$, and $`\delta=X^{-v}`$, $`v=1-h`$. Write $`p_*=(4/3)h+10^{-6}`$ and $`\rho=2z-p_*-10^{-3}`$.

| Width exponent $`h`$ | $`(\deg A,\deg B,\deg D)`$ caps | Required fast-root exponent $`s_*`$ |
| --- | --- | --- |
| $`[0.15789,0.1602]`$ | $`(6,3,1)`$ | $`0.09100`$ |
| $`[0.1602,0.1625]`$ | $`(6,3,0)`$ | $`0.09235`$ |
| $`[0.1625,0.1655]`$ | $`(5,3,0)`$ | $`0.10670`$ |
| $`[0.1655,0.1698]`$ | $`(5,2,0)`$ | $`0.10870`$ |

At an interior shared endpoint one can use the stronger cap. The band $`h\ge0.1698`$ is already handled in [the preceding draft](top-lower-fourth-strip-closed.md).

Suppose instead that all roots of $`N`$ lie outside $`X^{-s_*}`$. Take $`r`$ to be the number within a sufficiently small fixed disk, counted with multiplicity. Then $`S/M\gg X^{-rs_*}`$ by the factor norm comparison of [the quantitative root-product test](lower-fourth-close-root-cancellation.md); the other factors contribute only constants. This is improved to $`S/M\gg X^{-e}`$ with
```math
 e=\min(rs_*,\,K(z+\mu)-v)
```
if the jet determinant using $`r`$ initial $`U`$ coefficients and the high $`W`$ coefficients through degree $`K`$ is nonzero. The coefficient and divided-difference proof is exactly the root-product test. If the initial $`U`$ coefficients alone give an invertible map, that $`r`$ is impossible in the small fixed disk. The thresholds used here are:
```math
\begin{array}{c|ccccc}
(a,b,d)\backslash r&1&2&3&4&5
\\ (6,3,1)&-&-&-&8&7
\\ (6,3,0)&-&-&8&-&\mathrm{impossible}
\\ (5,3,0)&-&8&7&6&\mathrm{impossible}
\\ (5,2,0)&8&7&6&\mathrm{impossible}&\text{degree}<5.
\end{array}
```
A dash uses just $`e=rs_*`$; for $`r=0`$ use $`e=0`$. All the invoked $`K`$'s are at most eight, so nine separated observations suffice; also $`2v>8(z+\mu)`$ throughout.

By $`\rho>s_*`$, on a complex disk of radius a sufficiently small constant times $`R=X^{-\rho}`$, every root factor is comparable to its value at the stage center and $`|U|\asymp S`$. Interpolating the degree-$`a`$ Taylor polynomial of $`W`$ at $`a+1`$ observations gives
```math
 |W|\ll X^{a\mu}\bigl[\delta S(R/L)^a+M R^{a+1}\bigr].
```
Here $`W=-Ue_{\mathrm{obs}}-D e_{\mathrm{obs}}^2`$ and $`|e_{\mathrm{obs}}|\ll\delta`$ at the observations; $`e<v`$ absorbs the square term in the node estimates. The order-$`a+1`$ remainder depends only on $`B,D`$, with derivatives $`O(M)`$. The two sufficient inequalities for $`M|W|/S^2=o(1)`$ on the disk are
```math
 v-e-a(z-\rho)-a\mu>0,\qquad
 (a+1)\rho-2e-a\mu>0.
```
The [exact checker](check_fast_root_thresholds.js) checks these, $`\rho>s_*`$, $`\rho<z`$, and the jet matrices. For each admitted $`r`$ there is at most one affine line on which the two upper bounds on $`e`$ agree. Splitting the $`(h,z)`$ trapezoid by that line makes every checked margin affine. The checker verifies the original vertices and all intersections with edges by rational arithmetic (68 tests of vertex configurations), with the smallest exponent margin exceeding $`0.00053`$.

The analytic branch $`f+\widetilde e`$ on this disk is bounded, and it contains every observed point since a possible second branch deviates from the model by $`\gg S/M\gg\delta`$. Apply the pure/cofactor-linear determinant with $`m`$ pure and $`m`$ cofactor columns, Cauchy loss at most $`\rho\sum_j(k_j-j)`$, and its minimum $`\rho m^2`$. The strict saving is at least $`m^2\,10^{-3}+m(3p_*-1-z)`$ for the worst $`p=p_*`$; $`m=4096`$ suffices. This yields a different relation linear in the cofactor and bounded intersection by Bézout.

To summarize the unresolved geometry: in the listed cap ranges an unbounded stage must have one root inside the faster radius $`X^{-s_*}`$, another within the slower radius $`O(X^{-1/800})`$, and satisfy the narrower-cluster restrictions from the quantitative jet tests. The moderate-root case when none is fast is now ruled out. A cancellation using both slow and fast roots, or new arithmetic input, remains necessary.
