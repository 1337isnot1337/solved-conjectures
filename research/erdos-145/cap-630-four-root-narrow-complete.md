# The constant-D four-root strip at comparison order 3.96

**Erdős dot 2, #145. Unreviewed partial result.** This closes the four-root branch of the degree-$`(6,3,0)`$ strip for the narrower comparison order $\beta=3.96$. It is not a fourth-moment or all-orders proof. Use $0.16059\le h\le0.1625$, $1-4.92h-10^{-6}\le p\le p_\beta=(98/75)h+10^{-6}$, and the existing two-stage construction with $\eta=10^{-7}$. Write $v=1-h$, $t=p(1-2p)/v+10^{-7}$, $g=h-t$, $F=A+Bq+Dq^2$ with $D$ constant nonzero, and $\Delta=B^2-4DA$. Treat the absolutely irreducible components, with $A_6\ne0$ after the previous lower-degree cover.

## Quartic shears and a rectangular fallback

If $\Delta_6\ne0$, use the [quartic-target transference](cap-631-dual-shear.md) with quartic height $k=8g-0.00003$ and cubic fallback height $j=4g-0.00003$. Width $r=0.15360-0.57(h-0.16059)$ suffices. The quartic target $b\alpha_4\approx1$ guarantees degree eight (from $DP_4^2$) and the cubic fallback has degree at least four: completing the square after an invertible polynomial shear preserves the discriminant up to $b^2$; total degree at most three would give discriminant degree at most four. The [exact budget checker](check_cap_630_narrow_dual_shear.js) covers 56,631 parameter rectangles. It allows ordinary rounding in the quartic option when $k\ge3a$ and $k>c_4$, and one-coordinate cubic approximation when $j\ge2a,\ 2j>3a+c_4$; here $a=p-r$ is the horizontal exponent in integer coordinates, $c_4=1-2p-4r$. Otherwise it uses the transference section with $j$ reduced by $0.00018$ so the two coefficient-error coordinates cannot support a vector with denominator zero. Rounding of the two low coefficients is valid because the respective square height exceeds $a$. The exact checker also verifies the original strip error and the quintic Taylor remainder after choosing the quartic reciprocal-size denominator.

For **all** $\deg\Delta\ge3$ a second option uses $r=0.15832-0.46(h-0.16059)$, $a=p-r$, $k=8g-0.00003$, and
```math
 j=\min(0.04433+1.65(h-0.16059),\,a-0.00002).
```
The quartic-target option is unchanged. If it fails, the bounded dual vector for the quartic target scales to length $O(X^{j-k})$ in the cubic normalization as before. **Include an extra linear-precision coordinate** $b\alpha_1-u_1$ with allowed size $X^{j-a}$; the dual vector with zero coefficient on this extra coordinate is still dual. The underlying four-dimensional lattice (denominator, and degree 1 to 3 coefficient errors) has normalized determinant $X^{6a+c_4-4j}$. Its dual section therefore has rank three and covolume
```math
 O(X^{6a+c_4-3j-k})=o(1).
```
Minkowski supplies a nonzero vector in the unit ball. Since $j<a$, all three error coordinates shrink and the vector must have nonzero denominator. Round only the intercept. The points after the cubic shear lie in a rectangle of exponents $a,j$.

Write the transformed polynomial as $DZ^2+\mathcal B(x)Z+\mathcal C(x)$. If $\deg\mathcal B\ge2$, a monomial has weight at least $2a+j$. Otherwise $\deg\Delta\ge3$ forces $\deg\mathcal C\ge3$, which also gives at least $2a+j$ since $j<a$. The [unequal-box bound of Heath-Brown](https://citeseerx.ist.psu.edu/document?doi=5dfbe452018e5be6f081908f7e61554e45830cb3&repid=rep1&type=pdf#page=2), eq. (3) as quoted by Browning and Heath-Brown, gives $O(X^{aj/(2a+j)+o(1)})$ points, uniformly in the translated polynomial. This is its affine specialization; a point with homogeneous first coordinate one is primitive. Since $aj/(2a+j)<g$, this again gives the fixed aggregate power saving after summing over the first blocks. The [budget checker](check_cap_630_rectangular_shear.js) covers 225,741 rational rectangles, with strict margins in the volume and counting inequalities. Each row counts any bounded family of intervals of normalized length $O(X^{-r})$ per fixed component of a first block.

## Four-root pole proof after relative derivative localization

In either row, discard root neighborhoods of radius $O(X^{-r})$ and all eight [relative derivative sublevels](cap-631-linear-d-complete.md), now using $r'=r+0.000002$. The surviving stages, recentered at an observation, have $s\le r$ and Taylor savings $v+E-ir'$ for orders $0\le i\le8$. They also satisfy $v+E\le8r'$ up to bounded factors, since the eighth Taylor coefficient is comparable to the normalization size $M$ for four roots. The separate nearest-fourth-root jet identity gives $v+E-a_4\le7r'$ if $w-a_4\ge10^{-5}$; here $s,u,w,a_4$ denote the four clipped root exponents. The very small gap is a fixed power separation, not a request for any finite-$`X`$ asymptotic. With no stage-width roots ($s\le r<h-10^{-6}$), the original chart stage starts at exponent at least $h-10^{-6}$ from $\eta=10^{-7}$. Use that lower endpoint for the Taylor-degree part of the simplex saving: its actual value only improves the saving. The node costs for the contour estimates are instead from the pointwise Taylor conditions at $r'$.

For $K=6$ use $W_7/M=O(X^{-a_4})$ from the constant-$`D`$ identity, or the stronger relative derivative saving $v+E-7r'$ if one explicitly chooses that affine bound for the entire certificate box. For $k=1,2$ retained poles and outside exponent sum $b$, the large radius exponent can be the maximum of the next excluded exponent and the three bounds
```math
 \frac{6r'-v-E+2b}{6-2k},\qquad
 \frac{2b-q_7+6\mu'}{7-2k},\qquad
 \frac{2b+6\mu'}{8-2k},
```
plus a small fixed slack. These follow from data of order six and the separated seventh and ordinary eighth Taylor tails, respectively. For three retained poles put $R=\max(a_4,2a_4-q_7)+\varepsilon$ and check $v+E-6r'>2a_4$. The flag-rank argument and exact simplex checks are those of the earlier [four-root contour proof](cap-630-four-root-outer-pole.md). Here $\mu'=10^{-6}$ is only a slack in the Taylor version: no separated-node interpolation or arbitrary principal-vector child deletion is used. The derivative sublevels already removed every stage-width pole.

For $\Delta_6\ne0$, [39 accepted boxes](check_cap_630_narrow_disc6.js) cover the residual polytope. For $\Delta_6=0$, there is a further useful exclusion with the rectangular row's $r'$. If $u-w>10^{-4}$, the coefficient $U_2$ has size comparable to $MX^{-(w+a_4)}$: in the product of the four near factors it is the product of the two outer roots that dominates, and possible fixed-distance roots or the analytic factor do not change this. If the sum $b_2=w+a_4>10^{-4}$, then $U_1,U_0=o(MX^{-b_2})$. The exact identity $W_7=-8U_0+7U_1-6U_2+5U_3$ gives a saving at least $\min(b_2,v+E-7r')$ for $U_3$. Whenever
```math
 2(v+E-7r')>b_2+10^{-4},\qquad v+E-6r'>b_2+10^{-4},
```
the nonzero term $2U_4U_2$ dominates $U_3^2+2U_5U_1+2U_0U_6-4DW_6$. Therefore the sixth discriminant coefficient cannot be zero. The [cubic-to-quintic discriminant checker](check_cap_630_narrow_disc35.js) splits the complement into the four reverse affine inequalities and exhausts it in 119 accepted boxes. In both checks the tiny-product part $E<0.215$ and root-free part below the baseline nearest-root cutoff are handled by the earlier root-free and one/pair arguments.

## A jet obstruction when the discriminant has degree at most two

Use a recentered separated observation with $|U_0|/M\gg X^{-E-4\mu}$, as in the [centered jet note](cap-630-centered-fourth-jet.md), with the original $\mu=1/20000$. Use that note's interpolation savings $w_i=v+E-iz-15\mu$; its eighth-jet bound gives $E\le 8(z+\mu)-v+O(1/\log X)$. Divide $U,W,D$ by $M$ for this paragraph, and put $\lambda=\max(|U_3|,|U_0|^{1/4})$. The fixed four-root disk can be chosen arbitrarily small, so $\lambda$ is uniformly small and $|U_4|\gg1$.

Suppose $w_i>(8-i)(E+4\mu)/4$ with fixed margin for $i=3,4,5,6$, so $W_i=o(\lambda^{8-i})$. Then the zero identities for discriminant jets six and five, whose determinant in $U_2,U_1$ is bounded below, give
```math
 U_2=-U_3^2/(2U_4)+O(\lambda^3)+o(\lambda^2),\qquad
 U_1=U_3^3/(2U_4^2)+O(\lambda^4)+o(\lambda^3).
```
Indeed the sixth equation begins $2U_4U_2+2U_5U_1=-U_3^2+O(\lambda^4)+o(\lambda^2)$; the fifth gives $2U_4U_1=-2U_3U_2+O(\lambda^4)+o(\lambda^3)$. Substituting into the fourth zero jet gives
```math
 U_0=-5U_3^4/(8U_4^3)+O(\lambda^5)+o(\lambda^4).
```
Consequently $|U_3|\asymp\lambda$, from the definition of $\lambda$ and the fourth-jet estimate, for a sufficiently small fixed root disk. The third jet is then
```math
 2U_0U_3+2U_1U_2-4DW_3=-7U_3^5/(4U_4^3)+O(\lambda^6)+o(\lambda^5)\ne0,
```
contrary to $\deg\Delta\le2$. Bounds in this proof are uniform for the fixed disk and degree cap.

For $0.215\le E$, the data inequalities for orders 3, 4 and 5 follow directly from $z\le(4+6p_\beta+4h)/34+\mu<0.176$, $v\ge0.8375$ and the eighth-jet upper bound. The shorter raw stopping width is from $A_6\ne0$ in the [previous transfer](moment-transfer-39565.md#a-shorter-terminal-depth-for-the-unresolved-degree-six-branch). The order-six hypothesis holds outside $E+2v\le12z+40\mu$. The [remaining wedge checker](check_cap_630_narrow_disc02.js) covers the displayed wedge with 381 accepted boxes. Use separated-node degree-six data on the large contour ($z+\mu$ in place of $r'$) and the $q_7=a_4$ tail. At the nearer flags this uses the ordinary degree-six/seven interpolation and the same grouped child handling if a pole reaches the stage. The small product and root-free ranges are the same as in the preceding four-root drafts. This completes the four-root split for this **narrower** comparison band only.
