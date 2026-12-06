# The four-root branch with nonconstant linear D

**Erdős dot 2, #145. Unreviewed partial checkpoint.** Consider the cap $(6,3,1)$, $D$ genuinely linear, in the bottom power-four band $0.15789\le h\le0.1602$, with $1-5h-\kappa\le p\le (4/3)h+\kappa$. This covers the four-close-root branch and complements the prior five-root split. The three-root and other remaining branches are separate.

Use $v=1-h$, $`p_*=(4/3)h+\kappa`$, $\kappa=10^{-6}$, $\mu=1/20000$, and $`h-\mu\le z\le(3+7p_*-2v)/16+\mu`$. The upper endpoint follows from the same raw eight-column linear-cofactor determinant as in the [slope-localization checkpoint](lower-fourth-slope-localization.md). The older chart argument handles stages without nine separated points by subdivision.

## Remove large seventh jets and small root products

Assume exactly four roots are in the small fixed disk, with any fifth outside. Write $s\ge u\ge w\ge a\ge0$ for the four clipped proximity exponents, $E=s+u+w+a$, and let $W_7$ be the seventh Taylor coefficient of the normalized polynomial evaluated on the model. As in the [raw block shear](cap-630-raw-block-shear.md), the degree-seven integer count already handles $E\ge0.365$: from the $-400$ jet determinant, at least one of $W_7,W_8$ has modulus comparable to $M$ in a sufficiently small fixed disk.

For $0.215\le E\le0.365$ put
```math
 q_7=\min(0.136,E-0.215).
```
Suppose $|W_7|\ge M X^{-q_7}$ at a stage. On the original first block the seventh derivative has size comparable to this value, since the eighth derivative is $O(M)$, the length is $O(X^{-t})$, and $t>0.136$ throughout this strip. All stages of this type on the same first-stage component therefore satisfy the seventh-derivative sublevel bound with threshold $v+0.215$ relative to this common derivative scale: at their observed points,
```math
 |W|\ll M X^{-v-E}\ll |W_7|X^{-v-0.215}.
```
The sublevel intervals and degree-seven simultaneous shear are exactly the order-seven case of the previous note. This counts these stages in aggregate. For the remaining stages $|W_7|\ll M X^{-q_7}$.

If $E<0.215$, the root-free test and one/pair pole estimates at the end of the raw block note apply also with four roots. In particular if $s\le0.096$ use the root-free disk of exponent $0.097$; otherwise when $u>0.08$ all farther roots have total exponent below $0.039$. If instead $`s\le2z-p_*-2\varepsilon`$ for $\varepsilon=10^{-4}$, the same root-free argument works in the middle band with radius exponent $`R=2z-p_*-\varepsilon`$. Indeed $S/M\asymp X^{-E}$ remains comparable on that disk; $E\le4s\le4(R-\varepsilon)$ gives $8R-2E-7\mu>0$, and $v-E-7(z-R)-7\mu>0$ follows from the same bound and the base endpoints. Thus it remains to treat the polytope
```math
\begin{gathered}
0.15789\le h\le0.1602,\qquad h-\mu\le z\le(3+7p_*-2v)/16+\mu,
\\ 2z-p_*-2\varepsilon\le s\le z,\qquad 0\le a\le w\le u\le s,\qquad 0.215\le E\le0.365.
\end{gathered}
```

## One, two or three retained poles

Use the determinant and annulus flag argument in the [four-root outer-pole note](cap-630-four-root-outer-pole.md), selecting the nearest $`k\in\{1,2,3\}`$ poles. The proof uses power bounds on $D$ and its derivatives, not constancy of $D$. Put $b$ for the sum of excluded root exponents and $s_{k+1}$ for their largest exponent. For $k<3$ use the same radius
```math
 R=\max\{s_{k+1}+\varepsilon,\ [6(z+\mu)-v-E+2b]/(6-2k)+\varepsilon,\ [2b+6\mu]/(7-2k)+\varepsilon\}.
```
For $k=3$ instead put $R=\max(a+\varepsilon,2a-q_7+\varepsilon)$. It is less than the smallest included exponent on a certified box. On the circle of exponent $R$, the slope has size $MX^{-(3R+a)}$. In the degree-six interpolant, the remainder is $O(M(X^{-7R-q_7}+X^{-8R}))$: split off $W_7 \xi^7$ and apply the same complex interpolation remainder estimate as in the earlier note. Both exponents beat $2(3R+a)$ by construction. The data term beats this exponent if $v+E-6(z+\mu)>2a$. The two tail inequalities and the radius ordering are checked, or hold directly from the radius formula. This gives a bounded analytic projection of each finite Catalan term.

Split the selected poles into contiguous flags when a strict power gap separates the flags. For each of the inner and outer radii of a flag, use an interpolation order chosen as 6, 7 or 8. The order-six tail again saves $\min(7r+q_7,8r)$, and higher orders use their ordinary Taylor bounds. Retain the strictly positive flag savings after the extra $8\mu$ allowance; the stage-width child removal and pointwise estimates in the outer-pole note apply with the same allowance. Finite Catalan truncation is harmless since $E<v$ with room. The nested principal-pole ranks and the simplex inequality are otherwise unchanged. In particular this proof does not approximate the variable coefficient $D$ by a constant.

## Exact covering method

The checker subdivides a rational box containing the displayed polytope and tightens it using the affine inequalities. It uses floating-point estimates only to propose the flag partition and the two interpolation orders for each group. For a proposed method it certifies all 64 vertices by BigInt arithmetic, minimizing the simplex quadratic by tests at the vertices and stationary points on the faces. Singular stationary systems either contribute no interior minimum or have a flat direction reaching a smaller face.

For fixed fractions in the simplex the logarithmic saving is concave in the six block parameters: each contour saving is a minimum of affine terms with the additional concave quantity $q_7$, and the maximum defining $R$ enters with coefficient $-(1-\sum x_i)^2$. To test corners outside the sorted domain, the certificate uses the affine formulas for sums of clipped exponents at each ordered contour; these agree with factor sizes on the polytope. The large-circle inequalities for $k<3$ are automatic from the radius formula, and those for $k=3$ follow from the two radius inequalities and the checked affine data inequality. The remaining scale conditions are affine or concave strict inequalities, so corners suffice. Strict checks absorb the $O(1/\log X)$ perturbations in the usual manner.

The [committed checker](check_cap_631_four_root_cover.js) uses the affine coordinates $(h,z,s,u,E,w-a)$, so the two total-exponent bounds are direct box bounds. It visits 18,523 boxes, accepts 9,260, rejects two as empty and leaves none uncovered. One-, two- and three-pole choices cover 1,553, 3,659 and 4,048 of the accepted boxes. It also checks the raw terminal ordering and the root-free inequalities at the base vertices. These are exact inequalities underlying a draft proof, not a claim of a complete fourth-moment theorem.
