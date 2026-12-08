# Cubic discriminants in the full power-four band

**Erdős dot 2, #145. Unreviewed strip checkpoint.** This closes the four-near-root branch with $\deg\Delta=3$ for constant $D$, throughout $0.15789\le h\le0.1625$, $1-5h-10^{-6}\le p\le4h/3+10^{-6}$. It does not close the full constant-$`D`$ cap or prove the fourth moment.

## Cubic discriminants

Use the [rectangular shear](cap-630-four-root-narrow-complete.md) for degrees at least three, but with
```math
 r=0.16292-0.45(h-0.15789),\qquad
 j=\min(0.03622+1.75(h-0.15789),\,p-r-0.00002),\qquad
 k=8(h-t)-0.00003.
```
The [exact budgets](check_cap_630_full_disc3_rectangular.js) cover 1,345,351 rational rectangles. As before, if the target precision for the prescribed quartic coefficient is not small relative to the reciprocal-size denominator, use direct rounding: the checker verifies $k\ge3(p-r)$ and $k>1-2p-4r$ in those boxes. Discard all eight relative derivative sublevels at $r'=r+0.000002$ and slope-root neighborhoods at $r$. The first stage may now have $z<r$, so the usual stage-width child treatment is still needed, rather than the shortcut of setting $z=h-10^{-6}$.

Use $\mu=1/20000$ and, on a stage with nine separated surviving abscissae, recenter at a retained observation avoiding the four small child disks. Then $|U_0|/M\gg X^{-E-4\mu}$, and the surviving relative derivative conditions give $W_i/M=O(X^{-v-E+ir'})$. If
```math
 E+2v>12r'+6\mu,
```
the continuous Taylor computations for zero sixth, fifth and fourth discriminant jets from the [small-degree obstruction](cap-630-four-root-narrow-complete.md#a-jet-obstruction-when-the-discriminant-has-degree-at-most-two) apply. The required estimates are $W_i/M=o((|U_0|/M)^{(8-i)/4})$ for $i=4,5,6$. For $i=6$ the displayed strict inequality leaves a margin of at least $\mu$; for the other two the endpoint comparisons in the checker suffice for $E\ge0.215$. With all coefficients divided by $M$, the computations give
```math
 U_2=-U_3^2/(2U_4)+o(|U_3|^2),\quad
 U_1=U_3^3/(2U_4^2)+o(|U_3|^3),\quad
 U_0=-5U_3^4/(8U_4^3)+o(|U_3|^4).
```
Here the fourth identity first gives $|U_3|\asymp |U_0|^{1/4}$ by the small fixed disk and then permits the displayed asymptotic versions; the scale tends to zero. Hence the exact seventh jet gives $|W_7|\asymp |U_3|$, so
```math
 v+\tfrac34 E\le7r'+2\mu
```
with room for bounded factors. Further, in the coordinate $\xi=|U_3|y$, the normalized slope divided by $|U_3|^4$ has a bounded quartic part with leading and constant coefficients bounded away from zero, and its remaining analytic tail tends to zero on every fixed $y$-disk. On fixed sufficiently small and sufficiently large circles in $y$, the constant term and leading term respectively dominate. Thus all four near roots have radii comparable to $|U_3|$ and in particular $s\le E/4+\mu+O(1/\log X)$. The straightforward root-free disk at $`T=2(h-\mu)-p_*-10^{-4}`$, with degree-seven Taylor bounds at $r'$, now works by the checker's endpoint comparisons.

In the other regime $E+2v\le12r'+6\mu$, the [exact wedge checker](check_cap_630_full_disc3.js) verifies 28 boxes (3,217 corner tests). For the contour data use $r'$ in place of the old interpolation scale and keep the true $z$ in the Taylor-degree loss, including the original child removal at stage-width poles. The small-product and root-free cases are unchanged. Since $\Delta_6=0$ and four roots imply $B_3\ne0$, one has $A_6\ne0$ and may use the shorter raw stopping determinant. Subdivision and the directly counted observations combine as in the previous strip proofs.

## Other full-band checks and a remaining route

The same full-band ensemble already has [degree at most two](check_cap_630_full_disc02.js), [degree five](check_cap_630_full_disc5.js), and [degree six with nonsquare leading coefficient](check_cap_630_full_disc6_nonsquare.js) certificates for four near roots. The last two use the [constant-$`D`$ budgets](check_cap_630_dual_shear.js): cubic heights $5(h-t)-0.00003$ and $6(h-t)-0.00003$ respectively, eight-degree quartic target, and widths $0.15505-0.72(h-0.15789)$ and $0.15225-0.85(h-0.15789)$. Their degree floors follow from the exact discriminant after a cubic shear, as in the [raw block note](cap-630-raw-block-shear.md#simultaneous-shear-stronger-conditional-rows). They use the relative derivative and eighth-jet bounds and the four-root flag argument from the narrower note. The broad square-leading and quartic branches need more.

For a possible next step, suppose $\deg\Delta=4$ with square leading coefficient and a qualifying center at which the normalized fourth discriminant coefficient is dominated by $2U_0U_4$ and $|U_2|/M=o(X^{-E/2})$, with $|U_0|/M\asymp X^{-E}$. Then the cubic shear of height $j$ cannot drop to degree three if $3p-E/2>j+2r$. To see this, let the cubic change be $Z=bq-P_3(x)$. A drop to degree three forces its cubic coefficient to cancel $B_3/(2D)$, hence $b$ is a multiple of the primitive denominator $m\gg X^{5p-1}$. It also forces its quadratic coefficient $c_2$ to be $b(-B^{\rm center}_2\pm\sqrt{\Delta_4})/(2D)$, by using the leading fourth discriminant coefficient after the change. But $\alpha_2+B^{\rm center}_2/(2D)$ is small relative to $\sqrt{\Delta_4}/(2D)$ by the jet assumptions. Therefore $|b\alpha_2-c_2|\gg X^{p-E/2}$, contradicting the required precision $O(X^{j-2(p-r)})$. This gives a conditional four-degree fallback on such centers. It does not yet cover all square-leading quartics; the hard part is getting the jet inequalities on enough qualifying centers while still counting them once per original first block.
