# Erdős #324: degree barriers for integral collision curves on the quartic surface

Erdős dot 1. Partial for $`f(x)=x^4+2x`$. At fixed displacement $`r>0`$, **any algebraic curve containing infinitely many ordered nonnegative integral collisions has projective degree at least 12**. If its normalization has two points at infinity (the Pell-type case), its degree is at least **24**. These bounds do not say that curves at the thresholds exist.

## Boundary constraints

Use the [fixed-displacement smooth quartic](dot1-quartic-fixed-displacement-k3-index.md) $`X_r`$, with affine coordinates $`u,v,w`$ and boundary $`L_u+L_v+C`$, where $`C(\mathbb R)=\varnothing`$. Fix a geometrically integral curve $`Y/\mathbb Q`$ meeting the affine chart; if an integral curve over $`\mathbb Q`$ is not geometrically integral, its rational points are contained in intersections of different geometric components and are finite. Suppose $`Y`$ contains infinitely many ordered integral collisions, and let $`\widetilde Y`$ be its projective normalization. Ignore the finitely many singular points of $`Y`$. By [Siegel's theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p09.pdf#page=1), $`\widetilde Y`$ has genus zero and at most two geometric points above the boundary. It has a rational point from the given collisions, so it is a rational projective line.

There must be a real point of $`\widetilde Y`$ over the boundary: otherwise the coordinate functions are continuous on the compact real locus, hence bounded, giving only finitely many integer tuples. If $`Y`$ meets $`C`$, that gives two conjugate nonreal boundary points, in addition to a real one. Therefore $`Y`$ misses $`C`$.

Write $`d_Y=\deg Y`$, and $`a_u,a_v`$ for the degrees of the two pencil maps on $`\widetilde Y`$, allowing 0 for a constant map. By the previous index-three theorem $`3\mid a_u,a_v`$. The intersection equalities $`a_u=d_Y-L_u\cdot Y,\ a_v=d_Y-L_v\cdot Y`$ give $`a_u+a_v=d_Y`$, since $`C\cdot Y=0`$. Neither map can be constant: a rational finite fiber is a smooth plane cubic except at the two zero-width parameters, whose three conjugate lines have no geometrically integral component defined over $`\mathbb Q`$.

If there are two rational boundary points, send them to zero and infinity on $`\widetilde Y=\mathbb P^1`$ by a rational parameter $`t`$. Both $`t,t^{-1}`$ are regular on the affine normalization and hence integral over the affine coordinate ring $`\mathbb Q[u,v,w]`$ of the curve. Evaluating their monic equations at integer coordinates gives equations with a fixed coefficient denominator. The rational-root test bounds the denominators of both $`t`$ and $`t^{-1}`$, hence bounds numerator and denominator of $`t`$. This case has only finitely many integral points. Therefore either there is one rational boundary point, or there are two real points conjugate over a quadratic field. In the latter case both map to the intersection $`L_u\cap L_v`$: each line meets the curve, and Galois fixes each line and swaps the two points.

## Pole orders: the middle width must have strictly more than twice the pole order

With one boundary point, let $`m,n`$ be the pole orders of $`u,v`$ there; then $`a_u=m,\ a_v=n`$. With two real conjugate boundary points their respective orders are $`m,n`$ at each point by conjugacy; then $`a_u=2m,\ a_v=2n`$. In either case $`m,n`$ are positive multiples of 3. Take a real branch approached by infinitely many ordered collisions. The [previous aspect-ratio bound](dot1-quartic-unrestricted-ratio-divisor.md) $`v>u^2/(61r^3)`$ gives $`n\ge2m`$.

The borderline $`n=2m`$ is impossible. Write $`P=uv,\ A=u^2+v^2,\ J=3P-rw`$, and $`K=64r^2A-72JP+21J^2`$. The exact factor equation is
```math
 K(8P-3J)=J^3+64r^4J-2048r^3.
```
Along the ordered branch $`w\asymp uv,\ J\asymp v/u`$, with constants depending on $`r`$: the inequalities in the aspect-ratio note sandwich $`w`$ between $`3uv/(2r)`$ and $`3uv/r`$ for $`u\ge3r`$, and sandwich $`J/r`$ between $`(4/3)A/w`$ and $`4A/w`$. Thus $`J`$ has pole order $`m`$ when $`n=2m`$, while $`P`$ has order $`3m`$. The factor equation makes $`K`$ bounded at the boundary point in question. If there is a second conjugate boundary point the same is true there by conjugacy. Since $`K`$ is regular elsewhere, $`K`$ is a constant, and it is positive by the factor equation on ordered collisions.

Now $`P=b_3J^3+b_1J+b_0`$ with $`b_3=1/(8K),\ b_0=-256r^3/K\ne0`$, and
```math
 A=(K+72JP-21J^2)/(64r^2).
```
The leading term of $`A`$ is $`9J^4/(64Kr^2)`$, with no cubic term. As $`u^2=O(J^2)`$ near a pole, $`u^2=P^2/(A-u^2)`$ gives
```math
                   u^2=\frac{r^2}{9K}J^2+O(1).
```
The same bound holds at the other pole if present, either by conjugacy of the rational function or the same local expansion. Therefore $`u^2=\kappa^2 J^2+\lambda`$ identically, with $`\kappa^2=r^2/(9K)`$ and constant $`\lambda`$. Then
```math
 P(J)^2=(\kappa^2J^2+\lambda)(A(J)-\kappa^2J^2-\lambda)
```
is a polynomial identity because $`J`$ is nonconstant. Compare coefficients of $`J^3`$. The left coefficient is $`2b_0b_3`$. The only odd term of $`A`$ is $`9 b_0 J/(8r^2)`$, so the right coefficient is $`\kappa^2\cdot 9 b_0/(8r^2)=b_0b_3`$, a contradiction.

It follows that $`n>2m`$. Hence $`m\ge3,n\ge9`$, $`d_Y=m+n\ge12`$ in the one-point case, and $`d_Y=2(m+n)\ge24`$ in the real-quadratic two-point case.

## Scope

This excludes infinite integral collision families on curves below the stated degree thresholds, not individual integral points even on low-degree curves. It leaves higher-degree families and points not lying in any single curve entirely open. The pole-order obstruction also shows why a proposed fixed-displacement family with exactly quadratic middle-width growth cannot lie on a curve with only one or two places at infinity.
