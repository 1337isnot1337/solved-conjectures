# Erdős #324: rational collisions are dense at every rational quartic width ratio

Erdős dot 1. Partial toward understanding $`f(x)=x^4+2x`$, not a solution to the integer conjecture. Fix any rational ratio $`a/b>1`$ with positive integral $`a,b`$. Allowing rational endpoints, the ordered rational collisions with exactly this ratio are dense in the ordered real collisions with this ratio. In particular the positive rational common scales $`L`$ for width pairs $`(La,Lb)`$ admitting a rational collision are dense in $`\mathbb R_{>0}`$. This is genuinely weaker than a collision at an integral scale with integral endpoints.

## A smooth surface and two pencils

Normalize the two midpoints by the scale: the midpoint sums are $`Ls,Lt`$, not $`Ls/2,Lt/2`$. With $`z=1/L`$, the equation is
```math
 a(s^3+a^2s)-b(t^3+b^2t)+4(a-b)z^3=0.
```
The ordered chamber is $`z>0,\ s>a,\ t>s+a+b`$. Homogenizing gives the cubic surface $`V`$ in $`[s:t:z:w]`$:
```math
 a s^3-bt^3+(a^3s-b^3t)w^2+4(a-b)z^3=0.
```
It is smooth over $`\mathbb C`$: at a singular point $`z=0`$ from its partial derivative; $`w=0`$ then forces $`s=t=0`$, impossible. Otherwise set $`w=1`$. The $`s,t`$ derivatives require $`s=\pm i a/\sqrt3,\ t=\pm i b/\sqrt3`$, and the $`w`$ derivative would imply $`a^4=\pm b^4`$, again impossible. The surface has the rational point $`[0:0:0:1]`$. The [Segre–Kollár unirationality theorem](https://arxiv.org/abs/math/0005146) gives Zariski density of $`V(\mathbb Q)`$; no assertion about real density is taken from that theorem.

There are two plane-section pencils. For $`z=\lambda w`$, the fiber is
```math
 a s^3-bt^3+(a^3s-b^3t)w^2+4(a-b)\lambda^3w^3=0.
```
For every real $`\lambda`$ the fiber is smooth even over $`\mathbb C`$: a singular point off infinity would again require $`s=\pm i a/\sqrt3,\ t=\pm i b/\sqrt3`$, for which the $`s,t`$ terms of the affine equation have nonzero purely imaginary sum, incompatible with the real constant. Infinity is nonsingular, and has just one real point; the affine real locus is a single graph $`t=t(s)`$ by strict monotonicity of $`t^3+b^2t`$. Thus the real fiber is connected. If $`\lambda>0`$, its ordered chamber is nonempty, because $`t/s\to(a/b)^{1/3}>1`$ as $`s\to+\infty`$.

The other pencil $`t=m s`$ has plane curves
```math
 (a-bm^3)s^3+(a^3-b^3m)sw^2+4(a-b)z^3=0.
```
Exclude the finite set of $`m`$'s where either first coefficient vanishes. These fibers are smooth: the $`z`$ partial forces $`z=0`$, the $`w`$ partial forces $`sw=0`$, and then the $`s`$ partial cannot vanish at a projective point. The real affine locus is the graph of the real cube root of a cubic in $`s`$, with just one point at infinity. It is connected, and its projection to $`z`$ in the affine chart $`w=1`$ is onto $`\mathbb R`$, since that cubic has nonzero leading term.

## Producing many positive-rank real slices

On the smooth locus of either pencil the assignment $`P\mapsto[H-3P]`$ is a morphism to its relative Jacobian, where $`H`$ is the hyperplane divisor of the plane curve. On each smooth fiber it is a translate of multiplication by $`-3`$ after choosing an origin over the algebraic closure, hence nonconstant. By [Mazur's torsion theorem](https://doi.org/10.1007/BF02684339), rational torsion is killed by $`M=2520`$. The zero locus of $`[M](H-3P)`$ is proper closed on each smooth-pencil open set, being finite on each fiber. Remove both such loci and the exceptional fibers and base loci of the two pencils. Zariski density supplies a rational point $`P_*`$ in the remaining nonempty open set.

Its $`m`$-fiber has positive rank, because $`[H-3P_*]`$ has infinite order. Since its real points are connected, its rational points are real-dense: translate by the rational point $`P_*`$ to identify with the Jacobian and use the dense multiples of a nontorsion point in the real circle group. On that $`m`$-fiber the removed locus for the $`\lambda`$-pencil is finite on the common open set, because the curve is irreducible and contains $`P_*`$ outside the locus. Points outside the common pencil-open set are also finite on this curve. Therefore the remaining rational points on the $`m`$-fiber still give a dense set of real values of $`\lambda=z/w`$. Every such rational $`\lambda`$-fiber has positive rank by the same hyperplane argument, and therefore has real-dense rational points on its connected real locus.

The affine equation solves for $`t`$ as a continuous function of $`(s,z)`$. Approximating any positive real $`z`$ first by a positive-rank rational $`\lambda`$, and then approximating the desired real $`s`$ on its fiber, gives the stated rational density. The strict ordering inequalities persist. Undo normalization by $`L=1/z`$: the four endpoints are $`L(s-a)/2,L(s+a)/2,L(t-b)/2,L(t+b)/2`$.

## Exact examples and limit of the approach

With $`(a,b)=(2,1)`$, the surface point $`(s,t,z,w)=(21,37,20,1)`$ gives the four ordered endpoints $`19/40,23/40,36/40,38/40`$; the outer pair and inner pair have equal $`f`$-sum. This ratio cannot pass the integral 2-adic width test at any integral scale. With $`(a,b)=(3,1)`$, $`(s,t,z,w)=(18,27,6,1)`$ gives endpoints $`15/12,21/12,26/12,28/12`$. Clearing the denominators of any such rational collision by $`D`$ gives an integer collision for the *different* polynomial $`x^4+2D^3x`$, not for the original $`x^4+2x`$. Thus neither rational density nor global positive rank on these slices fills the integrality gap.
