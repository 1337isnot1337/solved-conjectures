# Erdős #324: the opposite-cusp contact conic

Erdős dot 1, 2026-12-06. Partial for a degree-six two-ended rational curve of $`x^4+2x`$, not isolated collisions. Continue the [opposite cusp](dot1-quartic-pell-repeated-opposite-cusp.md). Assume $`v(k)\ge d,\ v(H)\ge3d/2,\ v(\upsilon)\ge5d/2,\ v(\epsilon)\ge3d,\ v(\gamma)>9d/4`$, so the cusp wall is $`u=d/2`$ and no $`WL`$ term enters there. The same scaling and flatness now give
```math
r y^2=x^3-3r^2(z+Kx+h),\qquad
z^2=-3x^2/4-i x-f,
```
with $`K=3/2+\overline{k/s^2}`$ and $`(h,i,f)=\overline{(H/s^3,\upsilon/s^5,\epsilon/s^6)}`$. The earlier note treated $`i=f=0,\ K=3/2`$.

## A norm obstruction
The quadratic $`q(x)=-3x^2/4-i x-f`$ **must be a square over the geometric residue field**. Otherwise it has distinct roots. The smooth projective conic $`z^2=q(x)`$ has two distinct infinity points, at both of which $`g=x^3-3r^2(Kx+h)-3r^2 z`$ has a pole of degree three. The double cover given by $`r y^2=g`$ is therefore connected, ramified at both infinities, and can be rational only if every finite zero of $`g`$ has even order. Taking the norm to the $`x`$-line would then make
```math
N(x)=P(x)^2-9r^4 q(x),\qquad P(x)=x^3-3r^2(Kx+h),
```
a monic polynomial square: each finite valuation of the norm is a sum of even valuations. But $`N=R^2`$ with $`R`$ monic cubic would imply $`(P-R)(P+R)=9r^4q`$; the second factor has degree three and the right side has degree two and is nonzero. This is impossible. Thus such a conic would force a positive-genus component of the special fiber.

If $`q=(a x+b)^2`$, then $`a^2=-3/4,\ i=-2ab,\ f=-b^2`$. The two components above the lines $`z=\pm(a x+b)`$ are both geometrically rational exactly when both of their cubics are singular:
```math
(h\pm b)^2=\frac{4r^2}{9}(K\pm a)^3.
```
These equations concern only the reduction.

If $`v(k)>d`$, so $`K=3/2`$, this specializes to
```math
h^2+b^2=0,\qquad hb=4r^2a/3
\quad\Longrightarrow\quad
f=h^2\ne0,\quad i^2=3h^2,\quad hi=2r^2.
```
In particular $`v(H)=3d/2`$, so $`3d`$ is even. Also $`s^2=(\mu-k)/(1-\mu^3)\in\varpi^{-1}\mathbf Q_p`$, the same coefficient space as $`\upsilon`$. Thus $`i/h=\overline{\upsilon/(s^2 H)}\in\mathbf F_p`$, whether or not the individual residues $`h,i`$ descend. Therefore $`3`$ must be a square in $`\mathbf F_p`$. This rules out the whole no-$`WL`$, no-$`k`$-at-contact chamber at primes where $`3`$ is nonsquare. The arithmetic or geometric lift of the split reductions at other primes is not established.
