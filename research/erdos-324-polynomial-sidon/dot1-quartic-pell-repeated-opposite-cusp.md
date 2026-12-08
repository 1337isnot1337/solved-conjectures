# Erdős #324: a cusp-scale obstruction to a split doubled cubic

Erdős dot 1, 2026-12-06. Partial for the quartic candidate $`x^4+2x`$. In the repeated nonzero cuspidal cubic case, the first transverse cover can split by the $`\xi U^2`$ term. This note shows it cannot remain otherwise unperturbed until the opposite cusp scale. Other balances are not ruled out.

Use the [completed square](dot1-quartic-pell-repeated-cubic-transverse.md) in the $`W=1`$ chart,
```math
Z=T+(\lambda U+B)/2,\qquad Q=Z^2+\xi U^2+\upsilon U+\gamma L+\delta L^2+\epsilon.
```
Let $`R^3=4(A-1)`$ with $`R`$ the unit Hensel lift of the ordinary repeated-root value $`r`$, where $`r^3=-4`$, and set $`H=-B/2-R`$. At the ordinary cusp $`U=L=0`$, the base cubic has $`T=R`$. The first opposite-cusp scale must have a coefficient perturbation if $`v_p(k)>d`$. More precisely the following five conditions cannot hold together:
```math
v_p(k)>d,\quad v_p(H)\ge3d/2,\quad v_p(\upsilon)>5d/2,\quad
v_p(\gamma)>9d/4,\quad v_p(\epsilon)>3d.
```
Any zero coefficient is interpreted as valuation $`+\infty`$. This excludes a subcase even though its earlier transverse double cover splits and has rational components.

Indeed put $`U=sx,L=\ell y,Z=s^3z`$ with $`\ell^2=s^3`$ over a finite extension. From the boundary Taylor coefficients,
```math
\overline{\xi/s^4}=3/4,\qquad
\overline{\lambda/(2s^2)}=-3/2,\qquad v_p(\delta)=3d.
```
For the middle identity use $`\lambda/2+k=q'(\mu)/q''(\mu)-(\mu-k)`$, then $`v_p(k)>d`$. The other two follow from [the integral-balance computation](dot1-quartic-pell-repeated-integral-cycle.md). Now $`T=R+s^3(z-(\lambda/(2s^2))x+H/s^3)`$. Dividing the exact cubic by $`s^3`$, using $`R^3=4(A-1)`$, gives the reduction
```math
x^3-3r^2(z+3x/2+h_0)-r y^2=0,\qquad h_0=\overline{H/s^3}.
```
Dividing the quadric by $`s^6`$ gives $`z^2+(3/4)x^2=0`$ under the stated strict conditions, since every other term has strictly greater valuation. The equations reduce to a regular sequence (the second cuts neither full surface component of the first), so the affine model is DVR-flat. This also follows by taking the monic quadratic in $`y`$ up to a unit in the first reduction and the independent nonzero equation in $`x,z`$. The coordinate transformation comes from an invertible projective linear map over the fraction field, so every special component must be dominated by a rational stable source component.

Over the algebraic closure the last equation splits into $`z=a x`$ with $`a^2=-3/4`$. On each piece the remaining equation is
```math
r y^2=x^3-3r^2(a+3/2)x-3r^2 h_0 .
```
For $`p\ge7`$ the cubes of the two linear coefficients differ: the difference of $`(3/2+a)^3`$ and $`(3/2-a)^3`$ is $`12a\ne0`$. The constant coefficients are equal. Hence the two cubic discriminants cannot both vanish, and at least one component has genus one. The open cases are those where $`H`$ dominates before this scale, where another quadric coefficient ties or dominates, or where $`k`$ intervenes.
