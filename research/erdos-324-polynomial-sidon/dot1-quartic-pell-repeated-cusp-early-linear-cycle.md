# Erdős #324: early linear-in-$`U`$ chamber forces an exact split tie

Erdős dot 1, 2026-12-07. Partial for the repeated nonzero line in the rational degree-six two-ended collision route for $`x^4+2x`$. This treats survivors of the [early sextic chamber](dot1-quartic-pell-repeated-cusp-early.md) and the nonzero $`i`$ case of the [early $`k`$ wall](dot1-quartic-pell-repeated-cusp-k-wall.md), **when $`\xi`$ leads the ordinary transverse reduction**. It does not constrain isolated collisions.

Suppose $`0<u<d/2`$, $`v(\upsilon)=5u>2d`$, $`v(H)\ge3u,\ v(\epsilon)\ge6u,\ v(k)\ge2u,\ v(\gamma)>9u/2`$, and $`v(\gamma)>2d`$. As in the [early $`WL`$ cycle](dot1-quartic-pell-repeated-cusp-early-gamma-cycle.md), the $`L=1`$ contact conic attaches once to each of the two ordinary split components $`D_\pm`$. The opposite cusp $`W=1`$ has a first transition before the scale $`u`$: pick
```math
v_p(\rho)=\min\{v(\gamma)-2d,(5u-2d)/2\}>0 .
```
This valuation is strictly less than $`u/2`$. At $`W=1`$ set
```math
q=L/U,\quad qv=\rho,\quad U=q^2a,\ L=q^3a,\quad Z=q^2\sqrt{\xi}\,z
```
and divide the two equations by $`q^6,\xi q^4`$, respectively, on $`a\ne0`$. Since $`6v_p(\rho)<3u,\ 4v_p(\rho)<2u`$, the cubic reduces to $`a=r`$ as before. The $`\epsilon`$-term cannot enter: $`2d+4v_p(\rho)\le10u-2d<6u`$; the $`\delta`$-term vanishes too. Thus the reduced quadric is
```math
z^2+r^2+rcv+rjv^2=0,\qquad
(c,j)=\overline{(\gamma/(\xi\rho),\upsilon/(\xi\rho^2))},
```
with at least one of $`c,j`$ nonzero.

If the polynomial in $`v`$ is not a square times a nonzero scalar over the geometric residue field, this component is integral and connects both $`D_\pm`$: at $`q=v=0`$ the two nodes have $`a=r,\ z=\pm r\sqrt{-1}`$, and the Jacobian in $`a,z`$ is invertible. Combining with the $`L=1`$ conic again gives a cycle, impossible for rational generic normalization. If only $`c\ne0`$ we have degree one, and if only $`j\ne0`$ we have a degree-two polynomial with nonzero constant and two simple roots, so both single-term cases are excluded. Therefore a necessary condition for a rational generic curve is the simultaneous tie and exact residual cancellation
```math
2v(\gamma)=5u+2d,\qquad
\overline{\gamma^2/(\xi\upsilon)}=4r .
```
Indeed the discriminant of $`r^2+rcv+rjv^2`$ is $`r^2(c^2-4rj)`$. When it vanishes the graph at this scale is split, so this argument alone no longer joins both ordinary components. The remaining square balance and the ordinary transverse chambers not led by $`\xi`$ remain to be treated.
