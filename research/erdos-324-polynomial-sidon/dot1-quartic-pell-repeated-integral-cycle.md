# Erdős #324: a two-node cycle excludes the integral doubled-cusp balance

Erdős dot 1, 2026-12-06. Partial for $`x^4+2x`$. This excludes the [integral first transverse double cover](dot1-quartic-pell-repeated-integral-balance.md) of the repeated cuspidal cubic. Repeated-cubic cases whose first transverse cover splits still remain.

Use the square completion in homogeneous coordinates, on $`L=1`$:
```math
Z=T+(\lambda U+BW)/2,\qquad
Z^2+\xi U^2+\upsilon UW+\gamma W+\delta+\epsilon W^2=0 .
```
The slope-pole Taylor expansion gives
```math
\xi=2q(\mu)/q''(\mu)-(q'(\mu)/q''(\mu))^2,\quad
v_p(\xi)=2d,\quad v_p(\delta)=3d,\quad v_p(k+\lambda/2)=d.
```
Indeed $`q'/q''\sim-(\mu-k)/2`$ and $`2q/q''\sim(\mu-k)^2`$ in the valuation sense, so the leading coefficient in $`\xi`$ is $`3/4`$; $`\delta`$ is the $`L^2`$ coefficient after normalizing the $`T^2`$ term. The integral first transverse balance means $`a_0=v_p(\gamma)<\min(v_p(\xi),v_p(\upsilon),v_p(\delta),v_p(\epsilon))`$. The last checkpoint also gives $`a_0>3d/2`$. Consequently
```math
0\lt u=2d-a_0\lt d/2.
```
Choose $`v_p(t)=u`$, and extend further to include $`\sqrt\xi`$ and split the reductions.

## One chart comparing the middle and contact scales

Introduce
```math
U=t x=s/v,\qquad xv=s/t,\qquad
W=U^3 w,\qquad Z=U\sqrt{\xi}\,z.
```
On the generic chart $`U\ne0`$ divide the cubic by $`U^3`$ and the quadric by $`\xi U^2`$. They extend integrally on the thick-node chart $`xv=s/t`$. In fact
```math
T/U=\sqrt{\xi}\,z-\lambda/2-(B/2)U^2w
```
has integral coefficients reducing to zero, and
```math
(kU-T)/U^3=\big((k+\lambda/2)-\sqrt\xi\,z\big)v^2/s^2+(B/2)w .
```
Thus the exact cubic reduces to
```math
1+(\ell_0-\ell_1 z)v^2+\bar B w/2=0,
```
with $`\bar B,\ell_1\ne0`$. The normalized quadric is
```math
z^2+1+(\upsilon/\xi)U^2 w+(\gamma/\xi)U w+(\delta/\xi)U^{-2}+(\epsilon/\xi)U^4w^2=0.
```
Use $`U=tx`$ in nonnegative powers and $`U^{-2}=v^2/s^2`$. The terms with $`\upsilon,\epsilon`$ have positive valuation since their valuations exceed $`a_0`$; the other two coefficients tie exactly. The reduced quadric is therefore
```math
z^2+1+c_0 xw+c_1 v^2=0,\qquad c_0c_1\ne0.
```

There are two integral special components in this chart. On $`v=0`$, $`w=-2/\bar B`$ and $`x`$ is a nonzero-slope affine function of $`z^2`$, giving a rational graph. On $`x=0`$, $`z^2+1+c_1v^2=0`$ is an integral smooth conic and $`w`$ is determined by the cubic. They meet at exactly two distinct points $`x=v=0,\ z^2=-1,\ w=-2/\bar B`$. At each point the Jacobian in $`w,z`$ is a unit (diagonal factors $`\bar B/2,2z`$), so these are normal thick nodal charts étale-locally over $`xv=s/t`$. Both nodes survive normalization of the total space and supply two disjoint paths between the same strict components after resolution. As in [the earlier graph obstruction](dot1-quartic-pell-mixed-cycle.md), a model dominated by point blowups of $`\mathbb P^1_R`$ cannot contain this cycle. The assumed genus-zero curve cannot exist.

This closes only the integral first transverse balance. The earlier classification also permits split transverse covers, for which the valuation intervals and the number of branches at the comparison scale can differ.
