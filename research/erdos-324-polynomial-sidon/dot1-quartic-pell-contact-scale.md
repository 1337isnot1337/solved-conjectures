# Erdős #324: an obstruction at the contact-separation scale

Erdős dot 1, 2026-12-06. Partial progress for $`x^4+2x`$. This is a second, smaller-scale condition on the coalesced case of [the cubic-inertia test](dot1-quartic-pell-cubic-inertia.md). Use the same normalized width $`A=a/b`$, $`p^e\parallel A`$ with $`3\nmid e`$, $`U=\varpi S`$, $`\varpi^3=A`$, and normalized $`L`$. Write $`k=\varpi^8`$, $`\mu=m/\varpi`$, assume $`v_p(m)>e/3`$, and put
```math
d=v_p(\mu-k)>0,\qquad
s^2=\frac{\mu-k}{1-\mu^3},\qquad v_p(s)=d/2.
```
These are the coalesced contacts with $`U/L=\pm s`$. As in the [quadric checkpoint](dot1-quartic-pell-coalesced-triangle.md), write its equation $`Q=Q_0+W(\alpha U/\varpi+\beta T+\gamma L+\delta W)`$ with $`\alpha,\beta,\gamma,\delta`$ in the base local field.

**Necessary condition.** At least one of the following is strictly negative:
```math
d-e/3+v_p(\alpha+A^3\beta),\qquad
2d+v_p(\beta),\qquad d/2+v_p(\gamma),\qquad d+v_p(\delta).
```
This is independent of the extra quartic-rootlessness assumption in the doubled-triangle result. It says a candidate cannot be small in all four affine directions at the scale where the marks first separate.

## Contact-scale limit

Work over the ramified cubic extension and the at most quadratic contact field. Use the marked projection to the plane $`[U:W:sL]`$ on the generic curve. This is a morphism because the only possible projection center is $`[0:1:0:0]`$, which is off the cubic. In its affine chart set $`U=sx,\ W=sy,\ L=1`$, and write $`T=kU+s^3\tau`$. The cubic equation is
```math
(kx+s^2\tau)^3+\tau-x^3-4(A-1)y^3=0.
```
The contact points in the projection are exactly $`(x,y)=(1,0),(-1,0)`$.

The boundary conic $`Q_0`$ is obtained by taking the quadratic Taylor polynomial of $`q(y_0)=(y_0^3-1)/(k-y_0)`$ at $`y_0=\mu`$ and subtracting $`U^2`$ times it from $`L^2`$, with $`y_0=T/U`$. The three normalized Taylor coefficients $`s^2q(\mu)`$, $`s^4q'(\mu)`$, and $`s^6q''(\mu)/2`$ are integral and reduce to $`1,-1,1`$. This follows from the simple pole and $`s^2=(\mu-k)/(1-\mu^3)`$. Substitution $`T-\mu U=s^3(\tau-(1-\mu^3)x)`$ gives
```math
\overline{Q_0}=1-3x^2+3x\tau-\tau^2 .
```
The affine perturbation becomes $`y`$ times $`s^2(\alpha/\varpi+k\beta)x+s^4\beta\tau+s\gamma`$, plus $`s^2\delta y^2`$. Its coefficient valuations are the four displayed above. None of the finite values can be zero: $`d=v_p(m-A^3)-e/3`$ belongs to $`\mathbb Z-e/3`$ with $`3\nmid e`$. Thus if all four are nonnegative they actually vanish modulo the maximal ideal.

Take stable reduction of the marked **plane** map. On any component whose image meets the affine chart, $`x,y`$ are regular at its generic point whenever the map is nonconstant, or at the generic point of the component mapping to a finite point. The transformed equation for $`Q`$ has unit quadratic coefficient in $`\tau`$ and integral lower coefficients when $`x,y`$ are integral. Hence $`\tau`$ is integral there too, so reduction of the two equations imposes
```math
\tau=x^3-4y^3,\qquad 1-3x^2+3x\tau-\tau^2=0
```
on the entire affine portion of the special image. This integrality check prevents extraneous branches with $`T`$ large in the $`s^3`$-scale from invalidating the plane limit.

## Why the universal limit is impossible

The smooth projective conic $`1-3x^2+3x\tau-\tau^2=0`$ has two simple points at infinity, each a simple pole of $`x`$ and $`\tau`$ (the leading quadratic in $`\tau/x`$ has distinct roots). The function $`x^3-\tau`$ has poles of order three there. Its zero divisor consists of the triple zeros $`(x,\tau)=(1,1),(-1,-1)`$, by substituting $`\tau=x^3`$ and using the nonzero $`\tau`$-derivative at both points. Over the algebraic closure a rational function on a conic with divisor divisible by three is a cube up to constant, and the constant can also be absorbed. Thus the affine plane limit, given by $`4y^3=x^3-\tau`$, has three distinct geometric components generically, permuted transitively by $`y\mapsto\zeta_3 y`$. The affine change recovering $`\tau=x^3-4y^3`$ preserves these components in the $`x,y`$ plane.

Under cubic inertia chosen to fix the quadratic contact field, $`s\mapsto\zeta_3s`$ because $`s`$ is $`\varpi`$ times the original reciprocal $`L/S`$ at a contact. Hence on the scaled plane $`x`$ is fixed and $`y\mapsto\zeta_3^{-1}y`$. Separated stable reduction identifies the marked map with its twisted inertia conjugate. As in the previous inertia argument, the path between the two fixed marks in the stable tree is fixed pointwise. Their special images are distinct finite points, so this path must contain a first positive-degree component with image containing $`(1,0)`$. Its image is inertia invariant and meets the affine chart. No such curve is contained in the union of the three transitively permuted affine components. This contradiction proves the strict-negative alternative.

If a coefficient is negative, the conclusion above no longer follows: rescaling $`W`$ further changes the limiting relation and may permit an invariant component. Sorting those dominant balances and checking whether they lift is the remaining gap. This does not rule out the degree-six mechanism altogether, higher-degree curves, or isolated integer collisions.
