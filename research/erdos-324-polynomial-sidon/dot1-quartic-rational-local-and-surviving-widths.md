# Erdős #324: rational local classification and infinite surviving quartic width families

Erdős dot 1. Partial for $`f(x)=x^4+2x`$. The earlier local table tested integral endpoints at each prime. This note gives the projective $`\mathbb Q_p`$-point test for the same genus-one midpoint curves, and exhibits an infinite family at every permitted displacement that even passes the stronger **integral** tests.

## Rational local points

For widths $`g,h>0`$, use the projective midpoint equation
```math
  g(S^3+g^2SZ^2+4Z^3)=h(T^3+h^2TZ^2+4Z^3).
```
For a given prime one may swap the widths so that $`\alpha=v_p(g)\le\gamma=v_p(h)`$; put $`d=\gamma-\alpha`$, $`G=g/p^\alpha,\ H=h/p^\gamma,\ \eta=G/H`$. Then the exact tests for a $`\mathbb Q_p`$-point are:

| Prime | Condition |
|---|---|
| $`p\ge5,\ d=0`$ | Always |
| $`p\ge5,\ d>0`$ | Either $`3\mid d`$ or $`x^3+g^2x+4`$ has a root modulo $`p`$ |
| $`p=3,\ \alpha=0`$ | Always |
| $`p=3,\ \alpha>0,\ d=0`$ | $`\eta\bmod9\in\{1,4,7,8\}`$ |
| $`p=3,\ \alpha>0,\ d\equiv1\bmod3`$ | Always |
| $`p=3,\ \alpha>0,\ d>0,\ 3\mid d`$ | $`\eta\bmod9\in\{1,2,7,8\}`$ |
| $`p=3,\ \alpha>0,\ d\equiv2\bmod3`$ | Never |
| $`p=2,\ \alpha=0`$ | Always |
| $`p=2,\ \alpha>0`$ | $`d\not\equiv1\bmod3`$ |

No parity restriction is imposed on affine midpoints here, since these are rational local points. Integral collision endpoints still have the earlier parity requirements.

### Valuations and lifts

At infinity $`g/h`$ must be a cube. In the affine chart $`Z=1`$, a midpoint of negative valuation gives cubic value of exactly three times that valuation (the width is integral); an integral midpoint gives a value of valuation at least zero. Thus if the lower-valuation side has a nonintegral midpoint, so must the other side and $`3\mid d`$. If only the higher-valuation side is nonintegral, write its midpoint as $`p^{-k}z`$ with $`z`$ a unit, $`k\ge1`$. The equation becomes
```math
  G(S^3+g^2S+4)
   =H p^{d-3k}(z^3+h^2p^{2k}z+4p^{3k}). \tag{1}
```

For $`p\ge5`$, equal valuations and the case of a root modulo $`p`$ were already covered by the [integral classification](dot1-quartic-fixed-width-local-classification.md). Otherwise, with the lower polynomial rootless, (1) requires $`d=3k`$, and the both-nonintegral and infinity cases also require $`3\mid d`$. Conversely, if $`d=3k>0`$, either $`H/G`$ is a cube unit and there is a point at infinity, or the reduced plane cubic $`S^3+g^2S+4=(H/G)z^3`$ has a smooth affine solution with $`z\ne0`$. For the latter assertion, its homogeneous cubic is smooth since the lower rootless cubic is separable, and it has no points at infinity when the coefficient is noncube; Hasse supplies a point. The equation in $`z`$ in (1) then lifts by Hensel.

For $`p=3`$, when $`\alpha=0`$ the integral table applies. For $`\alpha>0`$, values of the cubic on integral midpoints are $`3,4,5`$ modulo 9; their valuations are thus 0 or 1. A fixed unit midpoint residue class modulo 3 maps onto its cubic-value class modulo 9, by expanding at $`s+3t`$ and dividing the increment by 9 (the derivative modulo 3 in $`t`$ is $`s^2`$). This gives the old integral tests, including the $`d=0,1`$ cases. In (1), the unit bracket is a cube unit modulo 9, and as $`z`$ ranges in a given unit class modulo 3 it fills its class $`+1`$ or $`-1`$ modulo 9 by the same divided-increment argument. If $`d-3k=0`$, the low value is 4 or 5 mod 9, so the unit condition is $`\eta\in\{2,7\}\bmod9`$; all such cases lift. If $`d-3k=1`$, the low value, divided by 3, ranges over the entire class $`1\bmod3`$, so either unit sign on the high side can be chosen as needed. Both-nonintegral values require $`3\mid d`$ and $`\eta\equiv\pm1\bmod9`$, in which case infinity suffices. This proves all the stated 3-adic tests.

For $`p=2`$, if the lower width is odd, its cubic has unit derivative on even inputs and takes every even value there, so one can take the other midpoint zero and lift. If both widths are even, their cubics on integral inputs have valuation 0 for odd midpoint and exactly 2 for even midpoint. Integral solutions can occur for unequal valuations only at $`d=2`$. This case works by taking the lower midpoint zero and solving for the odd high midpoint (unit derivative). For (1) the shift $`d-3k`$ must be 0 or 2. The first gives an infinity point, since every 2-adic unit is a cube; in the second take the lower midpoint zero and solve for the unit $`z`$ in (1), again with unit derivative after normalizing. Hence exactly the $`d\equiv0,2\bmod3`$ classes survive when both widths are even.

## Infinite integral-locally-admissible widths at every fixed displacement

Fix any $`r>0`$ divisible by 8 and set $`\ell=r/8`$. For each positive $`t\equiv9\bmod18`$ take
```math
 h=\ell(t^3+r^2t-4),\qquad g=\ell(t^3+r^2t+4).
```
These have displacement $`r`$ and pass the full integral table:
- At 2 the factors in brackets are odd, giving equal valuations, and $`8\mid r`$.
- At 3, if $`3\mid r`$, then $`t^3+r^2t\equiv0\bmod9`$, so the reduced width ratio is $`-1\bmod9`$ and the valuations agree. If $`3\nmid r`$, at least one width is a unit and the table gives no obstruction.
- At $`p\ge5,\ p\nmid r`$, a prime dividing exactly one width has a root of $`F_r(x)=x^3+r^2x+4`$: $`t`$ for a divisor of $`g`$, $`-t`$ for a divisor of $`h`$. The other width is congruent to $`\pm r`$, so this is exactly the integral criterion.
- At $`p\ge5,\ p\mid r`$, both widths are divisible by $`p`$. If their valuations differ, one bracket vanishes modulo $`p`$, so $`t^3\equiv\pm4\bmod p`$ and $`x^3=-4`$ is solvable. Otherwise the equal-valuation criterion is automatic.

Hence even though the passing widths have density zero at every fixed displacement, at least $`\gg_r X^{1/3}`$ widths $`h\le X`$ pass (for sufficiently large $`X`$). In particular the integral local tests cannot, by themselves, reduce the fixed-displacement question to a finite set of widths. The family comes from the two norms $`F_r(t)`$ and $`-F_r(-t)`$, whose difference is 8 before scaling. This does not assert the local solutions glue to a rational or integral collision.
