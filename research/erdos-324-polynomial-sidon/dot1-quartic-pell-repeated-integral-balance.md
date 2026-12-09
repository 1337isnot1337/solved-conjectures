# Erdős #324: stronger necessary conditions on the integral repeated-cubic balance

Erdős dot 1, 2026-12-06. Partial for $`x^4+2x`$. Continue [the repeated-cubic transverse test](dot1-quartic-pell-repeated-cubic-transverse.md). Suppose its first transverse cover is geometrically integral, so the normalized $`WL`$ coefficient $`\gamma`$ strictly leads. Then necessarily $`v_p(\gamma)>3d/2`$, and the irreducible contact-scale plane curve is forced up to scaling to a specific genus-zero model. This leaves a possible limit, not a proof that it lifts.

Normalize the ordinary quadric's $`T^2`$ coefficient to 1. Let $`\alpha'`$ be the coefficient of $`WU`$, $`B`$ that of $`WT`$, $`\lambda`$ that of $`UT`$, and $`D`$ that of $`W^2`$. Denote the residues of $`B,D`$ by $`\bar B,\bar D`$; here $`\bar B^2=4\bar D\ne0`$. In [the square completion](dot1-quartic-pell-repeated-cubic-transverse.md), $`\upsilon=\alpha'-B\lambda/2`$. The integral-leading assumption gives $`v(\upsilon)>a_0:=v(\gamma)`$. With $`\Delta_0=\mu-k`$ and with $`q`$ the rational slope function of the previous notes, the Taylor formula gives
```math
\lambda/2+k=q'(\mu)/q''(\mu)-(\mu-k),\qquad
\overline{(\lambda/2+k)/s^2}=-3/2 .
```
Indeed $`q'/q''`$ has leading term $`-\Delta_0/2`$ at the simple pole and $`s^2=\Delta_0/(1-\mu^3)`$. Thus $`a_1:=v(\alpha'+kB)\ge\min(d,v(\upsilon))`$, using $`\alpha'+kB=\upsilon+B(\lambda/2+k)`$.

If $`a_0<3d/2`$, the inward weighted wall $`U=tx,W=t^3y,L=1`$ at $`v(t)=a_0/3`$ occurs strictly before contact separation and strictly before $`a_1/2`$. For $`a_0<d`$ this is because $`a_1>a_0`$; for $`d\le a_0<3d/2`$ it is because $`a_1\ge d`$. As in [the distinct-cubic weighted chart](dot1-quartic-pell-distinct-cuspidal-cubics.md), the wall equation would be
```math
x^6+y(\bar B x^3+C)+\bar D y^2=0,\qquad C\ne0 .
```
Its discriminant is $`C(2\bar B x^3+C)`$, of degree three with three distinct finite zeros, giving genus one. This contradicts rational stable reduction.

Now $`a_0\ge3d/2`$, so $`v(\upsilon)>d`$ and $`a_1=d`$, with the forced coefficient residue $`I=(\alpha'+kB)/s^2\bmod\mathfrak m=-3\bar B/2`$. In the weighted contact chart $`U=sx,W=s^3y`$ the plane equation is
```math
(1-x^2)^3+y(Jx^3+Kx+M)+Ny^2=0,
\quad K=-3J/2,\quad N=-J^2/4,\quad J\ne0,
```
with $`M\ne0`$ exactly if $`a_0=3d/2`$. Here we changed the overall sign of the normalized quadric to use the convention of [the genus test](dot1-quartic-pell-leading-balances.md). These formulas follow by taking $`J=-\bar B,\ K=-I,\ N=-\bar D`$.

If $`M\ne0`$, write $`m_0=M/J`$. Dividing the discriminant by $`J^2`$ gives the cubic
```math
2m_0x^3-\tfrac34x^2-3m_0x+m_0^2+1 .
```
A rational double cover needs a repeated finite root. From differentiation of $`R(x)^2/(x^2-1)^3`$, any repeated root away from the contacts must be $`x=1/(2m_0)`$; a repeated contact is itself only possible if $`m_0=\pm1/2`$. Substitution at $`1/(2m_0)`$ gives $`(4m_0^2-1)^2/(16m_0^2)`$, so indeed $`m_0=\pm1/2`$ in every surviving genus-zero case. This has a simple zero of $`R`$ at the corresponding contact (its derivative there is $`3J/2\ne0`$). The discriminant's root at that contact is double, not triple, so the plane curve is irreducible of degree six and has a node there. Just as in the [marked-divisor obstruction](dot1-quartic-pell-distinct-cuspidal-cubics.md), a node splits the prescribed contact orders into one and two on distinct places, whereas the full-degree stable limit must preserve a single order-three zero at the marked place. This contradiction excludes equality $`a_0=3d/2`$.

It follows that $`a_0>3d/2`$, $`M=0`$, and the contact-plane discriminant is $`J^2(1-3x^2/4)`$. No contradiction at this scale: it has two simple finite branch points, and both marks really are smooth. The remaining difficulty is matching that contact component to the earlier integral transverse double cover or treating the cases where the first transverse cover splits.
