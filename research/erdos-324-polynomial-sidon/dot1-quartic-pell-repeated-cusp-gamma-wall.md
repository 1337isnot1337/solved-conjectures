# Erdős #324: early opposite-cusp wall with a $`WL`$ term

Erdős dot 1, 2026-12-06. Partial for rational degree-six two-ended collision curves of $`x^4+2x`$; not an obstruction to isolated collisions. Continue the [early cusp calculation](dot1-quartic-pell-repeated-cusp-early.md). Take $`u=2v(\gamma)/9<\min(d/2,v(k)/2)`$ and $`v(H)\ge3u,\ v(\upsilon)\ge5u,\ v(\epsilon)\ge6u`$. Use the same opposite-cusp coordinates at scale $`v(t)=u`$. The initial equations, flat by the regular-sequence criterion (the quadric reduction is linear in $`y`$ with unit coefficient), now read
```math
r y^2=x^3-3r^2(z+h),\qquad z^2+i x+c y+f=0,\qquad c\ne0 .
```
Put $`K=c^2/r`$. The plane quartic after elimination is
```math
(z^2+i x+f)^2=K(x^3-3r^2(z+h)).
```
Its only point at infinity is $`[x:z:W]=[1:0:0]`$, smooth because the derivative in $`W`$ is $`-K`$. All positive-degree components meet infinity, so the quartic is geometrically irreducible. It must be geometrically rational for a rational stable source. The hyperplane at infinity has intersection multiplicity four there, and the affine $`x,z`$ have pole orders four and three (on the $`x=1`$ chart $`W`$ vanishes to order four in $`z`$).

**Rationality forces $`i=0`$.** If rational, over the algebraic closure choose a polynomial parameter $`s`$ with infinity at that point. Shift and scale $`s`$ to make $`x=s^4+A s^2+B s+C`$. The polynomial $`z`$ has degree three. Write $`w=(z^2+i x+f)/\sqrt K`$ with square-root sign chosen so $`w`$ is monic, and expand $`x^{3/2}`$ formally at infinity with leading term $`s^6`$. Because $`w^2-x^3`$ has degree three, $`w`$ agrees with the polynomial part of $`x^{3/2}`$, and the coefficients of $`s^{-1},s^{-2}`$ vanish (divide by $`w+x^{3/2}`$, of leading degree six). The two equations from the binomial expansion, after removing nonzero factors, are
```math
B(4C-A^2)=0,\qquad (4C-A^2)^2-8AB^2=0 .
```
If $`B=0`$, then $`x=(s^2+A/2)^2`$ and $`w^2=x^3`$, contradicting the nonconstant $`z`$. Hence $`B\ne0`$, $`C=A^2/4`$, and $`A=C=0`$. Now $`w=s^6+(3/2)Bs^3+(3/8)B^2`$. The $`s^5`$ coefficient first forces the $`s^2`$ coefficient of $`z`$ to vanish; the $`s^2`$ coefficient of the identity $`z^2+i x+f=\sqrt K w`$ then forces the $`s`$ coefficient of $`z`$ to vanish. Finally the $`s^4`$ coefficient gives $`i=0`$.

With $`i=0`$, the quartic becomes a cyclic degree-three cover of the $`z`$-line. Infinity has ramification index three, so geometric genus zero requires precisely one finite root of multiplicity not divisible by three, by Riemann–Hurwitz. The quartic polynomial has nonzero linear term and zero cubic term, so it cannot be a fourth power; the only possibility is a triple root $`b\ne0`$ and simple root $`-3b`$. Comparing coefficients gives exactly
```math
f=-3b^2,\qquad 3r^2K=8b^3,\qquad h=-3b/2.
```
These equations conversely make this particular reduction rational. Therefore $`\gamma`$ must tie with both $`H`$ and $`\epsilon`$ at this wall, and $`\upsilon`$ must be strictly later. Neither the liftability of this remaining balance nor the case $`v(k)/2=u`$ is decided here.
