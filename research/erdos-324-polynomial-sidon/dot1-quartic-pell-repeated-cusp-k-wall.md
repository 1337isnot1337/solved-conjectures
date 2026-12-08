# Erdős #324: the $`k`$-led opposite-cusp wall

Erdős dot 1, 2026-12-06. Partial obstruction for degree-six two-ended collision curves of $`x^4+2x`$, not isolated collisions. Continue the [early cusp analysis](dot1-quartic-pell-repeated-cusp-early.md) in its notation. Assume
```math
u=v(k)/2\lt d/2,\qquad
v(\gamma)>9u/2,\qquad (v(H),v(\upsilon),v(\epsilon))\ge(3u,5u,6u)
```
componentwise. Take $`t=\varpi^4`$, so $`k=t^2`$. In the same opposite-cusp coordinates, $`v(\lambda/2+k)=d`$ now gives
```math
r y^2=x^3-3r^2(z+x+h),\qquad z^2+i x+f=0,
\quad (h,i,f)=\overline{(H/t^3,\upsilon/t^5,\epsilon/t^6)} .
```
The initial equations are a regular sequence, exactly as before. All three residual coefficients belong to $`\mathbf F_p`$: $`t^3=A^4,\ t^6=A^8`$, and $`\upsilon`$ is in $`\varpi^{-1}\mathbf Q_p`$, so $`\upsilon/t^5\in\mathbf Q_p`$. We are in the repeated root case $`r^3=-4`$ over $`\mathbf F_p`$.

If $`i=0`$, on each component $`z=z_0`$ with $`z_0^2=-f`$, the cubic is singular precisely when $`(z_0+h)^2=4r^2/9`$. Avoiding a genus-one component therefore requires either $`f=0,\ h=\pm2r/3`$, or $`h=0,\ f=-4r^2/9`$. These are necessary, not lifting statements.

If $`i\ne0`$, eliminate $`x`$ to obtain
```math
-r i^3 y^2=F(z)=z^6+A_4 z^4+A_2z^2+Cz+A_0
```
where $`A_4=3f,\ A_2=3f^2-3r^2i^2,\ C=3r^2i^3,\ A_0=f^3-3r^2i^2f+Ch`$. There is no genus-one or higher component iff
```math
F(z)=(z^2-Tz+D)^2(z^2+2Tz+T^2+D)
```
for $`T,D\in\mathbf F_p^\times`$. Indeed, a perfect-square $`F`$ is impossible: absence of $`z^5,z^3`$ forces its monic cubic square root to have neither quadratic nor constant term, contradicting $`C\ne0`$. For genus zero the canonical monic square divisor root must have degree two; it descends under Frobenius even in the presence of triple or quadruple roots. Write the final factor as $`z^2+2Tz+V`$, then the $`z^3`$ and $`z^1`$ coefficients imply $`T\ne0,\ V=T^2+D,\ C=-2T^3D`$. Conversely such a factorization leaves precisely two squarefree roots.

In particular the necessary surviving residues can be enumerated exactly. Set $`q=T/i`$. The $`z^4,z^2,z^1`$ coefficients are equivalent to
```math
f=D-2T^2/3,\quad 3r^2i^2=T^2(T^2/3-3D),\quad
D=-3r^2i^3/(2T^3).
```
Thus $`i^2=9r^2(q-3/2)/q^5`$, with $`q\ne0,3/2`$. Each nonzero square on the right produces two $`i`$'s; $`f,h`$ are then uniquely determined by matching $`A_4,A_0`$. There is no double counting because $`T,D`$ come from the canonical square factor. The quadratic character on the right is that of $`q(q-3/2)`$. Its sum over the field is $`-1`$: completing the square, the equation $`b^2=q(q-3/2)`$ has $`p-1`$ solutions by factoring the difference of squares into two nonzero factors with fixed product. With the two zeros removed this gives exactly $`p-3`$ triples $`(i,f,h)`$ with $`i\ne0`$. An independent brute-force square-divisor check on 106,488 triples over $`p=31,43`$ found 28 and 40 survivors, respectively, with no mismatch. Whether any of these reductions lift to a rational degree-six curve remains open.
