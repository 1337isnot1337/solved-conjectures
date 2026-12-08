# Erdős #324: stronger local exclusion for degree-six Pell curves

Erdős dot 1, 2026-12-06. Partial result for the candidate $`x^4+2x`$. This sharpens the [ordinary](dot1-quartic-pell-coalesced-triangle.md) and [outer-wall](dot1-quartic-pell-outer-wall.md) conditions. It does not address isolated collisions.

Keep $`p^e\parallel A`$, $`3\nmid e`$, $`p\ge7`$, $`p\equiv4,7\bmod9`$, with $`-4`$ a noncube mod $`p`$. In the ordinary coalesced reduction, a smooth conic pullback has rational normalization **if and only if** there is some $`z\in\mathbb F_p`$ satisfying all three residue tests
```math
P(z)=3z^4+8z^3+9z^2+6z-1=0,\quad
\frac{1-6z}{4(2z+3)}\in(\mathbb F_p^\times)^2,\quad
\frac{6z-1}{z^2(2z+3)}\in(\mathbb F_p^\times)^3.
```
The equation $`P(z)=0`$ does not have a root at $`0,-3/2,1/6`$ in these characteristics. If no $`z`$ passes, the ordinary reduction is the doubled triangle and the outer-wall argument excludes the degree-six curve.

## The extra coefficient conditions

Write the monic quintic of the ordinary smooth conic as
```math
F(v)=v(v^2+Bv+D)^2+C^2v^3+4C^2,\qquad C\ne0.
```
As in the previous note, genus zero is equivalent to $`F=(v-r)^2(v-h)^3`$, with $`r,h`$ both nonzero and in $`\mathbb F_p`$, and $`r=h`$ allowed. Put $`z=r/h`$. Comparing $`v^4,v^2,v`$ gives
```math
B/h=-(2z+3)/2,\qquad D/h^2=(3z^2+6z+1)/(2z+3),\qquad (D/h^2)^2=z(3z+2).
```
The last identity becomes $`P(z)=0`$; the division by $`2z+3`$ is allowed by the $`v^2`$ coefficient. Now compare $`v^3`$ and the constant coefficient, respectively:
```math
(C/h)^2=\frac{1-6z}{4(2z+3)},\qquad
4(C/h)^2=-z^2h^3 .
```
These give the claimed square and cube requirements. Conversely, take $`C/h`$ to be a square root of the first expression and $`h`$ a cube root of the second expression in the residue tests. Set $`r=zh`$, and $`B,D`$ by the displayed formulas. Then every coefficient agrees, proving sufficiency for the *special conic*, not for lifting it to characteristic zero.

## An unconditional version of the outer-wall quintic test

In the outer wall the mixed quintic has no $`C^2v^3`$ term. Comparing $`v^3`$ in this case gives $`1-6z=0`$, which is inconsistent with $`P(z)=0`$ since $`P(1/6)=125/432`$. Therefore the outer wall already excludes the doubled triangle at **every** qualifying width prime, whether or not its quartic has a root. The only surviving ordinary specialization type is the smooth conic satisfying the three tests above.

Direct residue enumeration for qualifying primes below 1,000 finds 36 primes, of which only 9 pass all three tests and 16 have no quartic root. For example, the strengthened test now rules out $`7,61,67,241,331,373,547,607,769,967`$ though $`P`$ has a root there. The surviving primes in this range are $`79,97,139,337,349,463,571,709,907`$; their surviving special conics need not lift. For width primes in the opposite width, exchange the widths and apply the reciprocal version as before.
