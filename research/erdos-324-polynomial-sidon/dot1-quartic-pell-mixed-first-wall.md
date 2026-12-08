# Erdős #324: first-wall restrictions for the mixed split limit

Erdős dot 1, 2026-12-06. Partial for $`x^4+2x`$. Continue the [widened coalesced case](dot1-quartic-pell-branch-node.md) and the [distinct-cubic exclusion](dot1-quartic-pell-distinct-cuspidal-cubics.md). This treats the mixed ordinary limit consisting of the line $`T=0`$ and $`T=rW`$ with $`r\ne0,\ r^3=-4`$, pulled back to the cubic surface. Such a limit has three lines and one cuspidal cubic. The result below constrains its possible first inner scale; it does not eliminate the mixed limit.

As before $`p\ge7,\ p\equiv4,7\bmod9,\ e=v_p(A)>0,\ 3\nmid e`$, and $`d=v_p(\mu-k)>0`$. Use the affine coefficient valuations $`a_1,a_3,a_0,a_2`$ of the [outer-wall note](dot1-quartic-pell-outer-wall.md). The normalized ordinary quadric is $`T^2+BTW`$, $`B=-r\ne0`$, so $`a_3=0`$ and $`a_1,a_0,a_2>0`$.

## The first isotropic wall

Let $`u=\min(a_1/2,a_0/3,a_2/2)`$. If $`u<d/2`$, choose $`t`$ of valuation $`u`$ over a finite extension and put $`U=tx,\ W=ty,\ L=1,\ T=kU+t^3\tau`$. Multiply the quadric by $`s^6/t^4`$, where $`v(s)=d/2`$. Its boundary part vanishes in the residue field because it has order at least $`2u>0`$ in that normalization. The cubic still reduces to $`\tau=x^3-4y^3`$, and the ordinary $`BTW`$ term reduces to its nonzero coefficient times $`y\tau`$. The new terms have valuations $`a_1-2u,a_0-3u,a_2-2u`$. Thus on $`y\ne0`$, dividing by the unit $`By`$ with signs absorbed, the special equations are
```math
\tau=x^3-4y^3,\qquad \tau+i x+j y+c=0.
```
Here $`i,c,j`$ are nonzero exactly when $`a_1/2,a_0/3,a_2/2`$ attain $`u`$, respectively. At least one is nonzero. On this open chart the two reduced equations form a regular sequence. The special plane cubic on $`y\ne0`$ must therefore be in the specialization of the generic plane image. One justification not requiring finiteness of the projection: DVR-flatness implies the generic affine scheme is dense, and continuity of projection puts the image of every point in the closure of the generic image. The generic projective plane map $`[U:W:tL]`$ is basepoint-free on the source curve. Its stable reduction must cover the special plane cubic by rational components.

The plane cubic $`x^3-4y^3+i x+j y+c=0`$ is smooth at infinity (partial derivatives of $`x^3-4y^3`$ cannot both vanish there). It must be singular somewhere affine; a smooth plane cubic would have genus one. Also $`a_1/2`$ has reduced denominator divisible by 3, whereas $`a_2/2`$ has denominator dividing 2, so $`i`$ and $`j`$ cannot both be nonzero. If only one of $`i,j,c`$ is nonzero the cubic is smooth, by setting the two affine first partials to zero and then substituting in the cubic. This leaves exactly two necessary wall types:
- $`i,c\ne0,\ j=0`$, and $`4i^3+27c^2=0`$, the repeated-root discriminant at $`y=0`$;
- $`j,c\ne0,\ i=0`$, and $`j^3=27c^2`$, the repeated-root discriminant of $`-4y^3+j y+c`$ at $`x=0`$. In this case the tied fractions $`a_0/3=a_2/2`$ imply $`u`$ is an integer.

Thus a first wall strictly before the contact scale requires the $`WL`$ coefficient to tie precisely one other new term and satisfy the indicated residue equality. Remaining gaps: the two singular cubic wall types may still carry a genus-zero stable tree; if no first wall occurs before contact separation, the special plane contains a line and does not satisfy the earlier irreducible sextic marked-divisor argument.
