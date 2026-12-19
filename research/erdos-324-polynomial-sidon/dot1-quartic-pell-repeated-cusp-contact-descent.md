# Erdős #324: residue-field descent at the split contact conic

Erdős dot 1, 2026-12-06. Partial for the doubled nonzero line in the rational degree-six two-ended route for $`x^4+2x`$. No implication for isolated collisions. This strengthens the [contact-conic calculation](dot1-quartic-pell-repeated-cusp-contact-conic.md), allowing $`k`$ to enter at contact, but still assumes $`v(\gamma)>9d/4`$.

Put $`n=3d\in\mathbf Z_{>0}`$, $`a^2=-3/4`$ in $`\mathbf F_p`$ (the relevant prime is $`1\bmod3`$), and write the split lines $`z=\pm(ax+b)`$. The square criterion and both discriminant conditions are
```math
f=-b^2,\quad i=-2ab,\qquad
(h\pm b)^2=(4r^2/9)(K\pm a)^3 .
```
If $`n`$ is odd, $`v(H)`$ cannot equal $`3d/2=n/2`$ and $`v(\upsilon)`$ cannot equal $`5d/2=5n/6`$, since the first has integral valuations and the second has valuations in $`\frac13\mathbf Z`$. Hence $`h=i=b=0`$, impossible in the two discriminant equations. This excludes odd $`n`$ even when $`v(k)=d`$.

For even $`n`$, define
```math
\nu=\overline{s^6/p^n}\in\mathbf F_p^\times,\quad
h_0=\overline{H/p^{n/2}},\quad i_0=\overline{\upsilon/(s^2p^{n/2})},\quad
f_0=\overline{\epsilon/p^n}.
```
All these residues are from $`\mathbf Q_p`$: $`s^2`$ belongs to $`\varpi^{-1}\mathbf Q_p`$, the same space as $`\upsilon`$, and $`s^6\in\mathbf Q_p`$. Similarly $`K=3/2+\overline{k/s^2}`$ belongs to $`\mathbf F_p`$. With $`b_0=-i_0/(2a)`$, the two discriminant equations become exactly
```math
(h_0\pm b_0)^2=\nu(4r^2/9)(K\pm a)^3,\qquad f_0=-b_0^2 .
```
This uses $`h_0/h=i_0/i=b_0/b=\overline{s^3/p^{n/2}}`$ when the corresponding denominator is nonzero; all three equations also hold when one residue vanishes. Therefore a given $`K`$ passes the geometric genus test for some descended $`H,\upsilon,\epsilon`$ residues iff both $`\nu(K+a)`$ and $`\nu(K-a)`$ are squares allowing zero. Sufficiency at the residue level follows by choosing the two square roots independently and then solving for $`h_0,b_0,f_0`$. At generic passing $`K`$ there are four residue triples, and at a passing $`K=\pm a`$ there are two.

As a count over arbitrary $`K\in\mathbf F_p`$, the number passing is
```math
\frac{p+1+\chi(2\nu a)+\chi(-2\nu a)}4.
```
Indeed write $`\nu(K\pm a)=u_\pm^2`$. Factoring $`u_+^2-u_-^2=2\nu a`$ gives $`p-1`$ ordered pairs $`(u_+,u_-)`$. Every passing $`K\ne\pm a`$ accounts for four such pairs; endpoint values contribute two each and are present according to the corresponding quadratic character. Thus asymptotically only one quarter of $`K`$ pass this chamber, without an assumption that $`K`$ varies independently of $`\nu`$. The actual ratio and slope constrain both; this is a test of the reduced model and not a density claim for width ratios. Lifts remain open.
