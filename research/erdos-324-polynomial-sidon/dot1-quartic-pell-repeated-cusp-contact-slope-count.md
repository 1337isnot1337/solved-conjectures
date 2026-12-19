# Erdős #324: eliminate the twist variable at tied contact

Erdős dot 1, 2026-12-06. Partial for the rational degree-six two-ended collision route for $`x^4+2x`$, with repeated nonzero line, no $`WL`$ term at contact, and $`v(k)=d`$. This replaces the fixed-twist count in the [contact descent](dot1-quartic-pell-repeated-cusp-contact-descent.md) by a count along the actual tied-slope relation.

Here $`v(m-A^3)=3e`$, so $`M=\overline{m/A^3}`$ is defined and $`M\ne1`$. Let $`c=3/2,\ a^2=-3/4`$ over $`\mathbf F_p`$. Then $`K=c+(M-1)^{-1}`$ because $`k/s^2=A^3(1-\mu^3)/(m-A^3)`$. Also $`n=3d=8e`$, and $`\nu(K-c)^3=\overline{A^8/p^{8e}}`$ is a nonzero square. The two descended square tests consequently become the following direct conditions on $`M`$, including their zero values:
```math
L_\pm(M)=1+(c\pm a)(M-1)\quad\text{are both squares in }\mathbf F_p .
```
Indeed $`\chi(\nu)=\chi(K-c)`$, and $`(K-c)(K\pm a)=L_\pm(M)/(M-1)^2`$.

Write $`\chi`$ for the quadratic character. Of the $`p-1`$ possible $`M\ne1`$, exactly $`(p-2+\chi(3))/4`$ pass. The total number of tuples consisting of a passing $`M`$ and the three descended quadric residues is $`p-4-\chi(3)`$. To count, eliminate $`M`$ from $`u^2=L_+(M), v^2=L_-(M)`$:
```math
(c-a)u^2-(c+a)v^2=-2a .
```
This nondegenerate affine conic has $`p-\chi(3)`$ points: its projective closure is smooth and has a rational point $`(u,v)=(1,1)`$, hence $`p+1`$ projective points, of which $`1+\chi((c-a)(c+a))=1+\chi(3)`$ are at infinity. Remove the four pairs for $`M=1`$. At a zero of one $`L_\pm`$, the other's value has character $`\chi(3)`$: choose a primitive cube root $`\omega`$ with $`2a=1+2\omega`$, then $`(a-c)2a=3\omega^2`$ and $`(-a-c)(-2a)=3\omega`$; the other needed denominator factors are squares after using $`(c-a)(c+a)=3`$, or directly $`c-a=1-\omega,\ c+a=1-\omega^2`$. More explicitly, at $`L_+=0`$, $`L_-=2a/(c+a)=(2a(c-a))/3=-\omega^2`$, and at $`L_-=0`$, $`L_+=-2a/(c-a)=-\omega`$. Both have character $`\chi(-1)=\chi(3)`$ since $`-3`$ is a square. Thus $`1+\chi(3)`$ passing slopes supply two pairs each; the others supply four. The pairs biject with descended triples by the previous note after scaling each square root by a nonzero constant specific to $`M`$; the equality also covers slopes with a zero on one side.

I checked both counts by enumeration over ten primes $`1\bmod3`$ up to 229. In the actual repeated nonzero-line problem, the test only applies where $`r^3=-4`$ has a root and the other earlier-wall conditions hold. The residue $`M=0`$ always passes: $`L_\pm(0)=\omega,\omega^2`$ up to exchange, both squares. This is a concrete limitation of the test when the slope is more divisible than $`A^3`$. No lift or exclusion of isolated collisions follows.
