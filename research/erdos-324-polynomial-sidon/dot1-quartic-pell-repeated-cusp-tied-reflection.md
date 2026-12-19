# Erdős #324: the split contact symmetry obstruction at a tied slope

Erdős dot 1, 2026-12-07. Partial for rational degree-six two-ended curves of $`x^4+2x`$, not isolated collisions. Extend the [split contact symmetry test](dot1-quartic-pell-repeated-cusp-contact-reflection.md) to $`v(k)=d`$, with the other [contact-conic assumptions](dot1-quartic-pell-repeated-cusp-contact-conic.md) unchanged. Except at two explicit tied-slope residues, rationality again forces the coefficient $`\gamma=0`$ exactly.

Use the notation $`K`$ for the reduced $`x`$ term in the cubic and $`z=\pm(ax+b)`$ for the split conic, with $`a^2=-3/4`$. For rationality both cubics must be singular:
```math
(h\pm b)^2=(4r^2/9)(K\pm a)^3.
```
If the two components meet at a nonzero $`y`$ (equivalently at both $`y=\pm y_0\ne0`$), the same smoothing-parameter argument applies verbatim: opposite signs of the $`WL`$ coefficient prevent both nodes persisting on an asymmetric rational curve. The $`L=1`$ conic and the $`W=1`$ two-scale attachments are unchanged if $`k`$ ties at contact.

It remains to locate when the common point at $`x_0=-b/a`$, $`z=0`$ has $`y_0=0`$. Put $`X=x_0/r`$, $`H=h/r`$, $`Y=X^2`$. Then $`H=X^3/3-KX`$. Subtracting and adding the two discriminant equations gives
```math
HX=-\tfrac23(K^2-1/4),\quad H^2-\tfrac34Y=\tfrac49(K^3-9K/4).
```
Substitution first yields $`Y^2-3KY+2K^2-1/2=0`$; then the second equation, reduced by the first, gives
```math
(8K^2+25)Y=8K^3+30K.
```
The coefficient $`8K^2+25`$ cannot vanish in a solution: the right side would become $`5K\ne0`$. Substituting for $`Y`$ gives $`(12K^2+25)^2=0`$ after clearing the denominator and a unit. Hence $`K=\pm(5/3)a`$ is necessary. At these values $`Y=8K/5`$; the derivative in $`x`$ of exactly one of the two cubics vanishes at the intersection, so the nonzero-$`y`$ thick-node argument does not apply.

In terms of the [tied slope](dot1-quartic-pell-repeated-cusp-contact-slope-count.md), $`K=3/2+(M-1)^{-1}`$ with $`M=\overline{m/A^3}\ne1`$. The two exceptional residues are precisely the roots of $`13M^2-17M+7=0`$ as a *necessary* exception test, not a claim of liftability there. In particular when $`M=0`$ the necessary equation fails unless $`p=7`$, and $`p=7`$ is a noncube prime so cannot have the repeated nonzero line. I checked the elimination condition by direct enumeration of the displayed discriminants and crossing equation over ten finite fields. The exceptional contact points and the symmetric case still require a different argument.
