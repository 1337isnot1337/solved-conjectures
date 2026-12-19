# Erdős #324: joint $`WL`$ and $`k`$ opposite-cusp wall

Erdős dot 1, 2026-12-06. This is a partial reduction for rational degree-six two-ended curves of $`x^4+2x`$, not isolated collisions. In the repeated nonzero-line case, suppose $`u=v(k)/2=2v(\gamma)/9<d/2`$, with the other coefficients not earlier than their weights. Take $`t=\varpi^4`$ as in the [$`k`$-wall note](dot1-quartic-pell-repeated-cusp-k-wall.md). With $`c=\overline{\gamma/t^{9/2}}\ne0`$ and the other residues as before, put $`K=c^2/r`$. The model from the [earlier $`WL`$ wall](dot1-quartic-pell-repeated-cusp-gamma-wall.md) now has the extra $`x`$ term:
```math
(z^2+i x+f)^2=K(x^3-3r^2(x+z+h)).
```
The same flatness and unique smooth infinity apply. This quartic is geometrically rational **exactly if**
```math
h\ne0,\qquad i=-4h/3,\qquad f=-4r^2/9-4h^2/3,\qquad
c^2=-64h^3/(81r).
```
In particular all the residual perturbations must enter simultaneously, except that $`f`$ may vanish if its stated expression does.

## Calculation
With a polynomial normalization parameter $`s`$ (if geometrically rational), put $`x=s^4+A s^2+B s+C`$, and let $`w=(z^2+i x+f)/\sqrt K`$ be monic of degree six. The difference $`w^2-x^3`$ has degree four, so $`w`$ is the polynomial part of $`x^{3/2}`$ and the coefficient of $`s^{-1}`$ vanishes. This gives $`B(4C-A^2)=0`$. If $`B=0`$, $`x`$ and $`w`$ are even, so the displayed curve equation forces $`z`$ even, contradicting its degree three. Thus $`B\ne0,\ C=A^2/4`$. Put $`D=s^2+A/2`$. Then
```math
x=D^2+B s,\qquad w=D^3+(3/2)BsD+(3/8)B^2.
```
The $`s^4`$ coefficient of $`w^2-x^3`$ is $`3AB^2/8`$, hence $`AB^2=-8r^2`$. Write $`z=b(s^3+P s+Q)`$ with $`b^2=\sqrt K`$ (the $`s^5`$ coefficient forces no $`s^2`$ term). In $`z^2+i x+f=b^2w`$, with $`j=i/b^2`$, matching the coefficients of $`s^4,s^3,s^2,s`$ gives
```math
2P+j=3A/2,\quad Q=3B/4,\quad P^2+jA=3A^2/4,\quad
3P/2+j=3A/4 .
```
Thus $`P=3A/2,\ j=-3A/2`$. The full difference is
```math
w^2-x^3=(3AB^2/8)D^2+B^3(s^3/8+9As/16)+9B^4/64 .
```
Matching $`s^3`$ and the constant yields $`b=B/(3A)`$, $`h=B^2/(8A)=-r^2/A^2`$; the $`s`$ term then agrees. Matching $`f`$ in $`z^2+i x+f=b^2w`$ gives $`f=b^2(A^3/2-3B^2/16)`$. These imply the stated four equations. Conversely, pick $`A^2=-r^2/h,\ B^2=-8r^2/A`$ over the algebraic closure, and use the displayed polynomials with $`b=B/(3A)`$. The identities hold, so this gives a dominant rational parametrization. It is birational since the extension degree divides both polynomial degrees four and three.

Over $`\mathbf F_p`$, $`r\ne0`$, the relation for $`c^2`$ allows $`(p-1)/2`$ choices of $`h`$, each with two choices of $`c`$. Thus exactly $`p-1`$ tuples $`(c,i,f,h)`$ pass the geometric test, with no conclusion on lifts.
