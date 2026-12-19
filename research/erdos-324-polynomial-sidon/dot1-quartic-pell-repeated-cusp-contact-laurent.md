# Erdős #324: Laurent test for the opposite-cusp $`WL`$ contact quartic

Erdős dot 1, 2026-12-06. Partial for rational degree-six two-ended collision curves of $`x^4+2x`$, not isolated collisions. At the [opposite cusp](dot1-quartic-pell-repeated-cusp-contact-conic.md), allow the $`WL`$ term to tie: $`v(\gamma)=9d/4`$, with all other non-contact terms no earlier than their weights, including $`v(k)\ge d`$. In particular $`4\mid 3d`$. With $`\eta=\overline{\gamma/s^{9/2}}\ne0,\ K=\eta^2/r`$, the reduction now gives the affine quartic
```math
(z^2+3x^2/4+i x+f)^2=K(x^3-3r^2(z+Jx+h)),\qquad J=3/2+\overline{k/s^2}.
```
The two initial equations before $`y`$ is eliminated are regular (the second is linear in $`y`$ with unit coefficient), as in the earlier $`WL`$ calculation. All field assertions below can be interpreted over the geometric residue field; for residue-field enumeration use them over a finite field whenever all displayed coefficients descend.

## Irreducibility
At infinity are precisely the two points $`z/x=\pm a,\ a^2=-3/4`$, both smooth: in the $`x=1`$ chart the derivative in $`W`$ is $`-K`$ there. At each, $`W`$ has order two in the local coordinate $`z/x`$ minus its value; consequently the affine $`x,z`$ have pole order two, and $`w=z^2+3x^2/4+i x+f`$ has pole order three by the displayed identity. If reducible, each component must contain an infinity point, and smoothness and the intersection multiplicities force two degree-two components. On either conic, with its unique infinity over the algebraic closure, write $`x=s^2+C`$ in a normalization coordinate, by shifting/scaling. Then $`w/\sqrt K`$, with sign chosen to be monic, is $`s^3+3Cs/2`$: subtract the formal $`x^{3/2}`$ and use that $`w^2/K-x^3`$ has degree at most two. But this forces $`z=(x^3-w^2/K)/(3r^2)-Jx-h`$ to be even in $`s`$, as is $`x`$. They cannot generate the conic's function field. Thus the quartic is geometrically irreducible.

## Exact coefficient test
If geometrically rational, the normalization has the two smooth infinity points at $`t=\infty,0`$, hence
```math
x=A t^2+B t+C+D/t+E/t^2,\qquad A E\ne0 .
```
At each end independently choose a leading coefficient of $`w`$ squaring to $`K A^3`$ or $`K E^3`$, respectively. Its coefficients down to and including the constant are determined by matching $`\sqrt{K x^3}`$ at that end; the two prescribed constants must agree. At the plus end these coefficients, after dividing by its leading coefficient, are
```math
1,\quad 3B/(2A),\quad 3C/(2A)+3B^2/(8A^2),\quad
3D/(2A)+3BC/(4A^2)-B^3/(16A^3).
```
At the other end exchange $`A,E`$ and $`B,D`$. These conditions leave the Laurent polynomial $`w`$ determined. They ensure that
```math
Z=(x^3-w^2/K)/(3r^2)-Jx
```
has both pole orders at most two. Its leading ratios relative to $`x`$ must be $`a,-a`$ in the chosen order. Now solve the coefficient identities
```math
Z^2+3x^2/4-w + i x - 2h Z + F =0
```
in $`i,h,F`$ (with $`F=h^2+f`$). This last system is linear for each $`x,w`$. Conversely if the coefficient conditions hold, $`z=Z-h`$ gives a nonconstant rational map into the irreducible quartic; its image has genus zero by Lüroth's theorem. Thus the test is exact over the algebraic closure. Over a finite field with $`a`$ and the other coefficients in that field, rationality over the algebraic closure implies that the smooth rational normalization is a projective line over the finite field and both infinity points are rational. Therefore testing Laurent coefficients over that field suffices; one may fix $`A=K`$ and the plus leading coefficient of $`w`$ to $`K^2`$ by scaling $`t`$, since $`w_+^2=K A^3`$.

This is an exact reduction to a small Laurent coefficient system. I have not classified its solutions or established any lifting obstruction from them.
