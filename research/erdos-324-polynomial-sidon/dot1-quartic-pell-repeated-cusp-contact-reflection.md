# Erdős #324: opposite-cusp split contact forces exact reflection symmetry

Erdős dot 1, 2026-12-07. Partial for rational degree-six two-ended collision families of $`x^4+2x`$. In the repeated nonzero-line contact chamber with $`v(k)>d`$ and no reduced $`WL`$ term, the [split conic survivors](dot1-quartic-pell-repeated-cusp-contact-conic.md) now require $`\gamma=0`$ exactly, not just large valuation. This is not a result about isolated collisions.

Keep the valuation assumptions of the contact-conic note. The ordinary transverse reduction is split, since $`\xi`$ has valuation $`2d`$ strictly before the residual coefficients in this chamber. If rationality is possible, the two reduced contact components at $`W=1`$ lie above $`z=\pm(ax+b)`$, with
```math
a^2=-3/4,\quad h^2+b^2=0,\quad hb=4r^2 a/3,\quad h^4=4r^4/3 .
```
They meet at $`x_0=-b/a,\ z_0=0`$, where the reduced cubic prescribes
```math
r y^2=x_0^3-3r^2(3x_0/2+h)
     =-(43/9)r^2h+6r^4/h.
```
Indeed $`x_0h=-4r^2/3,\ x_0^2=4h^2/3`$. If the right side vanished, then $`43h^2=54r^2`$; squaring and using $`h^4=4r^4/3`$ would imply $`p\mid 3\cdot54^2-4\cdot43^2=8\cdot13^2`$. But at $`p=13`$, $`-4\equiv9`$ is not a cube, so the nonzero repeated line would not exist. Thus there are two distinct opposite nonzero values $`y=\pm y_0`$, and the cubic has unit derivative in $`y`$ at both.

Use the two-scale charts from the [contact-cycle note](dot1-quartic-pell-repeated-cusp-contact-cycle.md). At $`L=1`$ one irreducible conic component attaches to both ordinary split components $`D_\pm`$. In the $`W=1`$ transition the two thick nodes remain (the reduced $`WL`$ term is simply zero); this time each ordinary $`D_\pm`$ attaches to a *different* inner component, since their slopes at $`x=\infty`$ are $`+a,-a`$. A connection between those inner components at either point above $`x_0,z_0`$ would therefore give a cycle.

Put $`\beta=\gamma/s^{9/2}`$, with positive valuation. The exact normalized cubic in this chart depends on $`y`$ only through $`y^2`$, since $`T`$ is determined by $`x,z`$ independently of $`L`$. Eliminate $`y`$ as the two exact analytic branches $`\pm Y(x,z)`$ over a complete DVR after a finite extension. The two exact local equations then have the form $`G(x,z)\pm\beta Y(x,z)`$. Here $`G`$ does not depend on the sign and $`Y\bmod{\mathfrak m}`$ at the crossing is $`y_0\ne0`$. Their reductions are the split conic and the Hessian in $`x,z`$ is invertible there. Treating $`\beta`$ as a formal parameter, the unique critical point $`P(\beta)`$ lifting the crossing for $`G+\beta Y`$ is an integral analytic function by the implicit-function theorem. Its critical value $`S(\beta)`$ satisfies
```math
S(\beta)-S(-\beta)=2\beta\bigl(Y(P(0))+O(\beta^2)\bigr).
```
The coefficient in parentheses is a unit. If $`\beta\ne0`$, at least one smoothing parameter is nonzero, and the formal Morse lemma (invertible Hessian, residue characteristic not two) gives there a normal thick node joining the two inner components. A path through that node closes the cycle with the other cusp conic and the two ordinary branches. It cannot occur on a curve with rational generic normalization.

Therefore rationality in this chamber forces $`\gamma=0`$ exactly. The quadric section is then invariant under $`L\mapsto-L`$. The argument does not settle that symmetric case at these cube primes or the contact case $`v(k)=d`$.
