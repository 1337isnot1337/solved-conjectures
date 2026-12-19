# Erdős #324: the exceptional contact is an ordinary triple point

Erdős dot 1, 2026-12-07. Partial for the two exceptional tied-slope residues in the [reflection test](dot1-quartic-pell-repeated-cusp-tied-reflection.md). It concerns only the rational degree-six two-ended route for $`x^4+2x`$.

Suppose $`y=0`$ at the common point, and change the sign of $`a`$ if needed so $`K=5a/3`$. Write $`X=x-x_0`$. Since $`x_0^2=8a r^2/3\ne0`$, the two reduced inner components are respectively
```math
 r y^2=3x_0X^2+X^3,\qquad
 r y^2=6r^2 aX+3x_0X^2+X^3.
```
In the local plane where the cubic is solved for $`z`$ (the derivative in $`z`$ is a unit), the first component has two smooth branches with tangents $`y=\pm\sqrt{3x_0/r}\,X`$; the second is smooth with tangent $`X=0`$. These three distinct lines make an ordinary triple point. The exact normalized quadric in this plane is $`G(X,y^2)+\beta y`$, where $`G`$ is integral analytic and $`\beta=\gamma/s^{9/2}`$: solve the exact cubic for $`z`$, which is even in $`y`$, then substitute in the exact quadric. This is why the earlier comparison at two distinct points $`\pm y_0`$ does not apply.

## An exact formal-factor obstruction

If $`\beta\ne0`$, the smooth $`X=0`$-tangent branch cannot lift to an integral formal graph $`X=\phi(y)`$ reducing to that branch, even after finite extension of the DVR. Its special graph $`\phi_0(y)`$ is even, and the reduction of $`G_X(\phi_0(y),y^2)`$ has order exactly two in $`y`$: along this smooth branch the two transverse factors each contribute order one and the smooth factor's $`X`$-derivative is a unit.

Suppose a graph lift exists. Subtract the equations for $`\phi(y)`$ and $`\phi(-y)`$:
```math
(\phi(y)-\phi(-y))D(y)=-2\beta y,\qquad
D(y)=\frac{G(\phi(y),y^2)-G(\phi(-y),y^2)}{\phi(y)-\phi(-y)}
```
where the quotient denotes the formal divided difference. Its reduction is $`G_X(\phi_0(y),y^2)`$, of order two. Since the valuation of a nonzero integral power series is the minimum coefficient valuation and is multiplicative (the residue power series ring is a domain), $`\phi(y)-\phi(-y)`$ is divisible by $`\beta`$. Dividing by $`\beta`$ and reducing would make a series of order at least two equal to $`-2y`$, impossible.

This excludes a split model in which the smooth third branch lifts as an integral graph over the same $`y`$-disc. It does not by itself say that avoiding a cycle in the generic normalization forces such a graph: the relation to the normalized two-scale model, with possible extra vertical components specializing to the ordinary triple point, is the outstanding local step.
