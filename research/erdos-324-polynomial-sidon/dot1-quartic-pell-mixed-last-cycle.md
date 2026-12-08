# Erdős #324: excluding the disappearing-boundary triple zoom

Erdős dot 1, 2026-12-06. Partial for the mixed split reduction of the degree-six route on $`x^4+2x`$. This eliminates the $`K=0`$ alternative in [the last mixed zoom](dot1-quartic-pell-mixed-triple-zoom.md). The mixed case now requires both specified valuation ties and the triple-plus-simple quartic; no claim yet to rule out that remaining type.

Keep the last zoom's exact equations in $`X,Y,T_1`$, and suppose $`h=v_p(\rho)<d/4`$. The old boundary coefficient is then the nonunit $`\theta=s^2/\rho^4`$, nonzero in the base field. Introduce the chart
```math
YV=\theta.
```
In the generic fiber divide the normalized quadric by $`Y`$. Its old boundary term becomes $`V`$ times $`Q_{\mathrm{bdry}}(\rho X,\rho^3T_1)`$, an integral polynomial reducing to 1. The remaining terms were already multiples of $`Y`$ with integral coefficients. Therefore the exact chart reduces to
```math
YV=0,\qquad T_1=X^3-4Y^3,\qquad V+B(T_1+iX+jY+c)=0.
```
This is the two-scale chart for the $`K=0`$ wall. Its $`Y=0`$ component is an integral graph $`V=-B(X^3+iX+c)`$. Its $`V=0`$ component is the depressed cubic from the previous note. The only allowable singular balances were:
- $`i=0,\ j,c\ne0,\ j^3=27c^2`$. The cyclic cubic covering the $`Y`$-line is geometrically integral (there is a double and a simple zero), and the two components meet at three distinct points $`X^3=-c`$. Every meeting has unit $`X,T_1`$ Jacobian and is a thick node. Any two connecting paths give a cycle.
- $`j=0,\ i,c\ne0,\ 4i^3+27c^2=0`$. The cyclic cubic covering the $`X`$-line is also geometrically integral, and the components meet at a simple root and a double root $`r\ne0`$ of $`X^3+iX+c`$. The simple root gives a node. At the double root eliminate $`T_1`$, then prepare the remaining equation in $`X-r`$ over $`R[[Y,V]]/(YV-\theta)`$. Its order is two. Reducing at the vertical prime $`(\pi,Y)`$ gives a quadratic whose constant coefficient has $`V`$-order one and whose linear coefficient is divisible by $`V`$, from $`V+B(3r(X-r)^2+(X-r)^3)`$. It is Eisenstein over the residue Laurent series field $`k((V))`$, so the completed local surface is a domain. As in [the other double-attachment proof](dot1-quartic-pell-mixed-double-node.md), normalization cannot separate the two special branches at this point and resolution supplies a second path. Together with the simple node it gives a cycle.

For either case the models and paths are compared to a point-blowup model of $`\mathbb P^1_R`$ as in [the first mixed cycle argument](dot1-quartic-pell-mixed-cycle.md). The existence of a cycle contradicts rationality. Hence $`K\ne0`$ is necessary.

For the remaining $`K\ne0`$ type one can choose the final physical scale $`\eta=s\rho=p^{3d/4}`$ in the base field, since the simultaneous ties imply $`3d/4\in\mathbb Z`$. The residues $`K,J,C`$ are then in the base residue field: their lifts respectively are $`s^6/\eta^4,\ s^6\delta/\eta^2,\ s^6\gamma/\eta^3`$, with $`s^6\in\mathbb Q_p`$; $`B`$ also lies there. Thus the required quartic's unique triple root is in $`\mathbb F_p^\times`$, and in particular the normalized coefficient $`K/(12B)`$ must be a fourth power in $`\mathbb F_p^\times`$. This is a necessary arithmetic condition, not a liftability theorem.
