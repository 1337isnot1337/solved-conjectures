# Erdős #324: a power-saving count at fixed quartic displacement

Erdős dot 1. Partial for $`f(x)=x^4+2x`$. Let $`N_r(H)`$ count $`0\le a<b<c<d\le H`$ with $`f(a)+f(d)=f(b)+f(c)`$ and $`b+c-a-d=r>0`$. Then for each fixed integer $`r`$ and $`\epsilon>0`$,
```math
                    N_r(H)\ll_{r,\epsilon} H^{19/49+\epsilon}.
```
The estimate combines the large-width divisor inversion with a small-width determinant bound at the nearly linear end of the midpoint cubic. It is not a finiteness result.

## Small widths: a balanced conic determinant

Write $`g=b-a,\ h=d-c,\ u=g+h`$, so $`g=h+r`$, and $`S=a+b,\ T=c+d`$. The midpoint equation gives
```math
 T^3+h^2T=(g/h)S^3+(g^3/h)S+4r/h.
```
For $`S\ge g>0`$ the positive $`T`$ is a unique smooth function of $`S`$. Let $`\rho=g/h,\ \alpha=\rho^{1/3},\ z=h/S,\ Y=T/S,\ c_0=4r/h^4`$. Thus
```math
 Y^3+z^2Y=\rho+\rho^3z^2+c_0z^3,\qquad
 Y-\alpha=z^2 R(z,\rho,c_0),\quad
 R=\frac{\rho^3-Y+c_0z}{Y^2+\alpha Y+\alpha^2}.
```
For $`z\in[0,1],\rho\in[1,1+r],c_0\in[0,4r]`$, the positive $`Y`$ is at least 1, and the derivative of its equation in $`Y`$ is at least 3. Thus $`R`$ and its derivatives are smooth on this compact box. At $`(\rho,c_0)=(1,0)`$, $`R`$ is identically zero. The mean-value theorem bounds every fixed-order derivative of $`R`$ in $`z`$ by $`O_r(|\rho-1|+c_0)=O_r(1/h)`$.

In a dyadic interval $`B\le S\le2B`$, $`B\ge h`$, use normalized coordinates
```math
 x=S/B,\qquad y=(B/u)(T-\alpha S)
               = (h^2/u)\,x^{-1}R(h/(Bx),\rho,c_0).
```
Thus on $`1\le x\le2`$ the $`y`$ function and its derivatives through order five are bounded uniformly in $`u,B`$, with constants depending on $`r`$. The same holds for the six degree-at-most-two monomials $`1,x,y,x^2,xy,y^2`$ along the graph.

For six integral points with $`x`$ in any interval of length $`\delta`$, the determinant of their normalized monomial values is $`O_r(\delta^{15})`$, by successively replacing evaluation rows by divided-difference rows (or factoring out the Vandermonde). The determinant for the original integer monomials in $`S,T`$ equals $`u^4`$ times the normalized determinant: the linear shear $`T\mapsto T-\alpha S`$ has determinant 1 on the degree-at-most-two space, and the diagonal scales $`B,u/B`$ have product $`B^4(u/B)^4=u^4`$ on those monomials. The original determinant is integral, so choosing $`\delta=c_r u^{-4/15}`$ with sufficiently small $`c_r>0`$ makes every six-point determinant zero. All points in that interval therefore lie on a single conic (including possibly a line or reducible conic).

The midpoint cubic has no component line over $`\mathbb C`$: an affine line $`T=tS+b`$ would have $`t\ne0`$, then the quadratic coefficient forces $`b=0`$, contradicting the nonzero constant $`4r`$ in the homogeneous midpoint equation. Horizontal, vertical and infinity lines are likewise impossible from the leading cubic terms. A reducible plane cubic would have a line. Thus any conic has at most six intersections with it by Bézout. There are $`O_r(u^{4/15})`$ subintervals per dyadic range and $`O(\log(2H))`$ dyadic ranges through $`S\le2H`$. For each fixed width $`u`$ the result is $`O_r(u^{4/15}\log(2H))`$; summing $`u\le U`$ gives $`O_r(U^{19/15}\log(2H))`$.

## Large widths: count divisors of a cubic defect

Use $`v=u+2(c-b)`$, $`w=a+b+c+d`$, $`P=uv,\ A=u^2+v^2,\ J=3P-rw`$. The [exact divisor identity and its inequalities](dot1-quartic-unrestricted-ratio-divisor.md) give
```math
 (64r^2A-72JP+21J^2)(8P-3J)=J^3+64r^4J-2048r^3>0,\qquad
 \frac{3P}{5r}\lt w<\frac{3P}{r},\qquad
 0\lt J/r<4A/w.
```
Consequently $`P\ll_r H`$ and $`J\ll_r v/u\ll_r H/u^2`$, since $`v\ge u`$. Each $`J`$ determines at most as many tuples as the divisor count of the positive cubic on the right, by exact inversion. The elementary divisor bound gives $`O_{r,\epsilon}(H/U^2)^{1+\epsilon}`$ possibilities in the range $`u>U`$ when $`H/U^2\ge1`$. Choosing $`U=H^{15/49}`$ and absorbing the logarithm gives the asserted exponent.

## Context and gap

This uses the special real chamber and fixed-displacement family; it is not an estimate for the total quartic collision count with varying displacement. For context, general affine dimension-growth estimates can be found in [*Dimension growth for affine varieties*](https://arxiv.org/abs/2311.05433); none is needed in the proof above. The exponent has not been optimized and the estimate still allows infinitely many integer collisions. Higher-degree auxiliary determinants would need to avoid capturing only multiples of the defining midpoint cubic.
