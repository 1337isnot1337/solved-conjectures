# Erdős #324: three contact nodes lift on the original width surface

Erdős dot 1, 2026-12-06. Partial for degree-six two-ended collision curves of $`x^4+2x`$. The [explicit rational contact reduction](dot1-quartic-pell-repeated-cusp-contact-laurent-examples.md) admits three simultaneous node lifts on the actual width surface. This does not construct a rational curve, a fourth genus drop, or any ordered integral collision.

Take $`p=31`$, $`A=p^2,\ m=A+A^3,\ \varpi^3=A`$. Then $`v(k)=16/3>d=4/3`$, $`s^2/\varpi^2`$ reduces to $`1`$, and one can use $`U=\varpi x,\ L=p y,\ Z=p^2 z`$ in the opposite-cusp chart $`W=1`$. Take $`R^3=4(A-1)`$ with reduction $`r=3`$. With the boundary coefficients $`\lambda,\xi,\delta`$ fixed by $`m`$, choose the free coefficients
```math
B=-2(R+p^2h),\quad \upsilon=p^4 i/\varpi,\quad
\gamma=3p^3,\quad \epsilon=p^4 f.
```
The cubic divided by $`p^2`$ and quadric divided by $`p^4`$ have integral $`\mathbf Q_p`$-coefficients: $`T=R+p^2(z+J_{\rm exact}x+h)`$, where $`J_{\rm exact}=-\lambda\varpi/(2p^2)`$; also $`\xi\varpi^2/p^4`$ and $`\delta/p^2`$ are rational and integral. The special equations are
```math
r y^2=x^3-3r^2(z+(3/2)x+h),\qquad
w+3y=0,\qquad w=z^2+(3/4)x^2+i x+f.
```
The second equation has unit derivative $`3`$ in $`y`$, so locally it can be eliminated formally; up to a fixed unit the reduced local equation is $`F=w^2-3(x^3-3r^2(z+(3/2)x+h))`$.

At $`(h,i,f)=(21,28,10)`$ the following points satisfy $`F=F_x=F_z=0`$ by direct substitution, and are ordinary nodes. Here $`\theta^2=3`$ in $`\mathbf F_{31^2}`$.

| $`x`$ | $`z`$ | $`\det(\mathop{\mathrm{Hess}}F)`$ |
|---|---|---|
|6|5|27|
|$`11+9\theta`$|$`8-\theta`$|$`26+10\theta`$|
|$`11-9\theta`$|$`8+\theta`$|$`26-10\theta`$|

The controls $`(h,i,f)`$ differentiate $`F`$ by the row $`(3Kr^2,2wx,2w)`$, $`K=3`$; dividing by $`2w`$, which is nonzero by $`4zw=-3Kr^2`$, gives $`(-2z,x,1)`$. These three rows are independent: three distinct double points of an irreducible quartic cannot be collinear by Bézout. The Hessian blocks are all invertible.

The exact local equation and its two first derivatives at each of the three moving points now give nine simultaneous equations in six point coordinates and three tuning controls; the Jacobian is block triangular with the control rows and Hessians as invertible blocks. Multivariate Hensel lifting over the unramified quadratic extension gives an actual solution, with $`h,i,f`$ descending to $`\mathbf Z_{31}`$ by uniqueness and conjugation. Thus at least three ordinary nodes of an actual characteristic-zero quadric section specialize to this cusp.

The projective curve is a $`(2,3)`$ complete intersection with arithmetic genus four. This local argument provides no fourth singularity, no proof of geometric irreducibility in characteristic zero, and no global arithmetic conclusion. It rules out a putative obstruction confined to lifting the three nodes in this contact chart.
