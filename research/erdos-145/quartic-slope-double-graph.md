# Quartic support and an improved transverse test at width .1775

**Erdős dot 2, 2026-12-06. Research checkpoint for [Erdős #145](https://www.erdosproblems.com/145).** This narrows the next fixed-width obstruction. It does not close the width $.1775$, revise the previous candidate exponent $.17875$, or prove a stronger moment range.

## Support at the proposed width

Use $H=X^{h}$ with $h=.1775$, $v=1-h$, $p$ as the divisor exponent, and the [same chart parameters](fixed-width-17875-mixed-cubic.md) $t=p(1-2p)/v+10^{-7}$ and $\eta=.00005$. The direct band ends at $.2466$, the conic band runs from $.3346$ to $.352$, and the inverse band begins at $.352$. The [exact checker](check_1775_quartic_slope.js) checks 4,400 closed boxes in the join. It verifies the masks $d^5,d^4q,dq^2,q^3$ throughout, while failure of the $d^4$ mask is confined to $[.2466,.2645]$ and failure of the $d^2q$ mask to $[.2466,.2900]$. With the old graded monomial order (break top-degree ties in favor of $q$), multiplication of leading monomials and Bézout leave only the following possible rationally irreducible components of degree four:
```math
Dq^2+B_3(d)q+A_4(d)=0,
\qquad \deg B_3\le3,\quad \deg A_4\le4 .
```
They occur only in the first exceptional band. If $D=0$, use the old resultant count or the polynomial-graph degree-four same-residue argument, since $4(h-\eta)>1-2p$ there. The mixed-cubic band still requires checking additional constants and may require a sharper shear; this note is about the new quartics.

## Repair the analytic radius using five observations

Work on one quartic with $D\ne0$, in a horizontal stage of exponent $z\in[h-\eta,.185]$ and length $O(L)$, $L=X^{-z}$. Suppose six normalized horizontal coordinates in the stage are separated by at least $\ell=X^{-(z+\mu)}$, $\mu=.00005$; otherwise cover the stage by at most five next-scale intervals as in the cubic proof. Any point with vertical derivative above the cut
```math
\lambda(z)=5z-v+.001
```
already gives a uniform bound on the entire stage. Here slope means absolute derivative of the polynomial with its normalized-coordinate coefficients divided by their maximum. A fixed constant factor in the slope cut can be included without changing estimates.

Indeed recenter at that point (not necessarily at one of the separated points), put the normalized model equal to $f=(1+w)^{-2}$, and use $Z=y-1+2w$ and $J=f-1+2w$. The normalized equation is
```math
F(w,Z)=D Z^2+(a+bw+cw^2+ew^3)Z+\sum_{i=0}^4 C_i w^i .
```
Coordinates and coefficients stay bounded under the bounded scaling changes. Let $W(w)=F(w,J(w))$, $U(w)=F_Z(w,J(w))$, and $\alpha=|a|$. The slope hypothesis gives $\alpha\gg X^{-\lambda(z)}$ because model and observed ordinates differ by $O(\delta)$ with $\delta=X^{-v}$. At each selected node $|W(w_i)|\ll\delta(\alpha+L+\delta)$. Compare the degree-four Taylor polynomial of $W$ with these data at five selected nodes; the data error relative to that polynomial adds $O(L^5)$. Lagrange interpolation bounds $W$ on $|w|\ll\alpha$ by
```math
O\big((\delta\alpha+L^5)(\alpha/\ell)^4+\alpha^5\big)=O(\alpha^5).
```
Here $\delta\ell^{-4}=o(1)$ and the checked inequality $z-\lambda(z)>4\mu$ makes $L X^{4\mu}=o(\alpha)$. Thus the small analytic branch of $D E^2+U E+W=0$ is defined on a small disk of radius comparable to $\alpha$, with $E=O(\alpha^4)$ there, by $U\asymp\alpha$ and the convergent quadratic expansion. For $\alpha$ bounded below, take a sufficiently small fixed disk, using $W(0)=O(\delta)$ and bounded coefficients; the same estimate with adjusted constants holds. Every stage point lies on $y=f+E$: the real stage has length $o(\alpha)$ and the other branch is separated from $f$ by $\gg\alpha$, whereas the strip error is $O(\delta)$. This recovers an analytic radius of order $\alpha$, not $\alpha^2$.

Use 30 pure powers and 30 linear-in-$`q`$ columns, integer cost $30+810p$. After translation, expand the last 30 normalized columns $w^j(f+E)$ into series. For distinct chosen degrees $k_j\ge30$ the coefficient exponents cost at most $\lambda(z)\sum_j(k_j-j-4)_+$ by Cauchy. For the minimum degrees $30,\ldots,59$ the worst assignment pairs decreasing $k_j$ with increasing $j$ and has loss 784. Each extra total degree adds at most one to the loss and gives a geometric factor $O(L/\alpha)$ in the summed determinant. The minimum total degree is $\binom{60}{2}=1770$. The exact lower bound for its margin is
```math
1770z-30-810p-784(5z-v+.001)>0.
```
Check the two $z$ endpoints at $p=.2645$; the least margin is $2.061$. All minors vanish, and the relation is independent of the irreducible quartic since it is linear in the ordinate. Hence Bézout gives boundedly many points on any such stage, regardless of singularities of the quartic outside that stage.

## Forced jets in the remaining case

For a stage not bounded in the preceding manner, every slope at a strip point is $O(X^{-\lambda(z)})$. Consequently the residual evaluations are $|W(w_i)|\ll\delta(X^{-\lambda(z)}+\delta)$. Divided differences through order five at the six nodes show that the corresponding Taylor coefficients of $W$ are all $O(X^{-.00075})$: the error is $O(\delta(X^{-\lambda(z)}+\delta)\ell^{-5})$ and comparing the divided differences with jets at the center costs $O(L)$. Thus in particular
```math
-6a+5b-4c+3e-24D=O(X^{-.00075}).
```
A quartic with small slope at every observation does not have four independently degenerate slope coefficients. In fact put $u_2=c+6D$. Then $3e=6a-5b+4u_2+O(X^{-.00075})$. If both $b$ and $u_2$ tend to zero, the lower jets give
```math
C_0,C_1,C_2,C_3=o(1),\qquad C_4=9D+o(1),\qquad |D|\gg1 .
```
Quantitatively, the coefficient norm of
```math
F(w,Z)-D(Z-3w^2)^2
```
is $O(|b|+|u_2|+X^{-.00075})$. Indeed $a=O(X^{-\lambda(z)}+\delta)$, the jets through degree four give $C_2=-3a+O(X^{-.00075})$, $C_3=4a-3b+O(X^{-.00075})$, and $C_4=-5a+4b-3c-9D+O(X^{-.00075})$. The lower bound on the normalized coefficient norm proves the bound away from zero for $D$ whenever the indicated error tends to zero.

At the exact limiting degeneracy the inverse-square residual is $D(J-3w^2)^2=16D w^6+O(w^7)$. But the leading cubic slope term is $-8D w^3$, so the leading degree-six terms in $U^2-4DW$ cancel. In fact the discriminant vanishes identically there because the quartic is a double quadratic graph. Thus using only $W_6$ to certify a generic third-order pole would be wrong. Irreducibility does not exclude proximity to the limiting shape (one may add an arbitrarily small nonzero linear-in-$`w`$ perturbation to the double graph to obtain a polynomial irreducible over $\mathbb C(w)$ in the ordinate).

**Remaining work:** exploit the near-double-graph normal form or localized discriminant, and cover deeper stages $`.185<z<z_*`$ where this transverse schedule is not verified. Neither the quartic point bound nor the fixed-width estimate at $.1775$ is complete. The all-orders conjecture still requires a subpower result.