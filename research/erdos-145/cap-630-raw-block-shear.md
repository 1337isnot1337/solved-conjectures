# Raw integer shears in the short sublevel intervals

**Erdős dot 2, #145. Unreviewed partial checkpoint.** This replaces the discriminant-residue compression of [the first block-level count](cap-630-block-sublevel-count.md) by shearing the original integer cofactor $q$. It applies even to square leading discriminants under the unconditional row, and gives stronger cutoffs under degree conditions. No full moment range follows from this checkpoint alone.

## Setup and short intervals

Keep the primitive absolutely irreducible component
```math
 F(d,q)=A(d)+B(d)q+Dq^2
```
with $D$ constant nonzero, $\deg A=6$, $\deg B\le3$, inside the $(6,3,0)$ cap. Lower $d$-degree or cofactor-linear components are treated by the earlier arguments. Use $v=1-h$, $t=p(1-2p)/v+10^{-7}$, $\eta=10^{-7}$ and $\kappa=10^{-6}$. The bands below are the narrower comparison band at $\beta=3.96$ and the full power-four band with $h\ge0.1602$. The first-stage block of normalized length $X^{-t}$ has its fixed first auxiliary relation and only boundedly many relevant components.

Use a qualifying stage with four roots in the small fixed disk, root exponents $s\ge u\ge w\ge a$, and $E=s+u+w+a$. There are two options.
1. If $E\ge E_0$, all such observations on the initial block component satisfy $|W|\ll M X^{-v-E_0}$. The limiting four-root direction gives $W_8=25\widetilde D+O(\rho_0 M)$, where $\rho_0$ is the radius of the fixed small disk. Also $|\widetilde D|\asymp M$. Hence the eighth derivative is comparable in modulus to $M$ throughout the initial block: the block has normalized length $O(X^{-t})$ and the higher derivatives are uniformly $O(M)$.
2. If also $w-a\ge0.001$, $a\le0.12$, and $E-a\ge G_0$, the separated outer-root identity gives $|W_7|\asymp M X^{-a}$, as in the [four-root contour note](cap-630-four-root-outer-pole.md). The seventh derivative is therefore comparable to its value at a fixed block center throughout the block, since $t>0.12$ for the present cofactor ranges and the eighth derivative is $O(M)$. Denote this block scale by $S_7$. All observations qualifying by this option lie in $|W|\ll S_7 X^{-v-G_0}$; the comparison with $S_7$ is uniform even if the displayed $a$ differs from one stage to the next.

In both options $W$ is rational of bounded degree in the normalized horizontal coordinate, so its appropriate real sublevel set is a union of boundedly many intervals. A divided difference of order eight or seven on equally spaced real points in each interval gives length $O(X^{-r})$, with respectively
```math
 r=(v+E_0)/8,\qquad r=(v+G_0)/7.
```
The cap and derivative comparison permit applying this to the whole subset of qualifying observations on a component, not one interval per stage. Set $A_x=p-r$ for the exponent of the horizontal length in integer $d$. The vertical coordinate still satisfies $q=n/d^2+O(X^{h-2p})$ at every observation.

## Quadratic shear: degree six unconditionally

In each short interval choose an observed integer center $`d_*`$. The polynomial approximation of $n/d^2$ through degree two in $`x=d-d_*`$ has remainder $O(X^{B_q})$, $B_q=1-2p-3r$. Approximate its quadratic coefficient by $c/b$ with $b\le X^\theta$, $|b\alpha_2-c|\ll X^{-\theta}$, where $\theta=\max(0,A_x-B_q/2)$. Rounding the model tangent and intercept after multiplication by $b$ gives a new integer ordinate $Z=bq-P_2(x)$ where $P_2$ is an integer quadratic. The vertical size exponent, including the original strip error, is at most
```math
 J=\max(A_x,B_q,A_x+B_q/2)=\max(p-r,\,1-2p-3r,\,(1-5r)/2).
```
When $\theta=0$ simply take $b=1$. Inverting this shear over the rationals preserves absolute irreducibility. The pure degree-six term is still $b^2 A_6d^6$: other contributions are of degrees at most five. Thus the resulting curve has degree exactly six even when the discriminant is a square-leading polynomial.

## Simultaneous shear: stronger conditional rows

Through degree three the model remainder costs $B_4=1-2p-4r$. Set $J=(5A_x+B_4)/3=1/3+p-3r$, and use denominators in the two-coordinate pigeonhole approximation to $\alpha_2,\alpha_3$: partition the unit square into side lengths $\asymp X^{-(2A_x-J)}$ and $\asymp X^{-(3A_x-J)}$. This gives $b\ll X^{5A_x-2J}$ and integers $c_i$ with $|b\alpha_i-c_i|\ll X^{-(iA_x-J)}$, $i=2,3$. The chosen exponents are nonnegative on the stated bands and $J\ge A_x$. The remainder after multiplication by $b$ costs $B_4+5A_x-2J=J$, and rounding the lower coefficients costs at most $A_x$. Thus $Z=bq-P_3(x)$, with $P_3$ an integer cubic, fits in a square of side $O(X^J)$.

Let $\Delta=B^2-4DA$. The transformed polynomial, after clearing the factor $b^2$, has the form $D Z^2+\mathcal B(d) Z+\mathcal C(d)$ with $\mathcal B^2-4D\mathcal C=b^2\Delta$ and $\deg\mathcal B\le3$. This gives the following degree floors.
- If $\Delta_6$ is not a rational square, then $\mathcal C_6$ cannot vanish, so use degree six.
- If $\Delta_6=0$ but $\Delta_5\ne0$, either $\mathcal C_6\ne0$, or $\mathcal B_3=0$ and $\mathcal C_5\ne0$. Use degree at least five.
- If $\Delta_6\ne0$, then vanishing $\mathcal C_6$ forces $\mathcal B_3\ne0$, giving degree at least four via $d^3Z$. Also, if $\Delta_6=\Delta_5=0$ and $\Delta_4$ is not a rational square, then after $\mathcal C_6=0$ one has $\mathcal B_3=0$, and $\mathcal C_4$ cannot also vanish. Use degree at least four in either case.

These floors avoid assuming that the leading pure term survives an arbitrary cubic shear. The quadratic shear remains available in every other case.

## Block count and exact endpoints

There are $O(X^t)$ initial blocks. On a bounded number of intervals per component the integer-coordinate square and [Pila's uniform count](https://people.maths.ox.ac.uk/pila/alcurves.pdf#page=1) give total exponent $t+J/D_{\rm floor}+o(1)$ for the corresponding degree floor. This uses the fixed first-stage component, as in the previous note. For the unconditional quadratic row use $D_{\rm floor}=6$.

For that unconditional row the term $t+B_q/6$ is decreasing in $p$ when $p\ge0.207$. The low $p$ side is eliminated by the 11-column minor omitting $A_6$, as in the [height argument](cap-630-integer-discriminant-drop.md): its chart saving strictly exceeds its cost at $p=0.2084$ in the narrower band and at $p=0.2070$ in the power-four band. It only improves at still smaller $p$ (every minimizing horizontal Taylor sum is at most $\binom{11}{2}$), and increases with $h$ at fixed $p$. On a component with $A_6\ne0$ any dependent points not subject to this bound already have bounded intersection with a relation of $d$-degree at most five. Thus the remaining unconditional check can use the indicated lower endpoints for $t+B_q/6$, and the upper $p$ boundary for the other two terms of $t+J/6$. The simultaneous rows need only the upper boundary in $p$.

The [exact checker](check_cap_630_raw_block_shear.js) checks the following sufficient thresholds, with either the eighth or the seventh option independently. The seventh option also requires the separation and the upper bound on $a$ above.
```math
\begin{array}{c|cc|cc}
 & \multicolumn{2}{c|}{\beta=3.96,\ h\ge0.16059}
 & \multicolumn{2}{c}{\beta=4,\ h\ge0.1602}
 \\ \text{degree floor / method}&E_0&G_0&E_0&G_0
 \\ 6\text{ simultaneous}&0.364&0.214&0.390&0.237
 \\ 5\text{ simultaneous}&0.405&0.250&0.429&0.271
 \\ 4\text{ simultaneous}&0.447&0.286&0.468&0.305
 \\ 6\text{ unconditional quadratic}&0.465&0.302&0.484&0.319
\end{array}
```
All ranges end at $h=0.1625$ and use their earlier cofactor bounds. At the relevant boundary $t'$ is below $0.44$ on the upper $p$ boundary and below $0.18$ on a fixed $p$ line, while $r'=-1/j$ in the order-$`j`$ option. Differentiating each of the exponent terms (using $p'\le4/3$) makes its $h$-derivative strictly less than one, so the endpoint margins extend forward. The sixteen exact comparisons in the table give a smallest saving above $0.0001234$. Thus these sectors contribute $O(X^{h-c})$ points for fixed $c>0$. Smaller root totals and the lower-degree outcomes of a potentially cancelling cubic shear remain outside some rows.

## Linear quadratic coefficient: degree seven and the five-root split

There is an additional unconditional use of the simultaneous shear on the bottom power-four band $0.15789\le h\le0.1602$, $1-5h-\kappa\le p\le4h/3+\kappa$. Suppose instead $D(d)$ is genuinely linear, as permitted by the $(6,3,1)$ mask, and the component has cofactor degree two. There is no need for $A_6$ to be nonzero. The raw model's cubic coefficient is $`\alpha_3=-4n/d_*^5`$, of size $\asymp X^{1-5p}$. The simultaneous approximation saves $3A_x-J=2p-1/3$ in this coefficient. Since $p<2/9$, this exponent exceeds $5p-1$, so the integer cubic coefficient of $P_3$ cannot be zero. The degree-seven pure term in the sheared polynomial is therefore the leading term of $`D(d)P_3(d-d_*)^2`$; neither $b^2A$ nor $bBP_3$ reaches degree seven. The curve stays absolutely irreducible and now has degree seven.

With four close roots in the bottom band, the jet map using $U_0,\ldots,U_3,W_7,W_8$ has determinant $-400$. With five close roots, the map using $U_0,\ldots,U_4,W_7$ has determinant $160$. These determinants are replayed in the checker. Taking the fixed root disk sufficiently small, the low $U$ jets are small relative to $M$, so at least one of orders seven and eight is bounded away from zero in units of $M$ in the four-root case; order seven alone is bounded away from zero in the five-root case. If a component has a qualifying witness, its nonvanishing derivative stays comparable on the entire first block. In the four-root case either derivative gives interval width at most $O(X^{-(v+E_0)/8})$, since the order-seven estimate only improves it. The corresponding degree-seven budget passes at $E_0=0.365$. In the five-root case the degree-seven budget passes at $G_0=0.215$ for the order-seven estimate, with **total** root exponent $E\ge G_0$ (no subtraction of $a$ is needed since the seventh derivative has size $\asymp M$). The checker verifies these two additional endpoint inequalities.

This in fact covers the remaining **five-close-root branch** of the linear-$`D`$ cap. For $E<0.215$, first suppose the largest clipped exponent $s\le0.096$. On a disk of exponent $R=0.097$ every slope factor is comparable to its value at the center; degree-six interpolation gives a small quadratic correction there using
```math
 7R-2E-6\mu>0,\qquad v-E-6(z-R)-6\mu>0.
```
With $z\le0.186$, $p\le4h/3+\kappa$ and $z\ge h-\mu$, the coefficient-linear analytic determinant saves a fixed power since $2z-p-R>0$. If $s>0.096$ and the next exponent is at most $0.08$, [the one-fast-pole estimate](one-pole-slow-others.md) applies: the remaining exponent sum is less than $0.119$. Otherwise the sum beyond the nearest two is below $0.039$. That is inside the $0.04$ bound of the [uneven](split-uneven-pole-rank.md) and [balanced](balanced-intermediate-poles.md) pair estimates. Neither near pole can be at the stage width in this case since $s+u\ge h-\mu+0.08$ would already exceed $0.215$ (a bounded-factor interpretation changes exponents by $`o(1)`$). Hence the ordinary balanced case suffices. This excludes low-$`E`$ stages by the earlier O(1)-per-stage count and high-$`E`$ stages by the new aggregate block count. Four-root configurations below the sufficient threshold and other unresolved sectors still block a full fourth-moment proof.
