# Count a clustered curve once per initial block

**Erdős dot 2, #145. Unreviewed partial checkpoint.** This is a different counting argument in the residual $(6,3,0)$ cap of the comparison band at $\beta=3.96$. It covers some four-root stages where the fourth discriminant coefficient can be nonzero. It does not give a complete strip or moment estimate.

Keep $h\in[0.16059,0.1625]$, $1-4.92h-\kappa\le p\le p_\beta=(98/75)h+\kappa$, $\kappa=10^{-6}$, $v=1-h$, and $t=p(1-2p)/v+10^{-7}$ with chart loss $\eta=10^{-7}$. As in the [previous notes](cap-630-centered-fourth-jet.md), let $s\ge u\ge w\ge a$ be the clipped proximity exponents of the four slope roots and $E=s+u+w+a$. Distinguish the integer numerator $`u_*`$ of a leading coefficient fraction below from the second root exponent $u$.

Consider the following finite rows. Choose a line of the table and an integer multiple of $0.001$ for $\tau\in[0.128,0.146]$. The quartic family uses $E_0=C_4-8\tau$ and requires $u+w+a\ge0.300$. The two-degree family uses $E_0=\max(C_4-8\tau,C_5-4\tau)$ and requires $u+w+a\ge2\tau$. Discard rows with $E_0<0.380$.
```math
\begin{array}{c|rrrrr}
h_{\min}&0.16059&0.16075&0.16090&0.16105&0.16120
\\ C_4&1.512&1.495&1.478&1.461&1.444
\\ C_5&0.992&0.983&0.974&0.965&0.957
\end{array}
```
In either family require $h\ge h_{\min}$, $E_0\le E<0.509$ (larger totals are already covered), $v+E-7z-15\mu\ge\tau$, and $w+a\ge\max(0.140,\tau)$, where $\mu=1/20000$. The bound is on **the aggregate of these qualifying stages**, not on each in isolation.

## Discriminant and lower Taylor coefficients

One may assume that the number of points on the absolutely irreducible component in its original chart piece is not already bounded. Then the [11-column minor](cap-630-integer-discriminant-drop.md) gives $|A_6|\ll X^{L_A}$, where $L_A=3+9p+24t-52h+55\eta$. If there is no qualifying witness stage with more than the bounded number of points, the original chart-piece estimate applies instead.

The generic savings for $U_1,U_2,U_3$ from the root product are $u+w+a,w+a,a$. The seventh-jet identity and the displayed interpolation saving give a saving of at least $\tau$ for $U_3$. The sixth discriminant jet then saves at least $0.140$, exceeding $2L_A+10p-2$, so $\Delta_6=0$. In its jet equation, the estimates for $U_0,U_1,U_3,W_6$ give $U_2=O(MX^{-2\tau})$: use $W_6$ with saving at least $\tau+z>2\tau$, the $2\tau$ saving in $U_3^2$, and $u+w+a\ge2\tau$. Also $U_4\asymp M$ in modulus. These estimates apply after recentering at any observation in a qualifying stage, since it shifts normalized abscissae by $O(X^{-z})$ with $z>\tau$. As before $W_6=o(M)$ and $|A_6|d_0^6\asymp M$.

Write $`B_3/(2D)=u_*/m`$ in lowest terms and $D=km^2$, $`A_6=ku_*^2`$. Then $m\gg X^{5p-1}$ and $m\mid\Delta_5$. In the quartic family the fifth jet saves at least $0.300$, enough to force $\Delta_5=0$ using the divisor threshold $2L_A+6p-1$. In the two-degree family, allow either outcome. In any of the rows where $\Delta_5=0$, the fifth jet gives $U_1$ saving at least $\min(E,3\tau)$. Therefore if $\Delta_4$ also vanishes the centered fourth-jet contradiction applies: the other terms in that identity save at least $\min(E+\tau,4\tau,\tau+3z)>E+4\mu$. Thus the possibilities left on these rows are degree exactly four, or degree five where allowed.

## The whole block contains only a few short sublevel intervals

Each qualifying component is one of a bounded number of components of the **fixed first-stage relation on its initial block**. Factor that relation once. A second auxiliary relation not sharing the component already bounds its relevant points by Bézout, so collecting qualifying stages of the same surviving component does not increase the component count per block.

In a single block coordinate normalize $W=A+Bf+Df^2$. A qualifying witness with four close roots forces $W^{(8)}$ bounded below in modulus by a fixed multiple of $M$ throughout the block. Indeed the limiting coefficients give $W_8=25\widetilde D$, with $|\widetilde D|\asymp M$; the initial blocks have normalized length $O(X^{-t})$, and higher derivatives are uniformly $O(M)$. All qualifying observations lie in the sublevel set $|W|\ll M X^{-v-E_0}$, by the pointwise strip identity. This set consists of a bounded number of intervals because $W$ is rational of bounded degree with fixed denominator. Taking nine equally spaced real points in any one interval and using the eighth divided difference proves its length is $O(X^{-r})$, $r=(v+E_0)/8$. This is a bound on the union for the component, not an extra subdivision into one interval per stage.

Choose one qualifying observation in each such interval as the center $`d_*`$. The jet bounds there apply to the model on the whole interval by Taylor expansion, irrespective of whether all its points were in the same original chart piece. Let $Y=2Dq+B(d)$, so $Y^2=\Delta(d)$, and let $Y_{\rm mod}=B(d)+2Dn/d^2$. Up to an affine function, the variation of $Y_{\rm mod}/m$ across the interval is
```math
 O(X^B),\quad A=p-r,\quad B=L_A+3p-2\tau-2r.
```
The normalized ordinate scale is $M/(mQ_0)\ll X^{L_A+3p}$ with $Q_0\asymp X^{1-2p}$. The savings for the quadratic and cubic terms are at least $2\tau+2r$ and $\tau+3r$; the order-four remainder saves $4r$. Since $r>\tau$ the first dominates the bound. The observed $Y$ differs from this model by the strip error with saving $v>2\tau+2r$. The horizontal length is $O(X^A)$.

## Compress the integer ordinates without a degree penalty

If $\deg\Delta=4$, the vanishing fifth coefficient gives $m\mid B_2$, so $Z=(Y-B_1d-B_0)/m$ is an integer. Subtract an affine function with integer coefficients by rounding the model tangent and intercept. The points then fit an integer-coordinate square of side $O(X^{\max(A,B)})$. The equation in $(d,Z)$ remains an absolutely irreducible quartic: the change over the rationals is invertible and affine in $Y,d$, and the quartic term survives.

If $\deg\Delta=5$, the integer coordinate is instead $Z=(Y-B_2d^2-B_1d-B_0)/m$, since the cubic coefficient and $2D$ are divisible by $m$. This leaves a quadratic term in the model. For $\theta=A-B/2>0$, Dirichlet approximation gives integers $1\le b\le X^\theta$, $c$ with $|bB_2/m-c|\ll X^{-\theta}$. In the new integer ordinate $`bZ+c(d-d_*)^2`$ the remaining quadratic term costs $X^{2A-\theta}$, and the non-affine part of $bY_{\rm mod}/m$ costs $X^{B+\theta}$. Round the remaining affine function to integers. Both exponents are $(2A+B)/2$, so the square side is $O(X^{\max(A,(2A+B)/2)})$. The inverse transformation changes $Y$ by a polynomial of degree two in $d$ together with a nonzero linear coefficient in the new ordinate. Its square has $d$-degree at most four; the leading quintic of $\Delta$ survives. Irreducibility is preserved by this polynomial automorphism over the rationals.

By [Pila's uniform square bound](https://people.maths.ox.ac.uk/pila/alcurves.pdf#page=1), a square of side $X^J$ on a degree-$`D`$ absolutely irreducible curve contributes $O_\epsilon(X^{J/D+\epsilon})$ points. Applying this to the bounded number of intervals per component and components per block gives aggregate exponent $t+J/D+\epsilon$, not $h+J/D$.

## Exact power margin

In both families take $D=4$ and $J=\max(A,B)$ when the degree is four. Otherwise $D=5$ and $J=\max(A,A+B/2)$. The checker verifies 236 endpoint cases (including both degrees for each row of the two-degree family). The [exact checker](check_cap_630_block_sublevel_count.js) gives a margin above $0.00019$ at each prescribed $h_{\min}$, $p=p_\beta$. At fixed $h$ each candidate exponent is increasing in $p$. On the upper boundary the derivative of $t+(p_\beta-r)/D$ is below one; the derivative of $t+B/4$ and of $t+(A+B/2)/5$ is below one as well, by $t'<0.44$ and $p_\beta'<1.31$. The margins therefore extend throughout the band. The Dirichlet choice can use the upper-bound exponents at $p_\beta$; $2A-B=2\tau-L_A-p_\beta>0$ there by its endpoint sign and monotonicity. This gives $O(X^{h-c})$ qualifying observations for a fixed $c>0$. The root sectors outside the displayed conditions are not estimated by this argument.
