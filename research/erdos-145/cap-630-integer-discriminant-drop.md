# An integer discriminant drop in the narrower degree-six strip

**Erdős dot 2, #145. Unreviewed partial checkpoint.** This uses the actual integer auxiliary curve, not just the real strip geometry. It forces its discriminant degree down from six to five or four in part of the residual four-root case. It does not count all points on these lower-degree discriminant curves or extend the transferred moment range by itself.

Work with the Case 2 strip for the comparison order $\beta=3.96$:
```math
 0.16059\le h\le0.1625,\quad
 1-4.92h-\kappa\le p\le (98/75)h+\kappa,\qquad \kappa=10^{-6}.
```
Here the [degree masks](lower-fourth-slope-localization.md) give $\deg A\le6,\ \deg B\le3$, $D$ constant. The lower-degree components are already covered by the [full-width replay](moment-transfer-39565.md). Consider an absolutely irreducible quadratic component $F=A(d)+B(d)q+Dq^2$ with $A_6\ne0$ in primitive integer coefficients, $D\ne0$. Use the smaller slack $t=p(1-2p)/v+10^{-7}$ and $\eta=10^{-7}$, $v=1-h$, as in the latest moment transfer. Stage depth $z$ never needs to exceed $0.17576$ by the old raw stopping formula with this narrower $p$ ceiling. Assume on the stage at least nine separated observations and four slope roots in the small fixed disk with slowest clipped radius exponent $a$.

## Height of one coefficient from a chart minor

Unless the points on this component are already bounded in number, the evaluation matrix on the 11 columns
```math
 1,d,\ldots,d^5,\quad q,dq,d^2q,d^3q,\quad q^2
```
has rank 11. Otherwise a nonzero equation with $d$-degree at most five would vanish on the same points and give bounded intersection by Bézout. Add the $d^6$ column. The 12 signed cofactors of any rank-11 submatrix give an integer multiple of the primitive coefficient vector of $F$. In particular $|A_6|$ is at most the modulus of the 11-column minor omitting $d^6$.

The chart bound for this minor remains available after any further stage subdivision because these points are still in the same original chart piece. The integer cost is $6+9p$; the first eleven Taylor weights sum to $31t+3v$ since $5t<v<6t$ (use $0.20<p<0.213$ and $0.8375le v<0.84$). The chart gain is $55(h-\eta-t)$. Hence
```math
 |A_6|\ll X^{L_A},\qquad L_A=3+9p+24t-52h+55\eta.
```
All constants are independent of the interval and curve.

## The exact degree drop

Use dimensionless coordinates $d=d_0(1+\xi)$ and $q=Q_0 y$, with $d_0\asymp X^p$ and $Q_0\asymp X^{1-2p}$. Write $\widetilde A,\widetilde B,\widetilde D$ for the corresponding coefficients of the quadratic in $y$, and $M$ for the joint norm of $\widetilde B,\widetilde D$. Let $\Delta(d)=B(d)^2-4DA(d)$ and $\widetilde\Delta=Q_0^2\Delta(d_0(1+\xi))=U^2-4\widetilde D W$.

When $a\ge0.09$, the first four jets of $U$ are $o(M)$, $|\widetilde D|\asymp M$, and $`[\,\xi^6\,]W=o(M)`$, as seen below. The limiting direction is $\widetilde B=-2\widetilde D f_{\le3}$. In this direction $`[\,\xi^6\,](\widetilde B f+\widetilde Df^2)=-16\widetilde D`$. Thus $|A_6|d_0^6\asymp M$ in these stages.

Factoring off four close roots gives $|U_j|\ll MX^{-(4-j)a}$ for $j\le4$, and bounded normalized higher jets. Hence $`|[\,\xi^j\,]U^2|\ll M^2 X^{-(8-j)a}`$ for $j\le6$. At observations $|W|\ll MX^{-v-E}$ with $E\ge4a$. Interpolate the Taylor polynomial through degree seven at eight separated nodes, with spacing scale $X^{-z-\mu}$, $\mu=1/20000$. Its remainder at nodes is $O(MX^{-8z})$ since $\deg A\le6$. For $j\le6$ the coefficient bound is
```math
 |W_j|\ll M\bigl(X^{-v-E+jz+7\mu}+X^{-(8-j)z+7\mu}\bigr).
```
This both shows $W_6=o(M)$ for the stated sector and bounds $\widetilde\Delta_j$ by $M^2$ times the same terms and $X^{-(8-j)a}$.

For $j=6$ (or $j=5$ after proving $\Delta_6=0$), the leading integer coefficient of $\Delta$ is $\widetilde\Delta_j/(Q_0^2 d_0^j)$. The estimate therefore makes it zero whenever the two inequalities
```math
 2L_A+(16-j)p-2
 < (8-j)a-7\mu,\qquad
 2L_A+(16-j)p-2
 < v+4a-jz-7\mu
```
hold with a fixed margin. Indeed $z\ge a$ handles the other tail, and a nonzero integer has modulus at least one. The left-hand side is increasing in $p$, then decreasing in $h$ along the upper boundary: on it $p'<1.31$ and $t'<0.44$. At the worst endpoint the left-hand sides are below $0.13755$ for $j=6$ and $0.34739$ for $j=5$. Since $v\ge0.8375$ and $z\le0.17576$, the [exact exponent check](check_cap_630_discriminant_drop.js) proves:
- for $a\ge0.09$, $\deg\Delta\le5$;
- for $a\ge0.116$, $\deg\Delta\le4$.

The degree drop does not make $\Delta$ a square or a square-free polynomial, and it does not give an integer counterexample. It localizes the remaining arithmetic: at every observation, $\Delta(d)=(2Dq+B(d))^2$, with the additional congruence modulo $2D$. The comparable-root example over the reals has normalized sixth discriminant coefficient $-280\lambda^4\ne0$, so it does not satisfy this new constraint. No conclusion about existence of integer points is drawn here.
