# Removing cyclotomic trace mass before the discriminant bound

Let $`p`$ be the trace polynomial of a Salem number $`\lambda`$, put $`h=\log\lambda`$ and write $`b=\lambda+\lambda^{-1}`$. Suppose a finite atomic positive measure $`\nu`$ of total mass $`w`$ has integral power moments, positive mass at every root of $`p`$, and all its other atoms are traces $`\zeta+\zeta^{-1}`$ of roots of unity. Assume the latter set is finite and closed under algebraic conjugation. Let $`K`$ be the monic squarefree integer polynomial on those other atoms, with $`K=1`$ for the empty set. The estimates below do not use a bound on the degree of $`K`$.

For the least positive leading coefficient $`I(p)`$ of a strict integral interlacer, the [prime determinant bound](normal-compatible-descent.md#a-classical-gap-for-a-bounded-norm-salem-mark) gives
```math
 hI(p)>\kappa,\qquad \kappa=\frac{\log 2}{34}.
```
Indeed, choose a prime $`8I(p)<\ell<16I(p)`$ by Bertrand's postulate. The bound is $`h>\log(\ell/(4I(p)))/(2(\ell+1))`$. Its discriminant proof uses only the positive residues of an integral interlacer and their sum.

For Boyd's representation with $`D=(X^2+1)S`$, the [fixed-factor comparison](pisot-association-level-and-the-integral-trace-interlacer.md) gives $`I(p)\le b^2 L_+(S)`$, where $`L_+(S)`$ is the least association level with that factor and a Pisot root exceeding $`\lambda`$. Consequently $`hL_+(S)>\kappa/b^2`$. Below the plastic number $`b^2<5`$, giving an explicit inverse-linear bound for the logarithmic Salem measure in terms of that level.

## An integral projection onto the Salem conjugates

Let $`c`$ be the positive generator of $`(p,K)\cap\mathbb Z`$. Then
```math
 I(p)\le c\,\nu(\{y:p(y)=0\})\le cw,\qquad hc w>\kappa.
```
The resultant belongs to this ideal and is nonzero. Take integral polynomials $`U,V`$ with $`UK+Vp=c`$. Multiplying $`\nu`$ by $`UK`$ kills its other atoms and multiplies its Salem masses by $`c`$. Every power moment remains integral. For any positive measure $`\eta`$ supported on all the roots of $`p`$ with integral moments, form
```math
 A(Z)=p(Z)\sum_{p(t)=0}\frac{\eta(\{t\})}{Z-t}.
```
This is a polynomial. Its expansion at infinity has integral coefficients by the moment property, and its leading coefficient is the total mass. Its positive residues give a strict interlacer. Applying this construction to the projected measure proves the bounds. In particular, when $`|\mathop{\mathrm{Res}}(p,K)|=1`$, the original mass bound suffices regardless of the number and orders of the torsion atoms.

## An order bound for the torsion that a small measure must carry

Choose positive integers $`m_1,\ldots,m_s`$ such that the order of each torsion atom's underlying root of unity divides at least one $`m_j`$. Set $`C_0(Y)=2`$, $`C_1(Y)=Y`$ and $`C_{n+1}=YC_n-C_{n-1}`$. For each nonnegative integer $`r\equiv s\bmod 2`$,
```math
 I(p)\le w\max\left\{
 4^{r+s},\ (b-2)^r\prod_{j=1}^s(2\cosh(m_j h)-2)
 \right\}.
```
Multiply $`\nu`$ by the integral polynomial
```math
 F(Y)=(2-Y)^r\prod_{j=1}^s(2-C_{m_j}(Y)).
```
Each extra atom is a zero. At the compact Salem conjugates all factors are strictly positive because no conjugate of a Salem number is a root of unity. Each factor is at most four there. At $`b`$ every factor before taking powers is negative, so the parity choice gives positive weight. The preceding interlacer construction applied to $`F\nu`$ proves the claim.

In particular, if $`wh\,4^{r+s}\le\kappa`$, then
```math
 h\sum_{j=1}^s m_j>
 \log\frac{\kappa}{wh}+r\log\frac{1}{b-2}.
```
Here $`2\cosh u-2<e^u`$ for $`u>0`$. For example, let $`m`$ be a common multiple of all the torsion orders and suppose $`wh\to0`$ and $`h\to0`$. Take $`s=1`$ and the largest odd $`r`$ with $`4^{r+1}wh\le\kappa`$. Since $`b-2=4\sinh^2(h/2)`$, the result is
```math
 \liminf\frac{mh}{\log(1/h)\log(1/(wh))}\ \ge\ \frac{2}{\log 4}.
```
The same sequence requires $`c>\kappa/(wh)`$. These two necessary conditions concern different features of the torsion contribution. The first depends on the orders and the second on congruences between the two trace factors. Neither gives an upper bound for arbitrary cyclotomic padding.

## Two projections for Lehmer's polynomial

For Lehmer's number the trace polynomial is $`p(y)=y^5+y^4-5y^3-5y^2+4y+3`$. In [a Pisot association](pisot-association-level-and-the-integral-trace-interlacer.md) $`D=X^kA+\epsilon A^*`$, the normalized circle transform is $`H=1-2X^kA/D`$. The seed $`A=X^3-X-1`$ gives $`D=(X-1)S`$ with $`k=8,\epsilon=-1`$, where $`S=X^5p(X+X^{-1})`$. Its positive trace measure, obtained by weighting the trace pushforward of the circle residues by $`1-y/2`$, has resolvent numerator
```math
 B(y)=y^4-4y^2-y+2.
```
In the degree-eleven Boyd representation $`D=(1+X^2)S`$, the transform changes by $`(1-X^2)/(1+X^2)-(1+X)/(1-X)`$. This moves one unit of signed circle mass from $`1`$ to the conjugate pair $`\{i,-i\}`$, equally divided. The positive trace measure therefore gains exactly one atom of mass one at zero. In the conductor calculation $`K(y)=y`$, $`c=p(0)=3`$ and $`E=3-p`$ gives the interlacer $`3B`$. Multiplication by $`y^2`$ instead gives $`2y^4-y^3-7y^2+y+3`$. The [exact polynomial and moment checks](verify_pisot_trace_projections.gp) verify both projections and the rational identity for the change of transform.
