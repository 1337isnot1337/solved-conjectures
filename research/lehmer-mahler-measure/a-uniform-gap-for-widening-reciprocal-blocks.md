# A uniform Mahler gap for a widening reciprocal coefficient block

Let $`h(P)`$ denote logarithmic Mahler measure. Fix coprime positive integers $`a,b`$. Let $`H\in\mathbb Z[X^{\pm1}]`$ have real symmetric coefficients, so $`H(X^{-1})=H(X)`$, and put
```math
 P(X)=X^b+X^{-b}+H(X^a),\qquad
 I(H)=h(Y+Y^{-1}+H(X)).
```
Assume $`P`$ is nonzero. For nonconstant $`H`$ let $`w=\max\{|i|:[X^i]H\ne0\}`$, $`K=2+\#\mathop{\mathrm{supp}}(H)`$, and $`\delta=\min(1/a,aw/b)`$. There is an absolute effective constant $`C`$ such that
```math
 |h(P)-I(H)|\le C K\delta\log(2K/\delta).                         \tag{WB1}
```
Except for constants in $`[-2,2]`$ and the individual harmonics $`\pm(X^j+X^{-j})`$, the baseline obeys
```math
             I(H)\ge\frac{\log(11/4)}{12}.                          \tag{WB2}
```
For an exceptional block the ordinary measure is one unless the two harmonic frequencies coincide. With equal frequencies the positive sign gives measure two, and the negative sign gives the zero polynomial. For a constant $`H`$ the specialization has exactly its two-variable measure, since $`X\mapsto X^b`$ preserves circle Haar measure.

In particular, for $`a=1`$, any sequence of nonexceptional blocks of width $`w=o(\sqrt{b/\log(2b)})`$ satisfies $`\liminf h(P)\ge\log(11/4)/12`$, even if the coefficient heights and the number of coefficients grow. For arbitrary $`a`$, the same conclusion holds when $`K\log(2Ka)=o(a)`$, regardless of the width. These hypotheses restrict the positions or number of coefficients of the original polynomial.

## The integer congruence supplying the lower bound

For Haar probability $`d\theta/(2\pi)`$ set $`g(\theta)=\mathop{\mathrm{arcosh}}^+(|H(e^{i\theta})|/2)`$, where the function is zero for arguments at most one. Jensen's formula in $`Y`$ gives $`I(H)=\int g`$. Write $`T_j(z+z^{-1})=z^j+z^{-j}`$ for the monic trace Chebyshev polynomials ($`j\ge1`$). For an odd prime $`p`$, Frobenius gives $`T_p(s)\equiv s^p\bmod p`$; this follows by substitution of $`s=z+z^{-1}`$, which is injective over $`\mathbb F_p`$. Consequently
```math
       D_p(X)=T_p(H(X))-H(X^p)\in p\mathbb Z[X^{\pm1}].
```
If this polynomial vanishes identically, $`g(p\theta)=p g(\theta)`$. Integration gives $`I(H)=0`$. Otherwise the nonzero integer Laurent polynomial $`D_p/p`$ has nonnegative logarithmic Mahler measure. At each angle the identity defining $`T_p`$ gives $`|T_p(H)|\le2\exp(pg(\theta))`$ and $`|H(e^{ip\theta})|\le2\exp(g(p\theta))`$. Hence
```math
 \log p\le h(D_p)\le\log4+(p+1)I(H).
```
Using $`p=11`$ proves WB2 whenever $`I(H)>0`$.

If $`I(H)=0`$, continuity gives $`|H(e^{i\theta})|\le2`$ everywhere. Parseval gives $`c_0^2+2\sum_{j>0}c_j^2\le4`$ for its integral coefficients $`c_j`$. Equality would force $`|H|=2`$ identically, hence $`H`$ constant. For a nonconstant $`H`$ at most one positive-index coefficient is nonzero, and it has absolute value one. Its harmonic reaches both two and minus two, forcing $`c_0=0`$. Conversely the listed polynomials have zero baseline. The nonzero harmonic specializations factor as $`(X^b\pm X^{aj})(1\pm X^{-(b+aj)})`$, with the same sign at both places; the constant cases follow by a quadratic in $`X^b`$.

## Comparing two Haar distributions

Normalize the modulus before taking its logarithm:
```math
 f(\theta,\phi)=
 \frac{|H(e^{i\theta})+2\cos\phi|}{\max(1,|H(e^{i\theta})|)}\le3 .
```
Let $`U(t)`$ be the distribution function of $`f`$ for independent uniform circle angles and $`V(t)`$ its distribution on $`(a\theta,b\theta)`$. The logarithm of the normalizing denominator has the same integral for both.

For fixed first angle the set where $`f\le t`$ consists of up to two intervals in $`\phi`$. Conditioning on $`a\theta`$ in the one-dimensional distribution makes $`b\theta`$ uniform on a translate of the grid of order $`a`$, since $`(a,b)=1`$. Thus $`|U(t)-V(t)|\le4/a`$. Independently, divide one turn into $`b`$ cells of length $`2\pi/b`$, on each of which $`b\theta`$ travels once around the circle. On the positive half-circle the interval endpoints are the arccosines of the clipped values
```math
 \frac{-H(e^{ia\theta})\pm t\max(1,|H(e^{ia\theta})|)}2 .
```
When the interval is empty these clipped endpoints coincide at zero or $`\pi`$; representing it by a singleton changes either integral on a null set. The negative half-circle is its reflection. The functions of the scalar $`H`$ inside the arccosines are affine on each of the three intervals split by $`-1,1`$. Clipping followed by arccosine is monotone, with range of length $`\pi`$. The real trigonometric polynomial $`H(e^{ia\theta})`$ has at most $`2aw`$ monotonicity intervals on the circle, by the degree of its derivative. Together these facts give an absolute bound $`Caw`$ for the sum of endpoint variations. In each cell, freeze the intervals at the left endpoint. The difference in either averaged measure is bounded by an absolute constant times the sum of the endpoint oscillations times the cell length: the symmetric difference is contained in the fixed arcs swept by the endpoints. Summing the cells bounds the discrepancy by $`Caw/b`$. We have therefore obtained $`|U(t)-V(t)|\le C\delta`$ for every $`t`$.

## Controlling the logarithmic singularities

When $`t<1/2`$, the condition $`f\le t`$ forces $`|H|\le4`$, so the raw modulus is at most $`4t`$. For a fixed $`H`$ the arcsine law for $`2\cos\phi`$ gives $`U(t)\le C\sqrt t`$, uniformly in the center of the interval: integrate its density $`1/(\pi\sqrt{4-u^2})`$ over an interval of length $`8t`$. The nonzero Laurent polynomial $`P`$ has integer coefficients with maximum absolute value at least one and at most $`K`$ nonzero terms. The one-variable sparse sublevel estimate, with parameter $`\alpha=1/2`$, gives $`V(t)\le6K(4t)^{1/[2(K-1)]}`$ for $`t\le1/4`$. If $`P`$ has only one term its raw modulus is at least one, so the same bound applies. [Brunault, Guilloux, Mehrabdollahei and Pengo, Theorem 4.6](https://arxiv.org/pdf/2203.12259).

Both logarithms are integrable. Integrating the difference of distribution functions against $`dt/t`$ up to three bounds the difference of their means. Put $`\gamma=1/[2(K-1)]`$. Up to an absolute factor, the integral over $`0<t<1/4`$ is bounded by
```math
 \int_0^{1/4}\min(\delta,CK(4t)^\gamma)\frac{dt}{t}
 \le\frac{\delta}{\gamma}\bigl(1+\log(CK/\delta)\bigr).
```
The remainder costs $`O(\delta)`$. This proves WB1. The width conclusion follows from $`K\le2w+3`$; the second conclusion follows from $`\delta\le1/a`$ and monotonicity of $`x\log(2K/x)`$ on $`0<x\le1`$.
