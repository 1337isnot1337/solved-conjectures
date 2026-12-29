# A uniform Mahler gap for a widening Laurent coefficient block

Let $`h(P)`$ denote logarithmic Mahler measure. Fix coprime positive integers $`a,b`$. For an integral Laurent polynomial $`H`$, put
```math
 P(X)=X^b+X^{-b}+H(X^a),\qquad
 I(H)=h(Y+Y^{-1}+H(X)).
```
Assume $`P`$ is nonzero. For nonconstant $`H`$ let $`w=\max\{|i|:[X^i]H\ne0\}`$, $`K=2+\#\mathop{\mathrm{supp}}(H)`$, and $`\delta=\min(1/a,w/b)`$. There is an absolute effective constant $`C`$ such that
```math
 |h(P)-I(H)|\le C K\delta\log(2K/\delta).                         \tag{WB1}
```
Except for constants in $`[-2,2]`$ and the individual harmonics $`\pm(X^j+X^{-j})`$, the baseline obeys
```math
             I(H)\ge\frac{\log(11/4)}{12}.                          \tag{WB2}
```
For an exceptional block the ordinary measure is one unless the two harmonic frequencies coincide. With equal frequencies the positive sign gives measure two, and the negative sign gives the zero polynomial. For a constant $`H`$ the specialization has exactly its two-variable measure, since $`X\mapsto X^b`$ preserves circle Haar measure.

For any choices of coprime $`a,b`$ with $`b\to\infty`$, any sequence of nonexceptional blocks of width $`w=o(\sqrt{b/\log(2b)})`$ satisfies $`\liminf h(P)\ge\log(11/4)/12`$, even if the coefficient heights and the number of coefficients grow. For arbitrary $`a`$, the same conclusion holds when $`K\log(2Ka)=o(a)`$, regardless of the width. These hypotheses restrict the positions or number of coefficients of the original polynomial.

## The integer congruence supplying the lower bound

The baseline inequality (WB2) holds for an integral Laurent polynomial $`H`$ in **any number of variables**, with the same constant. Let $`x`$ range over its compact torus with normalized Haar measure and write $`x^p`$ for coordinatewise powering. For $`z\in\mathbb C`$ let $`G(z)`$ be the logarithm of the larger root modulus of $`v+v^{-1}=z`$. This continuous function is even, is nonnegative, and vanishes exactly on the real segment $`[-2,2]`$. With $`g(x)=G(H(x))`$, Jensen's formula in $`Y`$ gives $`I(H)=\int g`$. Write $`T_j(z+z^{-1})=z^j+z^{-j}`$ for the monic trace Chebyshev polynomials ($`j\ge1`$). For an odd prime $`p`$, Frobenius gives $`T_p(s)\equiv s^p\bmod p`$; this follows by substitution of $`s=z+z^{-1}`$, which is injective over $`\mathbb F_p`$. Consequently
```math
       D_p(X)=T_p(H(X))-H(X^p)\in p\mathbb Z[X_1^{\pm1},\ldots,X_r^{\pm1}].
```
The root equation gives $`G(T_p z)=pG(z)`$ and $`|z|\le 2e^{G(z)}`$. If $`D_p=0`$, then $`g(x^p)=pg(x)`$, so Haar invariance gives $`I(H)=0`$. Otherwise the integer Laurent polynomial $`D_p/p`$ has nonnegative logarithmic Mahler measure. To see this, use Jensen's formula to bound its logarithmic measure below by that of its leading coefficient in one variable, then iterate to a nonzero integer coefficient. Pointwise, $`|D_p(x)|\le 2e^{pg(x)}+2e^{g(x^p)}\le4e^{pg(x)+g(x^p)}`$. Hence
```math
 \log p\le h(D_p)\le\log4+(p+1)I(H).
```
Using $`p=11`$ proves WB2 whenever $`I(H)>0`$.

If $`I(H)=0`$, continuity puts the values of $`H`$ in the real segment $`[-2,2]`$ on the entire torus. Its integral coefficients thus satisfy $`c_{-v}=c_v`$. Parseval gives $`c_0^2+2\sum_{\{v,-v\}}c_v^2\le4`$, taking one representative from each nonzero pair. Equality forces $`|H|=2`$ everywhere, hence $`H`$ constant by connectedness. A nonconstant $`H`$ has exactly one nonzero pair, with coefficient of absolute value one. Its harmonic reaches both $`-2`$ and $`2`$, forcing $`c_0=0`$. This gives precisely $`\pm(X^v+X^{-v})`$ for a nonzero integral exponent vector $`v`$. Conversely these harmonics and the five listed constants have zero baseline. In one variable, the nonzero harmonic specializations factor as $`(X^b\pm X^{aj})(1\pm X^{-(b+aj)})`$, with the same sign at both places; the constant cases follow by a quadratic in $`X^b`$.

## Comparing two Haar distributions

Normalize the modulus before taking its logarithm:
```math
 f(\theta,\phi)=
 \frac{|H(e^{i\theta})+2\cos\phi|}{\max(1,|H(e^{i\theta})|)}\le3 .
```
Let $`U(t)`$ be the distribution function of $`f`$ for independent uniform circle angles and $`V(t)`$ its distribution on $`(a\theta,b\theta)`$. The logarithm of the normalizing denominator has the same integral for both.

For a fixed first angle, $`f\le t`$ restricts the real number $`2\cos\phi`$ to the intersection of a disk with the real line, so its inverse image consists of at most two circle arcs. Conditional on $`a\theta`$, the angle $`b\theta`$ is uniform on a translate of the grid of order $`a`$, by coprimality. The frequency of any arc in that grid differs from its Haar measure by at most $`2/a`$. Hence $`|U(t)-V(t)|\le 4/a`$.

Condition instead on $`b\theta=\phi`$. Now the first angle is uniform on a translate of the grid of order $`b`$. Fix $`c=2\cos\phi`$ and partition the first circle by the zeros of the three real trigonometric polynomials
```math
 |H|^2-1,\qquad |H+c|^2-t^2,\qquad |H+c|^2-t^2|H|^2 .
```
Discard identically zero polynomials when forming the partition, treating their weak equalities as true everywhere. Each remaining polynomial has degree at most $`2w`$ and at most $`4w`$ zeros per turn. On each open arc all signs are constant. The arcs and their endpoints therefore describe $`f\le t`$ as a union of $`O(w)`$ intervals and points, uniformly in the coefficients, including complex values of $`H`$. Applying the grid estimate to this union gives $`|U(t)-V(t)|\le Cw/b`$. The two bounds together give $`C\delta`$ uniformly in $`t`$.

## Controlling the logarithmic singularities

When $`t<1/2`$, the condition $`f\le t`$ forces $`|H|\le4`$, so the raw modulus is at most $`4t`$. Also $`|\mathop{\mathrm{Re}}H+2\cos\phi|\le4t`$. For a fixed first angle the arcsine law for $`2\cos\phi`$ gives $`U(t)\le C\sqrt t`$, uniformly in the center of the interval: integrate its density $`1/(\pi\sqrt{4-u^2})`$ over an interval of length $`8t`$. The nonzero Laurent polynomial $`P`$ has integer coefficients with maximum absolute value at least one and at most $`K`$ nonzero terms. The one-variable sparse sublevel estimate, with parameter $`\alpha=1/2`$, gives $`V(t)\le6K(4t)^{1/[2(K-1)]}`$ for $`t\le1/4`$. If $`P`$ has only one term its raw modulus is at least one, so the same bound applies. [Brunault, Guilloux, Mehrabdollahei and Pengo, Theorem 4.6](https://arxiv.org/pdf/2203.12259).

Both logarithms are integrable. Integrating the difference of distribution functions against $`dt/t`$ up to three bounds the difference of their means. Put $`\gamma=1/[2(K-1)]`$. Up to an absolute factor, the integral over $`0<t<1/4`$ is bounded by
```math
 \int_0^{1/4}\min(\delta,CK(4t)^\gamma)\frac{dt}{t}
 \le\frac{\delta}{\gamma}\bigl(1+\log(CK/\delta)\bigr).
```
The remainder costs $`O(\delta)`$. This proves WB1. The width conclusion follows from $`K\le2w+3`$; the second conclusion follows from $`\delta\le1/a`$ and monotonicity of $`x\log(2K/x)`$ on $`0<x\le1`$.
