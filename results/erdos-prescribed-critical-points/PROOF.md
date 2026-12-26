# Erdős’s question on prescribed critical points

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The sharp radius

P. Erdős asks in *Problems and results on polynomials and interpolation*, §I.5(a), p. 491 (1983), <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=7>, whether any $`n`$ points of the closed unit disk can be critical points of a polynomial of degree $`n+1`$ whose roots all have modulus at most $`\sqrt3`$.

**Theorem.** Let $`n\ge1`$ and let $`x_1,\ldots,x_n\in\mathbb C`$ satisfy $`|x_j|\le1`$. There exists a polynomial $`P`$ such that

```math
P'(z)=Q(z):=\prod_{j=1}^n(z-x_j),
\qquad P(z)=0\ \Longrightarrow\ |z|\le\sqrt3.
```

One can make the last inequality strict unless the list consists of two antipodal points of the unit circle. For such a pair every admissible cubic has a root of modulus at least $`\sqrt3`$.

The derivative fixes the degree at $`N=n+1`$ and the leading coefficient at $`1/N`$. Multiplying by $`N`$ gives a monic polynomial with the same roots. When the inputs are distinct, any polynomial of the requested degree satisfying the critical point conditions has derivative proportional to $`Q`$. When an input occurs $`k`$ times, our prescription gives a zero of order exactly $`k`$ in the derivative. The printed conditions require only vanishing at each listed point.

Fix a primitive $`F`$ of $`Q`$. We must choose one constant $`C`$ so that all the zeros of $`F-C`$ lie in the required disk. Taking $`C=F(0)`$ can fail. For instance, if $`Q(z)=(z-1)^3`$, the primitive vanishing at 0 also vanishes at 2.

For this fixed choice the sharp bound follows from P. B. Borwein, W. Chen and K. Dilcher, *Zeros of iterated integrals of polynomials*, Corollary 1(a), p. 69, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3A3A64E1F67DC8B769A944F55135D236/S0008414X00046204a.pdf/zeros_of_iterated_integrals_of_polynomials.pdf#page=5>. It gives $`\sqrt3`$ for cubics and exceeds $`\sqrt3`$ for every $`n\ge3`$. We give the small cases explicitly to identify when the radius is forced.

### Quadratics and cubics

For $`n=1`$ take $`P(z)=(z-x_1)^2/2`$. For $`n=2`$ put $`b=(x_1+x_2)/2`$ and $`d=(x_1-x_2)/2`$. Then

```math
P(z)=\frac{(z-b)^3}{3}-d^2(z-b)
```

has derivative $`(z-b)^2-d^2=Q(z)`$ and roots $`b,b+\sqrt3\,d,b-\sqrt3\,d`$. In the last two expressions the coefficients of $`x_1,x_2`$ are $`(1+\sqrt3)/2`$ and $`(1-\sqrt3)/2`$ in either order. Their absolute values sum to $`\sqrt3`$. Equality in the triangle bound requires both inputs to have modulus 1 and opposite arguments.

Conversely, rotate an antipodal pair to $`1,-1`$. After making the cubic monic we obtain $`z^3-3z+c`$, where $`c`$ may be complex. Its three roots $`w_j=s_j+it_j`$, counted with multiplicity, satisfy $`\sum w_j=0`$ and $`\sum w_j^2=6`$ by Viète’s formulas. Thus

```math
\sum s_j=0,\qquad \sum s_j^2=6+\sum t_j^2\ge6.
```

If $`|w_j|\le R`$ for all three roots, the positive and negative real parts have the same total magnitude $`T`$. One sign occurs at most once, so $`T\le R`$. On either side the sum of squares is at most $`T^2`$. Hence $`6\le2R^2`$. This proves sharpness even under the pointwise conditions in the question.

## 2. Choosing a single constant

For $`n\ge3`$ we will compare $`F(z)-C`$ with $`F(z)-F(r^2z)`$ on $`|z|=R`$, where $`R>1`$ and $`r=1/R`$. The points $`r^2z`$ run over the inner circle $`|a|=r`$. Each point $`a`$ will impose a disk constraint on $`C`$ centered at $`F(a)`$. The following lemma gives a common point of all these disks.

**Lemma.** Suppose $`|u_i|=1`$, $`f_i\in\mathbb C`$, $`d_i>0`$ and

```math
|f_i-f_j|\le \frac{d_i+d_j}{2}|u_i-u_j|
\qquad\text{for all }i,j. \tag{1}
```

There is a $`C\in\mathbb C`$ with $`|C-f_i|\le d_i`$ for every $`i`$.

**Proof.** For a nonempty finite family minimize $`\max_i |C-f_i|/d_i`$ over $`C`$. A minimum $`T`$ exists by continuity and growth at infinity. Suppose $`T>1`$. For indices attaining the maximum put $`v_i=(f_i-C)/(Td_i)`$. These are unit vectors. Their convex hull contains 0. Otherwise strict separation gives a direction having positive scalar product with each $`v_i`$. A sufficiently small move of $`C`$ in that direction decreases every active distance, and the remaining finitely many ratios stay below $`T`$.

Take nonnegative weights $`\lambda_i`$ on the active indices with $`\sum\lambda_i=1`$ and $`\sum\lambda_i v_i=0`$. For two such indices,

```math
|d_i v_i-d_j v_j|^2
=\frac{(d_i+d_j)^2}{4}|v_i-v_j|^2
 +\frac{(d_i-d_j)^2}{4}|v_i+v_j|^2.
```

Since $`|f_i-f_j|=T|d_iv_i-d_jv_j|`$, (1) gives $`T|v_i-v_j|\le |u_i-u_j|`$. Squaring and summing over ordered pairs with weights $`\lambda_i\lambda_j`$ yields

```math
2T^2=T^2\sum_{i,j}\lambda_i\lambda_j|v_i-v_j|^2
\le 2-2\left|\sum_i\lambda_i u_i\right|^2\le2,
```

a contradiction. For an infinite family, intersect every closed disk with one fixed member of the family. The resulting compact sets have the finite intersection property by the finite case, so their intersection is nonempty. This proves the lemma.

## 3. Chords of the inner circle

For $`|a|=r`$ put

```math
H(a)=\prod_{j=1}^n |1-\overline{x_j}a|,
\qquad
M_n=\int_0^1\left(\frac{1-r^2s^2}{1-r^2}\right)^{\lfloor n/2\rfloor}\,ds.
```

We claim that whenever $`|a|=|b|=r`$,

```math
|F(a)-F(b)|\le \frac{|a-b|}{2}\big(H(a)+H(b)\big)M_n. \tag{2}
```

Write $`A_j=|1-\overline{x_j}a|`$ and $`B_j=|1-\overline{x_j}b|`$. Both lie in $`[1-r,1+r]`$. We have $`A_j\ge |a-x_j|`$ since

```math
A_j^2-|a-x_j|^2=(1-|x_j|^2)(1-r^2)\ge0,
```

and likewise $`B_j\ge |b-x_j|`$. Integrating along the segment from $`a`$ to $`b`$ and applying the triangle inequality to each factor of $`Q`$ gives

```math
|F(a)-F(b)|\le \frac{|a-b|}{2}\big(H(a)+H(b)\big)L(a,b),
\qquad
L(a,b)=\frac{2\int_0^1\prod_j((1-t)A_j+tB_j)\,dt}
                  {\prod_j A_j+\prod_j B_j}.
```

Scaling each pair $`(A_j,B_j)`$ by a positive number leaves $`L`$ unchanged. As a function of any one ratio $`A_j/B_j`$ with the others fixed, $`L`$ is a quotient of affine functions with positive denominator. Its derivative has constant sign or vanishes identically. Thus its maximum over the box of ratios

```math
\frac{1-r}{1+r}\le \frac{A_j}{B_j}\le\frac{1+r}{1-r}
```

occurs at a vertex. Enlarging to this box is harmless even if some vertices do not come from the given chord.

At a vertex take every pair to be $`(1+r,1-r)`$ or its reverse. Match opposite types as often as possible, giving $`k`$ pairs of opposite types and $`\ell=n-2k`$ entries of one type left over. Substituting $`s=1-2t`$ and combining the terms at $`s`$ and $`-s`$ gives

```math
L=\int_0^1
 \left(\frac{1-r^2s^2}{1-r^2}\right)^k
 \frac{(1+rs)^\ell+(1-rs)^\ell}{(1+r)^\ell+(1-r)^\ell}\,ds.
```

The numerator in the fraction has only even powers of $`s`$ with nonnegative coefficients. The fraction is therefore at most 1. The base of the first power is at least 1 and $`k\le\lfloor n/2\rfloor`$. This proves $`L(a,b)\le M_n`$ and hence (2).

Apply the lemma with $`u_a=a/r`$, $`f_a=F(a)`$ and $`d_a=rM_n H(a)>0`$. Equation (2) is exactly (1), so a single $`C`$ satisfies

```math
|F(a)-C|\le rM_n H(a)\qquad (|a|=r). \tag{3}
```

## 4. A polynomial with no zeros in the closed exterior

For $`|z|\ge R`$ put $`a=r^2z`$ and $`w_j=(a-x_j)/(z-x_j)`$. Since $`R>1`$, the denominators are nonzero. Also $`|w_j|\le r`$ by

```math
r^2|z-x_j|^2-|r^2z-x_j|^2=(1-r^2)(r^2|z|^2-|x_j|^2)\ge0.
```

Integration from $`a`$ to $`z`$ gives the polynomial difference

```math
G(z)=F(z)-F(r^2z)=\frac{(1-r^2)zQ(z)}{N}S(z),
\qquad
S(z)=N\int_0^1\prod_j\big(t+(1-t)w_j\big)\,dt. \tag{4}
```

As a polynomial in the $`w_j`$ the normalized integral is symmetric and affine in each variable. Its diagonal value at $`w`$ is

```math
N\int_0^1(t+(1-t)w)^n\,dt=\frac{1-w^N}{1-w}
\qquad (|w|\le r).
```

By the Grace–Walsh–Szegő coincidence theorem its value at the given arguments equals this diagonal value for some $`|w|\le r`$. See D. G. Wagner, *Multivariate stable polynomials: theory and applications*, §4, Theorem 4.1, p. 11 of <https://www.math.uwaterloo.ca/~dgwagner/ceb_wagner.pdf#page=11>. The closed disk is a convex circular region.

Here is a proof of the disk case. Subtract the value at the given arguments from the polynomial. Suppose the resulting diagonal has no zero in $`|t|\le r`$. Fix the arguments at their given values one at a time. With $`p\ge1`$ free variables and current diagonal $`g`$, fixing the next variable at $`w`$ changes the diagonal to

```math
g(t)+(w-t)g'(t)/p.
```

Indeed the $`p`$ partial derivatives agree on the diagonal and sum to $`g'(t)`$. If this expression vanished at $`|t|\le r`$ while $`g`$ was zero-free there, then $`t\ne w`$ and

```math
\frac1{t-w}=\frac{g'(t)}{p\,g(t)}
 =\frac1p\sum_{g(\alpha)=0}\frac1{t-\alpha}.
```

Count roots with multiplicity and pad the sum with zeros to give $`p`$ terms, since $`\deg g\le p`$. The real function $`\Phi(h)=|th-1|^2-r^2|h|^2`$ is concave in the plane because $`|t|\le r`$. We have $`\Phi(0)=1`$ and

```math
\Phi\left(\frac1{t-\alpha}\right)
=\frac{|\alpha|^2-r^2}{|t-\alpha|^2}>0.
```

By concavity, the average in the logarithmic derivative identity must have positive $`\Phi`$, whereas $`\Phi(1/(t-w))\le0`$. Thus each substitution preserves nonvanishing, contradicting the zero obtained after the last substitution. This proves coincidence.

It follows that

```math
|S(z)|\ge \frac{1-r^N}{1+r}>0 \qquad (|z|\ge R). \tag{5}
```

By (4), $`G`$ has no zero anywhere in this closed exterior. On the boundary $`|z|=R`$ we also have $`a=r^2z=1/\bar z`$, so $`|Q(z)|=R^n H(a)`$ and

```math
|G(z)|=D H(a)|S(z)|,\qquad D=\frac{(R-r)R^n}{N}. \tag{6}
```

## 5. Counting the zeros

Take $`R=\sqrt3`$. By (5) and (6), on $`|z|=R`$,

```math
|G(z)|\ge rH(a) B_n,\qquad
B_n=\frac{D}{r}\frac{1-r^N}{1+r}
    =\frac{(R-1)(R^{n+1}-1)}{n+1}.
```

The base in the integral for $`M_n`$ is $`(3-s^2)/2`$. Direct integration gives

```math
M_3=\frac43,\qquad B_3-M_3=2\sqrt3-\frac{10}3>0,
\qquad
M_4=\frac95,\qquad B_4-M_4=\frac{19-10\sqrt3}{5}>0.
```

For $`n\ge3`$,

```math
\frac{M_{n+2}}{M_n}\le\frac32,\qquad
\frac{B_{n+2}}{B_n}
=\frac{n+1}{n+3}\frac{3R^{n+1}-1}{R^{n+1}-1}
>3\frac{n+1}{n+3}\ge2.
```

Induction for each parity gives $`M_n\lt B_n`$. Since $`H(a)>0`$, (3) now yields

```math
|F(r^2z)-C|\lt |G(z)|\qquad (|z|=R).
```

The leading coefficient of $`G`$ is $`(1-r^{2N})/N\ne0`$. Its degree is $`N`$, and all $`N`$ zeros, counted with multiplicity, lie in $`|z|\lt R`$ by (4) and (5). Rouché’s theorem gives the same count for $`G(z)+F(r^2z)-C=F(z)-C`$. This polynomial has degree $`N`$, so these are all its roots. Together with §1 this proves the theorem.

## Appendix. The optimal radius as the degree grows

Sections 1–5 give the full answer to I.5(a). Here we ask how much the radius can be reduced when the degree is large.

### A.1. Which degree is fixed

For a list $`x=(x_1,\ldots,x_n)`$ in the closed unit disk let

```math
\rho(x)=\min_{C\in\mathbb C}\ \max_{F(\xi)=C}|\xi|,
\qquad R_n=\sup_x\rho(x),
\qquad F'(z)=\prod_{j=1}^n(z-x_j).
```

The index $`n`$ is the degree of the derivative. The polynomial whose roots we bound has degree $`N=n+1`$. The choice of initial primitive is immaterial. The largest root modulus is continuous in $`C`$ by continuity of the roots as a multiset. It tends to infinity with $`|C|`$ since the product of the root moduli is $`N|F(0)-C|`$. Thus the minimum exists.

Restricting the supremum to distinct lists gives the same $`R_n`$. Approximate any list by distinct lists in the closed unit disk. If a radius works for all distinct lists, choose corresponding primitives with leading coefficient $`1/N`$. Along a subsequence their $`N`$ roots converge coordinatewise in the closed disk of that radius. Forming the limiting product and differentiating shows that the limit realizes the prescribed multiset. This also gives the same worst radius if one asks only for the pointwise conditions in I.5(a), since for distinct lists the degree forces the derivative up to scaling.

**Degree estimate.** Write $`n=2m+\varepsilon`$, $`\varepsilon\in\{0,1\}`$. With natural logarithms,

```math
R_n^2=2+\frac{\log n+\log\pi-\varepsilon\log 2+o(1)}{n}
\qquad (n\to\infty). \tag{7}
```

Fix $`c>0`$ and for each $`n\ge2`$ define $`R>1`$ by

```math
\delta=R^2-1,\qquad \delta^m=c\,2^{-\varepsilon/2}\sqrt{\pi n},
\qquad r=1/R. \tag{8}
```

Then $`R\to\sqrt2`$. We will prove $`R_n\le R`$ for fixed $`c>1`$ and $`R_n\ge R`$ for fixed $`0\lt c\lt1`$, in each case for all sufficiently large $`n`$.

### A.2. A chord estimate near equality

Use $`H,M_n,L`$ from §3 and $`S,D`$ from (4) and (6) at the radius (8). In particular (5) bounds $`|S|`$ away from zero uniformly on $`|z|\ge R`$ for large $`n`$. We have

```math
M_n=(1+o(1))(1-r^2)^{-m}\frac{\sqrt\pi}{2r\sqrt m},
\qquad
\frac{rM_n}{D}
=(1+o(1))\frac{\sqrt{\pi n}}{R^\varepsilon\delta^{m+1}}
\longrightarrow\frac1c. \tag{9}
```

For the first estimate set $`y=r\sqrt m\,s`$. On $`0\le y\le r\sqrt m`$ the rescaled integrand $`(1-y^2/m)^m`$ is bounded by $`\exp(-y^2)`$ and converges to it at every fixed $`y`$. The second estimate uses $`R-r=\delta/R`$, $`(1-r^2)^mR^n=R^\varepsilon\delta^m`$, $`2m/n\to1`$ and $`R\to\sqrt2`$.

When $`L`$ is large, the bound (5) alone loses a constant factor. Along any sequence of lists and inner-circle pairs $`a,b`$ for which $`L(a,b)/M_n`$ stays bounded below by a positive constant, we claim

```math
S(a/r^2)\to1,\qquad S(b/r^2)\to1. \tag{10}
```

To see what a large $`L`$ requires of the inputs, put

```math
v_j=\tfrac12\log(A_j/B_j),\qquad V=\sum_j v_j,
\qquad h=\tanh^{-1}r=\tfrac12\log\frac{1+r}{1-r}.
```

Then $`|v_j|\le h`$. Divide each pair by $`\sqrt{A_jB_j}`$ and put $`s=1-2t`$ to get

```math
L(a,b)=\frac1{2\cosh V}
\int_{-1}^1\prod_j(\cosh v_j+s\sinh v_j)\,ds.
```

For $`|s|\le1`$ the function $`f_s(v)=\log(\cosh v+s\sinh v)`$ is convex, since

```math
f_s''(v)=\frac{1-s^2}{(\cosh v+s\sinh v)^2}.
```

The secant line through its values at $`\pm h`$ gives

```math
f_s(v)\le \log\cosh h+\tfrac12\log(1-r^2s^2)
         +\frac vh\tanh^{-1}(rs)\qquad (|v|\le h).
```

For $`|s|\le1/2`$ we may subtract $`\eta(h^2-v^2)`$ from the right for a fixed $`\eta>0`$. Indeed $`h`$ stays in a compact subinterval of $`(0,\infty)`$, so the second derivative there is bounded below by some $`2\eta>0`$. Apply the secant bound to $`f_s(v)-\eta v^2`$. Also $`|\tanh^{-1}(rs)|/h\le1`$ everywhere in the integral and this ratio is at most $`1-\eta'`$ for $`|s|\le1/2`$ with a fixed $`\eta'>0`$.

Sum over $`j`$ and use $`2\cosh V\ge\exp(|V|)`$. For $`|s|>1/2`$ the factor $`(1-r^2s^2)^{n/2}`$ is exponentially small. For $`|s|\le1/2`$ its integral is $`O(n^{-1/2})`$ by comparison with $`\exp(-nr^2s^2/2)`$. Hence for some $`\kappa>0`$,

```math
L(a,b)\le O\big((\cosh h)^n e^{-\kappa n}\big)
 +O\left(\frac{(\cosh h)^n}{\sqrt n}\right)
 \exp\left(-\eta\sum_j(h^2-v_j^2)-\eta'|V|\right).
```

By (9) and $`\cosh h=(1-r^2)^{-1/2}`$, the quantity $`(\cosh h)^n/\sqrt n`$ is comparable to $`M_n`$. Our lower bound on $`L/M_n`$ forces

```math
\sum_j(h-|v_j|)=O(1),\qquad |V|=O(1).
```

Give each $`v_j`$ its sign $`\sigma_j\in\{-1,1\}`$, breaking ties arbitrarily. Since $`\sum_j |v_j-\sigma_j h|=O(1)`$, we have $`h\sum_j\sigma_j=V+O(1)`$. Thus each sign occurs $`n/2+O(1)`$ times. For every fixed tolerance only $`O(1)`$ terms differ from their signed endpoints by more than that tolerance.

When $`v_j`$ approaches $`h`$, $`A_j`$ must approach $`1+r`$ and $`B_j`$ must approach $`1-r`$, since both are in $`[1-r,1+r]`$. For $`u=a/r`$, write $`y=\bar u x_j`$. Then $`A_j=|1-ry|`$ attains its maximum and minimum on $`|y|\le1`$ uniquely at $`-1`$ and $`1`$, respectively. Compactness makes these implications uniform for $`r`$ near $`1/\sqrt2`$. At $`z=a/r^2=uR`$ we have

```math
w_j(z)=r\,\frac{r-y}{1-ry}.
```

The two extremal inputs $`y=-1,1`$ give $`w_j=r,-r`$, respectively. At $`b/r^2`$ the signs reverse, and for $`v_j`$ near $`-h`$ the two roles interchange. Thus at either endpoint, for any fixed tolerance, all but $`O(1)`$ terms are within that tolerance of the corresponding signed values. The empirical mean $`\mu=n^{-1}\sum_j w_j`$ tends to zero at both endpoints.

Finally, expanding (4) and integrating each term gives

```math
S(z)=\sum_{k=0}^n\frac{e_k(w_1,\ldots,w_n)}{\binom nk},
\qquad
N\int_0^1 t^{n-k}(1-t)^k\,dt=\frac{1}{\binom nk},
```

where $`e_k`$ is the elementary symmetric polynomial and $`e_0=1`$. The normalized summand is the average product in $`k`$ draws without replacement. With replacement the average is $`\mu^k`$. For fixed $`k`$ the probability of a repeated index is at most $`\binom k2/n`$, so these averages differ by $`O_k(1/n)`$. Each summand has modulus at most $`r^k`$ and $`r`$ stays uniformly below 1. The geometric tail bound shows that $`\mu\to0`$ implies $`S(z)\to1`$. This proves (10).

### A.3. The upper bound

For $`c>1`$ choose $`1/c\lt\gamma\lt1`$. For all sufficiently large $`n`$, uniformly over lists and pairs,

```math
rL(a,b)\le\gamma D\min\big(|S(a/r^2)|,|S(b/r^2)|\big). \tag{11}
```

Indeed, a violating sequence would have $`L/M_n`$ bounded away from zero by (5) and (9). The minimum in (11) would then tend to 1 by (10), whereas $`rL/D\le rM_n/D\to1/c\lt\gamma`$.

Use the bound in §3 before replacing $`L`$ by $`M_n`$. Multiplying (11) by $`H(a)+H(b)`$ bounds $`rL(a,b)(H(a)+H(b))`$ by $`d_a+d_b`$, where

```math
d_a=\gamma D H(a)|S(a/r^2)|.
```

Thus (1) holds with these radii, $`u_a=a/r`$ and $`f_a=F(a)`$. The resulting constant satisfies $`|F(r^2z)-C|\le\gamma |G(z)|`$ on $`|z|=R`$ by (6). Equations (4) and (5) hold for this $`R`$, so the zero count in §5 applies and gives $`R_n\le R`$.

### A.4. A matching obstruction

For $`0\lt c\lt1`$ take

```math
Q(z)=(z^2-1)^m(z-1)^\varepsilon.
```

Suppose along a subsequence that some $`F-C`$ has all its zeros strictly inside $`|z|=R`$. For every $`z`$ on that circle,

```math
\Re\frac{N(F(z)-C)}{zQ(z)}>0. \tag{12}
```

Indeed $`zQ(z)/(F(z)-C)=\sum_\xi z/(z-\xi)`$ over the $`N`$ zeros with multiplicity. Each term has real part greater than $`1/2`$, since for $`v=\xi/z`$ we have $`2\Re(1/(1-v))-1=(1-|v|^2)/|1-v|^2>0`$. Taking the reciprocal preserves positivity of the real part.

Fix either $`u=1`$ or $`u=-1`$. Put $`z_0=uR`$, $`a_0=ur`$ and $`z=z_0\exp(it/n)`$ for $`0\le t\le2\pi`$. Uniformly on this short arc,

```math
\frac{zQ(z)}{z_0Q(z_0)}=e^{2it}(1+o(1)),\qquad S(z)=1+o(1). \tag{13}
```

In the first ratio the factor raised to the power $`m`$ gives

```math
\left(1+\frac{R^2}{\delta}(e^{2it/n}-1)\right)^m
=\exp\left(\frac{2mR^2}{n\delta}it+O(1/n)\right).
```

Its frequency tends to 2. The remaining factors tend uniformly to 1 since $`|z_0-1|`$ is bounded away from zero. For the second assertion, the two groups of $`m`$ reflected arguments at $`z_0`$ are $`r`$ and $`-r`$. Each argument changes by $`O(1/n)`$ on the arc since $`|z-x_j|\ge R-1`$. The extra argument when $`\varepsilon=1`$ changes the mean by $`O(1/n)`$. The mean therefore tends uniformly to zero, and the symmetric polynomial estimate of §A.2 applies.

On the corresponding inner arc, $`|(r^2z)^2-1|\le 1-r^2+O(1/n)\le q`$ for a fixed $`q\lt1`$ and all large $`n`$. The arc has length $`O(1/n)`$, so $`F(r^2z)-F(a_0)=O(q^m/n)`$. Moreover $`|Q(z_0)|=\delta^m |z_0-1|^\varepsilon`$ is comparable to $`\sqrt n`$ by (8). Set

```math
D_u=\frac{N(F(a_0)-C)}{z_0Q(z_0)}.
```

Splitting $`F(z)-C`$ at $`F(r^2z)`$ and $`F(a_0)`$, (4) and (13) give

```math
\frac{N(F(z)-C)}{zQ(z)}
=1-r^2+o(1)+e^{-2it}(1+o(1))D_u.
```

The last error is relative to $`D_u`$. We have used no bound on $`C`$. Choose $`t`$ with $`e^{-2it}D_u=-|D_u|`$. By (12),

```math
(1-o(1))|D_u|\le 1-r^2+o(1),\qquad
|F(ur)-C|\le(1+o(1))\frac{R-r}{N}|Q(uR)|.
```

We may choose $`t`$ separately at the two ends because (12) holds on the whole circle for the same $`C`$. The sum of the two outer moduli $`|Q(R)|+|Q(-R)|`$ is $`2R^\varepsilon\delta^m`$. Integrating on the inner real interval gives

```math
(1+o(1))\sqrt{\frac{\pi}{m}}
=\int_{-r}^r(1-s^2)^m\,ds
=|F(r)-F(-r)|
\le (1+o(1))\frac{2(R-r)R^\varepsilon\delta^m}{N}.
```

The first equality follows by Gaussian scaling as in (9). For $`\varepsilon=1`$ the term containing $`s`$ is odd and integrates to zero. Since $`R-r\to1/\sqrt2`$, the inequality implies

```math
\delta^m\ge (1-o(1))2^{-\varepsilon/2}\sqrt{\pi n},
```

contrary to (8). Thus these lists require radius at least $`R`$ for all sufficiently large $`n`$.

Finally (8) gives

```math
\log\delta=\frac{\log n+\log\pi-\varepsilon\log2+2\log c}{n-\varepsilon}.
```

For fixed $`c`$, expanding $`R^2=1+\exp(\log\delta)`$ yields $`n(R^2-2)=\log n+\log\pi-\varepsilon\log2+2\log c+o(1)`$. Apply the two bounds and then let $`c`$ approach 1 from either side to obtain (7). This establishes the asymptotic without classifying the extremal lists in each degree.
