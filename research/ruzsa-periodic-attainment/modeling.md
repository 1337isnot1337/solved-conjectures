# One finite cyclic order for a prescribed error

This supplies estimate (D) in [Theorem A](criterion.md). Keep the primitive coefficients with $t\ge3$, let $`P\ge0`$ and $`0\lt\varepsilon\le1`$ be rational, and fix integers $r_i$ with $`\sum_i r_i a_i=1`$. Put $`R=\sum_i |r_i|`$ and $`e(x)=\exp(2\pi i x)`$.

## The order

Compute the following, using ceilings wherever indicated.

```math
 \delta=\frac{\varepsilon}{2tA(P+1)},\qquad
 d_* =1+\lceil\delta^{-2}\rceil.
```

Take $`L_*`$ to be the first positive integer $l$ for which $`(1+\delta)^l\gt(2l+1)^{d_*}`$. This search terminates by exponential growth. Define

```math
 \begin{aligned}
 C&=4L_*+2L_*(1+AR),
 \\ H&=1+\left\lceil\frac{32A(P+1)|b|d_*L_*R}{\varepsilon}\right\rceil,
 \\ J&=d_*!\max(C,H)^{d_*},
 \\ Q&=(d_*+1)J^{d_*+1},\qquad M(P,\varepsilon)=Q!.
 \end{aligned}
```

We prove that for every $m\ge2$ and weight $`0\le f\le1`$ on $G_m$, there is a weight $f'$ on $G_{M(P,\varepsilon)}$ with

```math
 0\le f'\le1,\quad \mu f'=\mu f,\quad W(f')\le W(f),\quad
 (P+1)|T(f')-T(f)|\le\varepsilon.
 \tag{1}
```

This implies (D) for every $h\ge0$. The order is chosen for simplicity of proof. It is far too large for ordinary computation.

## 1. Smooth the weight

Fourier inversion gives

```math
 T(f)=\sum_{\lambda\in(1/m)\mathbb Z/\mathbb Z}
             e(b\lambda)\prod_i\widehat f(a_i\lambda).
 \tag{2}
```

Indeed one can expand the congruence indicator in characters and change the sign of the summation variable. For any $`0\le f,g\le1`$,

```math
 |T(f)-T(g)|\le tA\|\widehat f-\widehat g\|_\infty.
 \tag{3}
```

Expand the difference of products one factor at a time. Use the sup norm for that factor and Cauchy–Schwarz for two others. The latter two each have squared norm at most $A$ by Parseval, since multiplication by $a_i$ has fibers of size at most $|a_i|$. Bound any other factors by one. The same estimate without the differenced factor bounds the sum of the absolute products in (2) by $A$.

List the distinct frequencies with $`|\widehat f(\xi)|\gt\delta`$, adding zero if necessary, as $`\xi_1,\ldots,\xi_d`$. Then $`1\le d\le d_*`$ by Parseval. Put

```math
 B_l=\{v\cdot\xi:v\in\mathbb Z^d,\ \|v\|_\infty\le l\}.
```

For some $`0\le L\lt L_*`$ we have $`|B_{L+1}|\le(1+\delta)|B_L|`$ by the definition of $`L_*`$ and $`|B_l|\le(2l+1)^d`$. Write $B=B_L$. Convolve $f$, using normalized measure, with

```math
 K(x)=|B|^{-1}\left|\sum_{\gamma\in B} e(\gamma x)\right|^2.
```

The kernel is nonnegative of mean one. Its multiplier at $\lambda$ is $`|B\cap(B+\lambda)|/|B|`$, between zero and one and at least $1-\delta$ on each $\xi_i$ since both sets lie in $B_{L+1}$. The smoothed weight $g$ still takes values in $[0,1]$, has the same mean, has $W(g)\le W(f)$ and satisfies $`\|\widehat f-\widehat g\|_\infty\le\delta`$. By (3) the error in $T$ is at most $`\varepsilon/(2(P+1))`$.

## 2. Preserve short relations

Identify the $\xi_i$ with numbers in $[0,1)$. There exist rationals $\xi'_i$ of common denominator at most $Q$ with $`|\xi'_i-\xi_i|\le 1/H`$ and, for every $`w\in\mathbb Z^d`$ with $`\|w\|_\infty\le C`$,

```math
 w\cdot\xi\in\mathbb Z\quad\Longleftrightarrow\quad w\cdot\xi'\in\mathbb Z.
 \tag{4}
```

To see this, take a closed grid cube of side $1/H$ containing $\xi$ in $[0,1]^d$. In it impose all the comparisons of $w\cdot x$ with integers $j$ of modulus at most $dC$ that hold at $\xi$, using equalities where there is equality, and relaxing strict inequalities to weak ones. In the resulting nonempty compact polytope choose affinely independent vertices spanning its affine hull. Their barycenter satisfies every original strict inequality since the corresponding equality cannot hold throughout the affine hull. Each vertex has a common coordinate denominator at most $`d!\max(C,H)^d\le J`$, by solving $d$ independent active equations with integer coefficients. The barycenter uses at most $d+1$ vertices and has denominator at most $Q$. A coordinate equal to 1 is read modulo one. Thus all new frequencies belong to the dual of $G_M$, with $M=M(P,\varepsilon)$.

## 3. Preserve the pointwise bounds and count

Choose $`v_\gamma\in[-L,L]^d\cap\mathbb Z^d`$ with $`\gamma=v_\gamma\cdot\xi`$ for each $\gamma\in B$, and set $`\gamma'=v_\gamma\cdot\xi'`$. By (4) these remain distinct, and equality or inequality between any two differences is preserved. The convolution in Section 1 and the new weight are

```math
 \begin{aligned}
 g(x)&=\frac1{|B|}\sum_{\gamma,\zeta\in B}
              \widehat f(\gamma-\zeta)e((\gamma-\zeta)x),
 \\ f'(x)&=\frac1{|B|}\sum_{\gamma,\zeta\in B}
              \widehat f(\gamma-\zeta)e((\gamma'-\zeta')x).
 \end{aligned}
```

The matrix with entries $`\widehat f(\gamma-\zeta)`$ lies between zero and the identity in the positive semidefinite order. Its quadratic form is an average of $f$ times the squared modulus of a character sum, bounded above by the same average with weight one. The two displays evaluate this form on phase vectors of squared length $|B|$ and divide by $|B|$. This gives $`0\le f'\le1`$ even at phases that were unavailable in the first group. Grouping equal differences gives a bijection of the Fourier terms preserving their coefficients and the constant term. Thus $`W(f')=W(g)`$ and $`\mu f'=\mu g`$.

Finally a tuple of differences $\lambda_i$ occurs in (2) precisely when

```math
 \lambda_i=a_i\lambda\quad\text{for all }i,
 \qquad \lambda=\sum_j r_j\lambda_j.
```

The second identity is forced by primitivity. These tests involve words of sup norm at most $`2L(1+AR)`$, so they agree by (4). The corresponding $\lambda$ changes in circle distance by at most $`2dLR/H`$. Only the phase in the count can change. By the absolute bound after (3),

```math
 |T(f')-T(g)|\le A\cdot 2\pi|b|\frac{2dLR}{H}
       \le\frac{\varepsilon}{2(P+1)}.
```

Together with the smoothing error this proves (1).
