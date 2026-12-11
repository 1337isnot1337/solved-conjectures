# A uniform bound near the Koebe function

Let $`f(z)=z+a_2z^2+\cdots`$ be univalent in the disk, let
$`\delta=2-\Re a_2`$, and write

```math
c(z)=\sqrt{f(z)/z}=\sum_{i\ge0}c_i z^i,\qquad c_0=1.
```

For integers $`N\ge2`$, put $`L=1+2\log N`$. We show

```math
|1-c_i|\le N\sqrt{\delta L},\qquad
1-\Re c_i\le 1400 N^2 L\delta \qquad(0\le i\lt N).
\tag{1}
```

This also controls the real loss of the ordinary Taylor coefficients.
Write $`a_1=1`$. For $`1\le m\le N`$, averaging the products
$`c_i c_{m-1-i}`$ and expanding each about $`1`$ gives

```math
1-\Re(a_m/m)\le 3000 N^2 L\delta.
\tag{2}
```

We use the classical area theorem and de Branges's theorem, including
the [Robertson inequality](https://doi.org/10.1007/BF02392821)
for the odd univalent function $`z c(z^2)`$,

```math
\sum_{i=0}^{m-1}|c_i|^2\le m.
\tag{3}
```

## First-order control

Set $`u=1/c`$. Apply the exterior area theorem to $`\zeta u(\zeta^{-2})`$,
the reciprocal of that odd function at $`1/\zeta`$. Since $`u_1=-a_2/2`$,
subtracting $`1-z`$ from $`u`$ gives

```math
\sum_{j\ge1}(2j-1)|[z^j](u-1+z)|^2\le \delta.
```

Multiply $`1-z-u`$ by $`c/(1-z)`$ to get $`c-1/(1-z)`$. By (3),
the coefficients of $`c/(1-z)`$ through index $`N-1`$ have modulus at
most $`N`$. Cauchy–Schwarz and $`\sum_{j=1}^N(2j-1)^{-1}\le L`$ give
the first bound of (1). If $`N\sqrt\delta\ge1`$ this proves the second
bound as well.

## Real loss to second order

Assume $`N\sqrt\delta\le1`$. Use the [slit approximation](inverse.md)
with direction $`\lambda_r`$, writing $`b_r=|\lambda_r-1|`$. The
estimates below hold for the slit maps, then by continuity for $`f`$.
One may use the large-$`\delta`$ bound above for any approximants
on the other side of the cutoff.

Let $`Y_r=K(w_r)/r`$, with $`Y_1=K`$ and $`Y_0=f`$. Set $`g_r(z)=\sqrt{Y_r(z)/z}`$
so that $`g_1(z)=1/(1-z)`$ and $`g_0=c`$. For $`0\lt s\le r\le1`$ and $`Y=Y_r`$ put

```math
Z_s=\frac{Y}{1+4sY},\qquad
W_r=\frac{w_r}{r(1+\lambda_r w_r)^2},
\qquad Q_r=\frac{1-w_r}{1+w_r},\qquad
P_r=\frac{1-w_r}{1+\lambda_r w_r}.
```

Thus $`Q_r^2=Z_r/Y`$ and $`P_r^2=W_r/Y`$. The four functions
$`Y,Z_s,Z_r,W_r`$ are normalized univalent. For $`Z_s`$, the possible
pole is omitted since $`K`$ omits $`(-\infty,-1/4]`$ and $`s\le r`$.
The others use $`K`$ and its rotations. Square roots of quotients
below are chosen to have constant term $`1`$.

A dot means differentiation in the direction of decreasing $`r`$.
The Loewner equation gives

```math
\begin{aligned}
\dot Y_r
 &=2(\lambda_r-1)Y^2P_r
\\ &=2(\lambda_r-1)Y^2 Q_r
       -(\lambda_r-1)^2Y^2(1-Q_r)P_r.
\end{aligned}
```

Indeed $`P_r-Q_r=-(\lambda_r-1)(1-Q_r)P_r/2`$. Define
$`G_s(Y)=Y\sqrt{Z_s/z}`$, treating $`Z_s`$ as a function of $`Y`$. Then

```math
\begin{aligned}
\dot g_s(z)&=(\lambda_s-1)G_s(Y_s)
 -\tfrac12(\lambda_s-1)^2\sqrt{Y_s/z}\,Y_s(1-Q_s)P_s,
\\ G_s'(Y)&=\sqrt{Z_s/z}\left(1+\frac{Z_s}{2Y}\right).
\end{aligned}
```

In the first term use
$`G_s(Y_s)=G_s(K)+\int_s^1 G_s'(Y_r)\dot Y_r\,dr`$.
All coefficients of $`G_s(K)`$ are real, so their real contribution
has the factor $`\Re(\lambda_s-1)=-b_s^2/2`$. We give the bounds on the
other terms explicitly.

## Circle estimates

On $`|z|=\rho=1-1/N`$ put
$`M=|Y|+|Z_s|+|Z_r|+|W_r|`$, and use normalized circle measure.
For each summand $`|F|`$ the Bieberbach coefficients give
$`\sup |F|\le N^2`$, while (3) applied to $`F`$ and Abel summation give
$`\int |F|=\rho\sum_i|[z^i]\sqrt{F/z}|^2\rho^{2i}\le N`$.
Hence

```math
\int M^{3/2}\le 8N^2,\qquad \int M^2\le16N^3.
```

With $`h(t)=\min(N,t^{-1/2})`$ and $`h(0)=N`$ one has
$`\int_0^1h^2=L`$. Put $`Z_0=Y`$. For $`i,j\in\{0,s,r\}`$ one has

```math
\sqrt{|Z_iZ_j|}\le 2\sqrt M\,h(|i-j|),
```

since $`Z_i-Z_j=4(j-i)Z_iZ_j`$ and $`M\le4N^2`$.

For a coefficient below $`N`$ the Cauchy integral costs at most
$`\rho^{-N}\le4`$. Thus $`G_s(K)`$ has coefficients of modulus at most
$`48 N^2`$, using $`r=1`$ in the circle estimates. Similarly
$`\sqrt{Y_s/z}\,Y_s(1-Q_s)P_s`$ has coefficients of modulus at most
$`96 N^2`$, using $`r=s`$. Their respective pointwise bounds are
$`\sqrt2 M^{3/2}`$ and $`2\sqrt2 M^{3/2}`$.

For the integral term we need the coefficients of

```math
A=G_s'(Y)Y^2 Q_r,\qquad B=G_s'(Y)Y^2(1-Q_r)P_r.
```

In absolute value $`A`$ is bounded by

```math
\sqrt2\sqrt{|Z_sY|}\left(
   \sqrt{|Y Z_r|}\sqrt{|Y|}
   +\tfrac12\sqrt{|Z_s Z_r|}\sqrt{|Z_s|}\right)
\le9 M^{3/2} h(s)h(r-s).
```

Here $`h(r)\le h(r-s)`$. For $`B`$ an upper bound is

```math
\begin{aligned}
&\sqrt{2|W_r|}\left(|Y|+\tfrac12|Z_s|\right)
       \left(\sqrt{|Z_sY|}+\sqrt{|Z_s Z_r|}\right)
\\ &\qquad\le5 M^2(h(s)+h(r-s)).
\end{aligned}
```

Consequently their coefficient bounds are $`320N^2 h(s)h(r-s)`$ and
$`320N^3(h(s)+h(r-s))`$, respectively.

## Integration

On the triangle $`0\lt s\lt r<1`$, Cauchy–Schwarz gives

```math
\begin{aligned}
\iint b_sb_r h(s)h(r-s)\,ds\,dr&\le\delta L,
\\ \iint b_s b_r^2(h(s)+h(r-s))\,ds\,dr&\le2\delta^{3/2}\sqrt L.
\end{aligned}
```

For the first bound use the square integrals of $`b_s b_r`$ and
$`h(s)h(r-s)`$. For the second, integrate in $`s`$ first. These bounds also
justify coefficient extraction under the integrals, or one can
integrate away from zero and then take limits.

Combining the direct terms with the $`A,B`$ terms bounds
$`1-\Re c_i`$ by

```math
72 N^2\delta+640N^2\delta L+
640N^3\delta^{3/2}\sqrt L\le 1400N^2 L\delta.
```

This proves (1).
