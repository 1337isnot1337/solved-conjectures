# A localized Lebedev–Milin perturbation

[Off-diagonal coefficient problem and notation](README.md)

Here $`m\to\infty`$ and $`2\le n\le 4\log^3 m`$. For every
normalized univalent $`f`$ there is an input rotation such that

```math
 |a_{m+n-1}-a_m|\lesssim m^{1-1/20}.
 \tag{1}
```

In this rotation, if $`|a_m|\ge c m`$ for a fixed $`c\gt0`$, then

```math
 \sum_{j=1}^{n-1}\frac{|t_j-1|^2}{j}
 \le\log(m/|a_m|)+O_c(m^{-1/20}).
 \tag{2}
```

## Concentration on a single arc

Take $`r=e^{-1/m}`$. On the circle of radius $`r`$ there cannot be
two points $`z,w`$ with angular separation at least $`m^{-1/8}`$
and both values of $`|f|`$ greater than $`m^{7/4}`$ for large $`m`$.

Indeed, summing the Milin inequalities against geometric weights
gives

```math
 \sum_{k\ge1}\frac{|t_k|^2}{k}r^{2k}
 \le\log\frac1{1-r^2}=\log m+O(1).
```

To use the same radius in Cauchy–Schwarz, apply this with $`\sqrt r`$
in place of $`r`$. For angular difference $`\theta`$, we get

```math
 \begin{aligned}
 \log|C(z)C(w)|
 &\le\left(\sum_{k\ge1}|t_k|^2r^k/k\right)^{1/2}
 \left(2\log\frac1{1-r}
       +2\log\frac1{|1-re^{i\theta}|}\right)^{1/2}
 \\ &\le(3/2+o(1))\log m .
 \end{aligned}
```

The proposed values would give a lower bound of $`(7/4)\log m`$.
Rotate a point of maximum modulus to the positive radius.
Outside $`I=\{|\theta|\le m^{-1/8}\}`$, therefore, $`|f|\le m^{7/4}`$.

Use the [Baernstein integral means theorem](https://arxiv.org/pdf/2612.08910#page=71)
in the form of Z Lemma 8.8 with the powers $`49/100`$, $`1/2`$ and
$`1`$. Comparison with $`z/(1-z)^2`$ gives, for normalized angular
measure $`d\theta/(2\pi)`$ and functions evaluated at $`re^{i\theta}`$,

```math
 \int |f|^{49/100}\lesssim1,\qquad
 \int |C|\lesssim\log m,\qquad
 \int |f|\lesssim m .
```

The estimates follow by integrating constant multiples of
$`(m^{-2}+\theta^2)^{-p}`$ for the three powers $`p`$. Thus

```math
 \int_{I^c}|f|\lesssim m^{(7/4)(51/100)}\le m^{9/10}.
 \tag{3}
```

Compare the two Cauchy integrals for (1). On $`I`$ the ratio of
their Fourier weights differs from one by
$`O(n(m^{-1}+m^{-1/8}))`$. On its complement the weights are
bounded and (3) applies. This proves (1).

## Concentration for the truncated square root

Write $`P(z)=\sum_{i=0}^{m-1}c_i z^i`$. On the unit circle
$`P(e^{i\theta})`$ is the convolution of $`C(re^{i\theta})`$ with
$`\sum_{k=0}^{m-1}r^{-k}e^{ik\theta}`$. The latter kernel
is $`O(\min(m,|\theta|^{-1}))`$ on $`[-\pi,\pi]`$ by summing the
geometric progression. Its $`L^1`$ norm is $`O(\log m)`$.

The contribution from $`I^c`$ has squared $`L^2`$ norm
$`O(m^{9/10}\log^2 m)`$ by (3) and the convolution inequality.
Outside $`2I=\{|\theta|\le2m^{-1/8}\}`$ the contribution from $`I`$
is pointwise $`O(m^{1/8}\log m)`$. Since
$`\int|P|^2=A_m\ge|a_m|\ge cm`$, the probability measure
$`d\nu=|P(e^{i\theta})|^2\,d\theta/(2\pi A_m)`$ satisfies

```math
 \nu((2I)^c)\lesssim_c m^{-1/10}\log^2 m .
 \tag{4}
```

## Resetting the low logarithmic coefficients

Set $`H(z)=\sum_{1\le j\lt n}(1-t_j)z^j/j`$.
The Milin bound at $`2n`$ gives
$`\sum_{j\lt n}|t_j|^2/j\le2\log(2n)+O(1)`$.
By Cauchy–Schwarz, $`H`$ has coefficient absolute sum
$`O(\log(2n))`$. Thus $`\exp(H(z)-H(1))`$ and its derivative
on the closed disk are bounded by a fixed power of $`2n`$.
Using (4), $`n\le4\log^3 m`$, and the width of $`2I`$, we have

```math
 \int e^{H(e^{i\theta})-H(1)}\,d\nu
 =1+O_c(m^{-1/20}).
```

Let $`A_m^*`$ be the sum of squared absolute values of the first
$`m`$ coefficients of $`C e^H`$. Pair them with those of $`P`$.
The inner product is $`A_m\int e^H\,d\nu`$, since the first $`m`$
coefficients of $`C e^H`$ and $`P e^H`$ agree. Cauchy–Schwarz
therefore gives

```math
 \log(A_m^*/A_m)\ge2\Re H(1)-O_c(m^{-1/20}).
```

By the [formal Lebedev–Milin inequality, Z Lemma 3.1](https://arxiv.org/pdf/2612.08910#page=12)
applied to $`C e^H`$,

```math
 \log(A_m^*/A_m)\le L_m+
 \sum_{j=1}^{n-1}(1-j/m)\frac{1-|t_j|^2}{j}.
```

Removing $`1-j/m`$ costs $`O(n\log(2n)/m)`$. Subtracting the
two inequalities now gives (2) since $`L_m\le\log(m/|a_m|)`$.

## From energy to a coefficient

For later use write $`S=\sum_{j\lt n}|t_j-1|^2/j`$.
We have

```math
 |a_n-1|^2\le(n-1)^2+
 \frac4n\left(\sum_{j=1}^{n-1}\frac{(n-j)^2}{j}\right)S .
 \tag{5}
```

Indeed, interpolate the logarithmic coefficients from $`1`$ to
$`t_j`$ by $`1+u(t_j-1)`$, $`0\le u\le1`$, and define $`a_k(u)`$
by exponentiating twice the resulting logarithm and multiplying
by $`z`$. The Milin inequalities hold along the segment by convexity.
The formal Lebedev–Milin estimate followed by Cauchy–Schwarz gives
$`|a_k(u)|\le k`$, with no univalence assumption on intermediate
series. Hence

```math
 |a_n-n|\le \int_0^1
 \left|2\sum_{j=1}^{n-1}(t_j-1)a_{n-j}(u)/j\right|\,du
 \le 2\left(S\sum_{j=1}^{n-1}(n-j)^2/j\right)^{1/2}.
```

Use $`|a_n-1|^2-(n-1)^2=
 |a_n-n|^2/n+(1-1/n)(|a_n|^2-n^2)`$ to obtain (5).
