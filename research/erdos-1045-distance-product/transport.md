# Angular loss controls the distribution of interpolated points

This lemma is part of the [large-order argument](large-orders.md) for
[Erdős 1045](https://www.erdosproblems.com/1045). It applies to arbitrary
positive angular gaps. The estimate retains a coefficient close to one
at low frequencies even if some gaps are very small.

## Notation and result

Let $`n\ge3`$ and $`h=\pi/n`$. Let $`T`$ be increasing and piecewise linear,
with knots at $`2jh`$ and $`T(x+2\pi)=T(x)+2\pi`$. Set

```math
\theta_j=T(2jh)=2jh+y_j,\qquad
a_j=\frac{\theta_{j+1}-\theta_j}{2h}>0.
```

We use $`\langle\ \rangle`$ for the mean over an index period. Normalize
$`\langle y\rangle=0`$ by rotation. Let $`\sigma`$ be normalized Lebesgue
measure on the circle and $`\nu=T_*\sigma`$ its image. Fourier coefficients
of measures use $`e^{-ikx}`$. Those of functions use the same convention
with respect to $`\sigma`$.

Write $`A`$ for the mean log loss of the circular distances,

```math
A=\frac1{n-1}\sum_{k=1}^{n-1}
\left\langle\log\frac{\sin(kh)}{\sin((\theta_{j+k}-\theta_j)/2)}\right\rangle_j.
```

Then

```math
\begin{aligned}
\sum_{k\ge1}\frac{W_k}{k}|\widehat\nu_k|^2
&\le \frac{n-1}{n}A,\qquad W_k=\frac{1+e^{-2kh}}{2},
\\ \langle(a-1)^2\rangle &\le 3(n-1)A,
\\ \langle y^2\rangle &\le (2+2h+2\pi^2/n)A.
\end{aligned}
```

For any real periodic absolutely continuous $`U`$ with square-integrable
derivative, put

```math
G=\sum_{k\in\mathbb Z}|k||\widehat U_k|^2,\qquad
D=\int |U'|^2\,d\sigma .
```

A consequence used below is

```math
\left|\int U\,d\nu-\int U\,d\sigma\right|
\le \sqrt{2A(G+hD)}.
```

If $`U`$ interpolates the values $`u_j`$ linearly on the angular intervals
$`[\theta_j,\theta_{j+1}]`$, the first integral here is exactly
$`\langle u\rangle`$.

## The line kernels

Put $`\psi(p)=p-1-\log p`$ for $`p>0`$ and

```math
p_{j,k}=\frac{\theta_{j+k}-\theta_j}{2kh}
       =\frac{a_j+\dots+a_{j+k-1}}{k}\qquad(k\ge1).
```

The sine product gives

```math
(n-1)A=2\sum_{k\ge1}\langle\psi(p_{j,k})\rangle_j. \tag{1}
```

Here are details, including the regularization needed for the continuous
version. For $`L\ge0`$ set $`F_L(x)=-\log|2\sin(h(x+iL))|`$.
For a function $`f`$ write
$`B_f(t,s)=f(t)-f(s)-f'(s)(t-s)`$.
For $`s,t\in(0,n)`$ the product for sine gives

```math
B_{F_L}(t,s)
=\sum_{m\in\mathbb Z} B_{f_L}(t+mn,s+mn),\qquad
f_L(x)=-\tfrac12\log(x^2+L^2).
```

Indeed the constant and linear parts disappear. The tail converges
absolutely by Taylor's formula. At $`L=0`$ a summand is
$`\psi((t+mn)/(s+mn))`$. Take $`s=k`$ and
$`t=(\theta_{j+k}-\theta_j)/(2h)`$. The linear term has mean zero for
each $`k`$. The positive translates run through positive integer lengths
excluding multiples of $`n`$. The negative translates give the same means
by reversing the interval and shifting its start. Multiples of $`n`$
contribute zero. This proves (1).

For $`s>0`$ and $`p>0`$ we also have

```math
B_{f_L}(sp,s)\le\frac{s^2}{s^2+L^2}\psi(p).
```

Indeed, with $`b=L/s`$ the ratio of the derivatives in $`p`$ of the left
side and of $`\psi(p)`$ is
$`p(p-b^2)/((p^2+b^2)(1+b^2))\le1/(1+b^2)`$.
Integrate from 1, noting the sign of $`\psi'`$ on each side.
The same bound applies to negative $`s`$ by reflection.

Write $`S(x)=T(2hx)/(2h)`$ and $`p(x,s)=(S(x+s)-S(x))/s`$.
Let $`\mathbb E_x`$ denote the mean over $`[0,n]`$.
The Fourier series of the logarithmic kernel and the preceding estimate
give

```math
\begin{aligned}
A_L&=\sum_{k\ge1}\frac{e^{-2khL}}{k}|\widehat\nu_k|^2
\\ &=\frac1n\int_0^n \mathbb E_x
 B_{F_L}(S(x+s)-S(x),s)\,ds
\\ &\le \frac2n\int_0^\infty\frac{s^2}{s^2+L^2}
 \mathbb E_x\psi(p(x,s))\,ds .
\end{aligned}
```

For the equality, $`F_L(s)`$ has constant term $`-hL`$ and cosine coefficients
$`e^{-2khL}/k`$. The comparison term subtracts the constant, and the linear
term has zero mean. At $`L=0`$ the series represents the kernel in $`L^2`$,
which suffices since the density of $`\nu`$ is bounded for each fixed
mesh. The factor two again comes from reversing intervals. Interchanges
are valid since $`p`$ is between the minimum and maximum slopes, and
$`p-1=O(1/s)`$ at infinity. In particular the separated remainders are
bounded near zero and $`O(1/s^2)`$ at infinity.

## Rounding with the same shift

For fixed $`x`$ and $`s>0`$ choose a single $`V`$ uniformly on $`[0,1)`$.
Set $`J=\lfloor x+V\rfloor`$ and $`K=\lfloor x+s+V\rfloor-J`$.
Linearity between the integer knots gives

```math
\mathbb E_V K=s,\qquad
\mathbb E_V(S(J+K)-S(J))=S(x+s)-S(x).
```

By Jensen's inequality with weights $`K/s`$, ignoring $`K=0`$,
and then averaging in $`x`$,

```math
\mathbb E_x\psi(p(x,s))
\le\sum_{k\ge1}(1-|s-k|)_+\frac{k}{s}
\langle\psi(p_{j,k})\rangle_j.
```

Indeed the integer part modulo $`n`$ of $`x+V`$ is uniform and independent
of its fractional part under the joint average. The latter determines
$`K`$. Consequently

```math
\begin{aligned}
n A_L&\le2\sum_{k\ge1}c_k(L)\langle\psi(p_{j,k})\rangle_j,
\\ c_k(L)&= k\int_{k-1}^{k+1}(1-|s-k|)
\frac{s}{s^2+L^2}\,ds.
\end{aligned}
```

We have $`c_k(0)+c_k(1)\le2`$ for all $`k`$. For $`k=1`$ use
$`c_1(0)=2\log2`$ and $`c_1(1)\le1/2`$. For $`k\ge2`$, pairing
$`s=k\pm d`$ gives

```math
c_k(0)\le1+\frac{1}{6(k^2-1)}.
```

Indeed the paired mean is $`k^2/(k^2-d^2)`$ and the triangular weight
has second moment $`1/6`$. Also
$`c_k(0)-c_k(1)\ge1/(k^2+1)`$ by Jensen's inequality, since
$`1/(s(s^2+1))`$ is convex on the positive axis.
This proves the assertion and hence the first inequality by (1).

## Gap and displacement estimates

The function $`\psi_+(p)=\psi(\max(1,p))`$ on $`[0,\infty)`$ is convex,
vanishes at zero and is superadditive. Thus the sum in (1) without its
factor two is at least

```math
\left\langle F(a_j)+\mathbf 1_{\{a_j<1\}}\psi(a_j)\right\rangle_j,\qquad
F(a)=\sum_{1\le k\lt a} k\psi(a/k).
```

This follows by applying superadditivity to the $`k`$ entries divided by
$`k`$ in each block, retaining the negative-deviation term at $`k=1`$.
For $`a\le1`$, $`\psi(a)\ge(a-1)^2/2`$. For $`1\le a\le2`$,
$`\psi(a)\ge(a-1)^2/4`$ by integrating $`(p-1)/p`$. For $`a\ge2`$,
$`F`$ is continuously differentiable and on $`m\lt a\lt m+1`$ its second
derivative is $`m(m+1)/(2a^2)\ge1/3`$. Since $`F(2)=1-\log2`$
and $`F'(2)=1/2`$, we obtain $`F(a)\ge(a-1)^2/6`$ for all $`a\ge1`$.
This proves the claimed gap estimate.

The two periodic displacements $`Y=T-\mathrm{id}`$ and
$`Z=\mathrm{id}-T^{-1}`$ have the same first and second moments under
$`\sigma`$. Substitute $`t=T(x)`$ and integrate the extra term $`Y^jY'`$
for $`j=1,2`$. Their mean is zero. Since $`1-Z'`$ is the density of $`\nu`$,
Parseval and piecewise linear interpolation give

```math
\langle y^2\rangle-\tfrac16\langle(y_{j+1}-y_j)^2\rangle
=\int Y^2\,d\sigma=2\sum_{k\ge1}\frac{|\widehat\nu_k|^2}{k^2}.
```

Finally $`1/W_k=1+\tanh(kh)\le1+kh`$, so the last sum with its factor
two is at most $`2(1+h)A`$. Apply the gap estimate with
$`y_{j+1}-y_j=2h(a_j-1)`$ to finish the displacement bound.
Cauchy–Schwarz in the Fourier series of $`\int U\,d(\nu-\sigma)`$
with weights $`W_k/k`$ gives the stated integral estimate, using
$`2\sum_{k\ge1}k|\widehat U_k|^2/W_k\le G+hD`$.
