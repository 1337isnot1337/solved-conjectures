# A same-parity bound for an individual Milin sum

[Off-diagonal coefficient problem](README.md) · [Radial estimates](radial.md)

Write $`U_d`$ for the Chebyshev polynomial of the second kind. Use the
Weinstein kernels

```math
 \Lambda_{d,k}(y^2)=[z^k]U_d\left(1-y^2+\frac{y^2}2(z+z^{-1})\right),
 \qquad 0\le y\le1,\quad k\ge1.
```

Take $`L`$ a positive integer, $`t=1/(100L)`$ and $`r=e^{-t}`$.
We prove that for $`L\le N\le2L`$,

```math
 \Lambda_{N-1,k}(y^2)\ \lesssim
 \ L^{-2}\sum_{\substack{j\ge1\\j\equiv N\pmod 2}}
 j\Lambda_{j-1,k}(y^2)r^{j-1}.
 \tag{1}
```

Here and throughout the argument, implicit constants are absolute
unless a dependence is indicated. Keeping the parity restriction is
important when the available deficit is at an odd index.

By [Zhang, Lemmas 1.7 and 3.4](https://arxiv.org/pdf/2612.08910#page=14),
the kernels are nonnegative. For $`k\le N-1`$,

```math
 y\Lambda_{N-1,k}(y^2)\le1,\qquad
 y\Lambda_{N-1,k}(y^2)\le1-y^{N^2-k^2}
 \quad\text{if }N-1-k\text{ is odd}.
 \tag{2}
```

We need only consider $`0\lt y\le1`$, $`1\le k\le N-1`$. In all other
cases the left side of (1) vanishes.

## An exact radial sum

Set

```math
 a=\sinh(t/2),\quad b=\cosh(t/2),\quad
 c=\sqrt{a^2+y^2},\quad d=\sqrt{b^2-y^2},\qquad
 \rho=\frac{y^2}{(a+c)^2},\quad \eta=\frac{y^2}{(b+d)^2}.
```

For $`|v|\lt1`$ put $`F(v)=\sum_{j\ge1}\Lambda_{j-1,k}(y^2)v^{j-1}`$
and $`D(v)=(vF(v))'`$. The Chebyshev generating function gives

```math
 rF(r)=\frac{\rho^k}{4ac},\qquad
 rF(-r)=(-1)^k\frac{\eta^k}{4bd}.
```

Indeed the generating function on the unit circle is
$`((1-v)^2+2vy^2(1-\cos\theta))^{-1}`$.
For $`A\gt B\gt0`$ the $`k`$th Fourier coefficient of
$`(A-B\cos\theta)^{-1}`$ is
$`(B/(A+\sqrt{A^2-B^2}))^k/\sqrt{A^2-B^2}`$ by the geometric series.
For negative $`v`$ shift the angle by $`\pi`$. Differentiation in $`t`$
now gives

```math
 \begin{aligned}
 D(r)&=\frac{b\rho^k}{8rac}
 \left(\frac1a+\frac{a}{c^2}+\frac{2k}c\right),
 \\ D(-r)&=(-1)^k\frac{a\eta^k}{8rbd}
 \left(\frac1b+\frac{b}{d^2}+\frac{2k}d\right).
 \end{aligned}
```

We have $`\eta\le\rho`$, $`a\le d`$ and $`c\le b`$.
In absolute value the ratio of the terms involving $`2k`$ is at most
$`a^2 c^2/(b^2 d^2)\le a/d`$. The ratio for the other terms is at most

```math
 \frac{a^3c}{b^3d}\frac{1+b^2/d^2}{1+a^2/c^2}\le\frac ad,
```

since $`a^2/b^2+a^2/d^2\le a^2/c^2+1`$.
The sum in (1) before multiplication by $`L^{-2}`$ is
$`(D(r)+(-1)^{N-1}D(-r))/2`$. Thus the right side without the
implicit constant is at least a constant times

```math
 \frac{\rho^k}{c}
 \begin{cases}
 1 & N-1-k\text{ even},
 \\ \min(1,L^2(1-y^2)) & N-1-k\text{ odd}.
 \end{cases}
 \tag{3}
```

We used $`a\asymp L^{-1}`$ and
$`1-a/d=1-(1+(1-y^2)/a^2)^{-1/2}`$.

## Uniform comparison

If $`y\ge1/L`$ and $`k\le6Ly`$, we have $`c\asymp y`$ and
$`\rho^k=\exp(-2k\,\mathrm{arsinh}(a/y))\gtrsim1`$.
Now (2) suffices because
$`1-y^{N^2-k^2}\le \min(1,4L^2(1-y^2))`$.

For the remaining ranges use, for every $`\beta\ge0`$,

```math
 \Lambda_{N-1,k}(y^2)
 \le N\exp\left(2N\,\mathrm{arsinh}(y\sinh(\beta/2))-k\beta\right).
 \tag{4}
```

To see this, take the Laurent coefficient on $`|z|=e^\beta`$.
For the argument $`X=1-y^2+y^2(z+z^{-1})/2`$ the sum of distances
to the foci $`\pm1`$ is at most
$`2(1-y^2+y^2\cosh\beta)`$ by the triangle inequality.
Writing $`X=(u+u^{-1})/2`$, $`|u|\ge1`$, the sum is $`|u|+|u|^{-1}`$.
Consequently $`\log|u|\le2\,\mathrm{arsinh}(y\sinh(\beta/2))`$.
The formula $`U_{N-1}(X)=\sum_{j=0}^{N-1}u^{N-1-2j}`$ proves (4).

* If $`y\ge1/L`$ and $`k\gt6Ly`$, then $`y\lt1/3`$.
  Take $`\beta=1`$. As $`4\sinh(1/2)\lt3`$, (4) gives
  $`2L e^{-k/2}`$ as an upper bound. Here
  $`\rho^k\ge e^{-k/40}`$ since $`a\le1/(100L)`$.
  Use $`Ly\lt k/6`$ and $`c\asymp y`$ to obtain (3) as a majorant
  up to an absolute factor.
* If $`0\lt y\lt1/L`$, then $`c\asymp1/L`$ and $`a+c\le2/L`$.
  Taking $`e^{\beta/2}=2/(Ly)`$ gives
  $`y\sinh(\beta/2)\le1/L`$. Hence (4) is at most
  $`2Le^4(Ly/2)^{2k}\le2Le^4\rho^k`$.
  For $`L\ge2`$ the parity factor in (3) is one. The case $`L=1`$
  with a nonzero left side has $`N=2,k=1`$, so it also uses factor one.

This proves (1).

## Consequence for univalent functions

Let $`T_j`$ be the Milin sums in the [main argument](README.md).
By [Zhang, Lemma 1.7, equation (1.13)](https://arxiv.org/pdf/2612.08910#page=4)
they are integrals of $`\Lambda_{j-1,k}`$ against a common nonnegative
measure on the pairs $`(k,y)`$, independent of $`j`$. Integration
of (1) and nonnegative summation give

```math
 \frac{T_N}{N}\ \lesssim
 \ \frac{(1-r)^3}{1+r}
 \sum_{\substack{j\ge1\\j\equiv N\pmod 2}}jT_jr^{j-1}
 \quad (L\le N\le2L,\ r=e^{-1/(100L)}).
 \tag{5}
```
