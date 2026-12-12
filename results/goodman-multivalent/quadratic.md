# Goodman's sharp bound for quadratic compositions at every index

This earlier note records one stage of the [all-degree result](all-degrees.md).

[Goodman project](README.md) · [Source audit](audit.md) · [Issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516)

## Theorem and scope

Let $`f(z)=z+\sum_{j\ge2}a_j z^j`$ be analytic and univalent on the unit
disk. For any polynomial $`P`$ of degree at most two write
$`P(f(z))=\sum b_j z^j`$. Then for every $`n\ge3`$,

```math
 |b_n|\le \frac{n(n^2-4)}3 |b_1|+\frac{n(n^2-1)}6 |b_2|.
\tag{1}
```

Both constants are sharp. This covers the entire degree-two case of
[Lyzzaik and Styer's Theorem 2](https://doi.org/10.1090/S0002-9939-1978-0460619-7).
Their introductory inequality (3) treats $`n=3`$. The theorem here leaves
open the extension to arbitrary analytic functions of valence at most
two and to larger degrees in general.

Put $`a_1=1`$, $`K(z)=z/(1-z)^2`$ and

```math
 W=\sum_{i=1}^{n-1}i(n-i)=\frac{n(n^2-1)}6,\qquad
 J_n=a_2[z^n] f^2-a_n.
```

Apart from its constant, the composition is $`b_1 f+(b_2-a_2 b_1)f^2`$.
By de Branges's coefficient theorem, $`|a_j|\le j`$, so it suffices to
show $`|J_n|\le2W-n`$. Taking $`f=K`$ and successively prescribing just
one of $`b_1,b_2`$ to be nonzero proves sharpness.

The cancellation in $`J_n`$ is essential. We control the third
difference of the coefficients by an estimate for the reciprocal
square root. This makes the loss already present in $`a_2 f^2`$
sufficient, even at small indices.

## 1. Normalization and the first indices

A normalized rotation multiplies $`J_n`$ by a unit scalar, so take
$`a_2=2A\ge0`$ and $`\delta=2-2A`$. If $`\delta=0`$ the equality
case of the second-coefficient theorem gives $`f=K`$. Henceforth
$`\delta>0`$. Define

```math
 \frac1f=z^{-1}-a_2+\sum_{j\ge1} B_j z^j,\qquad
 c=\sqrt{f/z},\qquad e=1/c-1+z=\sum_{j\ge1}e_jz^j.
```

All square roots of units have constant term one. The exterior
area theorem for $`1/f(1/z)`$ and for the reciprocal of the odd
univalent function $`z c(z^2)`$ at $`1/z`$ gives

```math
 \sum_{j\ge1} j |B_j|^2\le1,\qquad
 \sum_{j\ge1}(2j-1)|e_j|^2\le\delta .
\tag{2}
```

Indeed the first nonconstant coefficient of $`1/c`$ is $`-A`$, so in
the second sum we have $`(1-A)^2+1-A^2=\delta`$ as an upper bound.
We also use the [Robertson inequality proved by de Branges](https://doi.org/10.1007/BF02392821),

```math
 \sum_{j=0}^{m-1}|[z^j]c|^2\le m .
\tag{3}
```

For Loewner calculations use the [common radial convention and slit
approximation](inverse.md#the-common-loewner-parametrization). Thus

```math
 s\,\partial_s w_s=w_s\frac{1-\lambda_s w_s}{1+\lambda_s w_s},
\quad w_1=z,\quad |\lambda_s|=1,\quad
 f=\lim_{s\downarrow0}w_s/s,\qquad
 \int_0^1|1-\lambda_s|^2\,ds=\delta .
```

Each $`w_s`$ is a univalent disk self-map with derivative $`s`$ at
zero. We can normalize the rotations of the slit approximants as
above. The coefficient bounds pass to locally uniform limits.

Since $`\partial_s(s/w_s)=2\lambda_s/(1+\lambda_s w_s)`$ and
$`[z^2](w_s/s)=2\int_s^1\lambda_t\,dt`$, we obtain

```math
 B_1=2\int_0^1 s\lambda_s^2\,ds,\qquad
 B_2=4\int_0^1 s\lambda_s^2\int_s^1\lambda_t\,dt\,ds
       -2\int_0^1 s^2\lambda_s^3\,ds .
```

The inequality $`1-\Re(\lambda^j)\le j^2 |1-\lambda|^2/2`$ on the
unit circle gives $`1-\Re B_1\le4\delta`$ and $`\Re B_2\le9\delta`$.
For the latter, the first integral with its prefactor has modulus
at most $`2/3`$. By (2), $`|B_2|^2\le(1-|B_1|^2)/2\le4\delta`$.

- At $`n=3`$, $`J_3=a_2^2+B_1`$ has modulus at most five.
- At $`n=4`$, $`J_4=16A^3+B_2`$. Its squared modulus is at most
  $`256A^6+(288A^3+4)\delta\le256`$, since
  $`256(1-A^6)=128\delta\sum_{j=0}^5 A^j`$.
- At $`n=5`$, multiplication of the reciprocal series gives
  $`J_5=3a_2^2 a_3-B_1^2+B_3`$. When $`A\le19/20`$, this has
  modulus at most $`36(19/20)^2+2\lt35`$.

## 2. A real coefficient bound for the reciprocal square root

For $`N\ge4`$, fix $`0\lt\rho\lt1`$ and define

```math
 H=1+3\rho^2-\frac83\rho^2(1-\rho^2),\qquad
 C_N^2=\frac{\rho^{3-2N}H}{8(1-\rho)^2(1-\rho^2)^2}.
```

We claim

```math
 |\Re e_N|\le (N-1/2+C_N)\delta .
\tag{4}
```

For the calculation put

```math
 Y_r=K(w_r)/r,\quad W_r=\frac{w_r}{r(1+\lambda_r w_r)^2},
\quad P_r=\frac{1-w_r}{1+\lambda_r w_r},\quad
 Z_s(Y)=\frac{Y}{1+4sY}.
```

For $`0\le s\le r`$, the maps $`Y_r,W_r,Z_s(Y_r)`$ are normalized
univalent. The possible pole of the last transform is omitted because
$`K`$ omits the ray $`(-\infty,-1/4]`$. Put a dot for differentiation
in the direction of decreasing $`r`$. The radial equation gives

```math
 \dot Y_r=2(\lambda_r-1)Y_r^2P_r,\qquad
 \frac{d}{d(-r)}\sqrt{z/Y_r}=-z(\lambda_r-1)\sqrt{W_r/z}.
```

The reciprocal square root on the left starts at $`1-z`$ and ends at
$`1/c`$. To evaluate $`e_N`$, split the coefficient at $`N-1`$ of
$`\sqrt{W_s/z}`$ using

```math
 \sqrt{W_s/z}-\sqrt{Z_s(Y_s)/z}
 =(1-\lambda_s)\frac{w_s}{1+w_s}\sqrt{W_s/z}.
```

The positive-index coefficients of $`w_s/(1+w_s)`$ have modulus at
most one by the positive real part of $`(1-w_s)/(1+w_s)`$. For a
function with positive real part and constant one, each nonconstant
coefficient has modulus at most two by integrating its real part
on circles. By (3) and Cauchy–Schwarz the contribution of this
difference to $`|e_N|`$ is at most $`(N-1)\delta`$.

Next,

```math
 \sqrt{Z_s(Y_s)/z}
 =\sqrt{Z_s(K)/z}
 +\int_s^1(\lambda_r-1)\frac{Z_s(Y_r)^{3/2}}{\sqrt z}\,P_r\,dr .
\tag{5}
```

This follows by differentiating with $`s`$ fixed. Fractional powers
here mean $`Z^{3/2}/\sqrt z=Z\sqrt{Z/z}`$. The first term on the right
of (5) is $`(1-2(1-2s)z+z^2)^{-1/2}`$. Its coefficients are real of
modulus at most one, by factoring into the two conjugate linear
factors and using the binomial series. Its contribution to
$`|\Re e_N|`$ is at most $`\delta/2`$ since
$`\Re(1-\lambda_s)=|1-\lambda_s|^2/2`$.

### Integrating the moving pole

We bound the remaining double integral. Fix $`|z|=\rho`$, set
$`w=w_r(z)`$, $`u=|w|`$, $`M=\rho/(1-\rho)^2`$. Then

```math
 \int_0^r |Z_s(Y_r)|^2\,ds
 \le \frac{u^2}{r(1-u^2)^2}\le\frac M4 .
\tag{6}
```

To see the first inequality, the reciprocal denominator is
$`1/Z_s(Y_r)=r(w^{-1}+w-2)+4s`$. Its imaginary part has modulus
$`y=r(1-u^2)|\sin\theta|/u`$ for $`w=u e^{i\theta}`$. For $`y>0`$
the integral is the absolute change of argument of the denominator
divided by $`4y`$. The ratio of its endpoint values is
$`((1+w)/(1-w))^2`$, so the change in absolute value is
$`2\arctan(2u|\sin\theta|/(1-u^2))`$. Bound the arctangent by its
argument and use continuity at $`y=0`$. For the second inequality
use $`u/(1-u)^2\le rM`$, by the growth theorem applied to a rotation
of Koebe composed with $`w_r`$ and normalized by $`r`$. Finally
$`u/(1+u)^2\le1/4`$.

Write $`\int_{\rho}`$ for normalized angular integration on that
circle and $`h_s=|1-\lambda_s|`$. By (3) and Abel summation,
$`\int_{\rho}|Z_s(Y_r)|\le\rho/(1-\rho^2)`$. The coefficient at
one of $`P_r`$ has modulus at most $`2r`$. Every higher coefficient
has modulus at most two by the same positive-real-part argument
applied to $`w_r/(1+\lambda_r w_r)`$. Hence Parseval gives

```math
 \int_0^1 \int_{\rho}|P_r|^2\,dr
 \le 1+\frac43\rho^2+\frac{4\rho^4}{1-\rho^2}
 =\frac H{1-\rho^2}.
```

In the integral over $`s\le r`$ and the angle, use Cauchy–Schwarz
on $`h_s |Z_s|^{1/2}`$ and $`|Z_s P_r|`$, where $`Z_s=Z_s(Y_r)`$.
Cauchy's coefficient formula and (6) bound the absolute contribution
from the integral term of (5) by

```math
 \rho^{1/2-N}
 \sqrt{\frac{\rho M}{4(1-\rho^2)}}
 \int_0^1 h_r\sqrt{\int_0^r h_s^2\,ds}
             \sqrt{\int_{\rho}|P_r|^2}\,dr
 \le C_N\delta .
```

The last step uses Cauchy–Schwarz and
$`\int_0^1 h_r^2\int_0^r h_s^2\,ds\,dr=\delta^2/2`$.
These bounds justify the coefficient integrations and prove (4).

## 3. Comparing losses in the two terms

Fix $`n\ge5`$, put $`N=n-1`$ and take an arbitrary unit complex number
$`\zeta`$. Write $`d(v)=1-\Re v`$ on the closed unit disk,
$`u_j=a_j/j`$ and $`d_j=j d(\zeta u_j)`$. The desired estimate is
equivalent to proving, for all such $`\zeta`$,

```math
 d_n\le F,\qquad
 F=W\delta+2A\sum_{i=1}^{n-1} i(n-i)d(\zeta u_i u_{n-i}).
\tag{7}
```

Indeed $`F=2W-\Re(\zeta a_2[z^n]f^2)`$. If $`W\delta\ge2n`$
we are done. In view also of the case $`n=5`$ in Section 1, we may
assume $`\delta\le D`$ and $`A\ge a`$, where

```math
 D=\begin{cases}1/10& n=5,\\12/(n^2-1)& n\ge6,\end{cases}
 \qquad a=1-D/2,\qquad
 L=\begin{cases}6a& n=6,\\12a& n\ne6.\end{cases}
```

In particular $`4a>3`$ and $`L>1`$. Since $`a_3=4A^2-B_1`$,
$`d(u_3)\le4\delta/3`$. Define

```math
 T=\frac43(n-3)\frac L{L-1}+\mathbf 1_{\{n=5\}} .
```

We claim

```math
 F\ge (W+4a(n-2)-T)\delta+4a\,d_{n-1}+d_{n-3}.
\tag{8}
```

Use $`d(v)\le Ld(vw)+L d(w)/(L-1)`$ for $`|v|,|w|\le1`$.
On the circle this is the weighted square of
$`|1-v|\le|1-vw|+|1-w|`$. For disk arguments take independent unit
random variables with those means and average.

The two end terms in (7) give $`4A d_{n-1}`$. The two terms with
a part equal to two give exactly
$`4A(n-2)\delta+8A^2d_{n-2}`$ since $`u_2=A`$.
For $`n\ge6`$, the terms with a part equal to three are distinct
from the preceding terms. Their total is at least
$`L(n-3)d(\zeta u_{n-3}u_3)`$, allowing for a single term at $`n=6`$.
Apply the comparison rule with $`v=\zeta u_{n-3}`$ and $`w=u_3`$.
For $`n=5`$, use instead $`d_2=\delta+2A d(\zeta)`$ and apply the rule
with $`v=\zeta`$ and $`w=u_3`$. Now $`2AL d(\zeta u_3)\le8A^2d_3`$,
which uses the second summand from the part-two terms. This proves
(8) without counting the pair $`2,3`$ twice.

## 4. The third difference

The identity
$`(1-z)^3 c^2=1-z-2e+3e^2 c-e^3 c^2`$
follows by cubing $`1/c-e`$. Thus

```math
 d_n=3d_{n-1}-3d_{n-2}+d_{n-3}
      +\Re\left(\zeta [z^N](2e-3e^2 c+e^3 c^2)\right).
\tag{9}
```

For the nonlinear terms, put

```math
 V^2=\sum_{\substack{i,j,k\ge1\\i+j+k\le N}}
 \frac{(N+1-i-j-k)^2}{(2i-1)(2j-1)(2k-1)}.
```

By (2), (3) and Cauchy–Schwarz,

```math
 |[z^N]e^2 c|\le \delta\sqrt{N-1},
 \qquad |[z^N]e^3 c^2|\le \delta^{3/2}V.
```

Indeed the squared weights for each $`[z^{N-l}]c`$ in the first
estimate sum to
$`\sum_{i=1}^{l-1}1/((2i-1)(2l-2i-1))
 =(l-1)^{-1}\sum_{i=1}^{l-1}1/(2i-1)\le1`$.
The second estimate uses $`|[z^m]c^2|\le m+1`$.

For the phase in the linear term put

```math
 U^2=\frac1{N^2}\sum_{j=1}^{N-1}
 \frac{(N-j)^2(N-j+1)^2}{2j-1}.
```

The identity
$`c^2-(1-z)^{-2}=-e(c^2/(1-z)+c/(1-z)^2)`$
gives $`|1-u_N|\le U\sqrt\delta`$ by (2). Each of the two series
in parentheses has its coefficient of index $`m`$ bounded by
$`(m+1)(m+2)/2`$ in modulus. For the second series use (3) and
Cauchy–Schwarz to bound each prefix sum of $`c`$ by its length.
Consequently

```math
 |1-\zeta|\le |1-\zeta u_N|+|1-u_N|
 \le \sqrt{2d_N/N}+U\sqrt\delta .
```

Use (4) and $`|e_N|\le\sqrt{\delta/(2N-1)}`$ from (2).
Absorbing the term with $`\sqrt{d_N}`$ by the square inequality gives

```math
 2\Re(\zeta e_N)
 \le (4a-3)d_N+
 \left(2N-1+2C_N+\frac{2U}{\sqrt{2N-1}}
       +\frac{2}{(4a-3)N(2N-1)}\right)\delta .
```

Dropping $`-3d_{n-2}\le0`$ from (9) and comparing with (8), it
therefore suffices to prove

```math
 2N-1+2C_N+\frac{2U}{\sqrt{2N-1}}+
 \frac{2}{(4a-3)N(2N-1)}+3\sqrt{N-1}+\sqrt D\,V+T
 \lt W+4a(n-2).
\tag{10}
```

## 5. Constants

Take $`\rho=(2N-3)/(2N+1)`$. For $`n\ge20`$ we have
$`\rho^{3/2-N}\le\exp(2)\lt8`$ and $`H\le(1+\rho)^2`$. Thus
$`2C_N\le\sqrt2(N+1/2)^2\lt3n^2/2`$.
Dropping the denominators in the sums defining $`U,V`$ gives
$`U\le N^{3/2}`$, $`V\le N^{5/2}`$. Also $`\sqrt D\le4/n`$,
$`T\le2n`$ and the rational term with $`4a-3`$ is less than one.
The left side of (10) is at most

```math
 \frac32 n^2 + 4 n^{3/2}+6n+3\sqrt n\lt 3n^2\lt W
```

by division by $`n^2`$ and comparison at $`n=20`$.

For $`5\le n\le19`$ all radicands in (10) are rational. The
[finite check](check_quadratic.py) replaces each square root of
$`x`$ by $`(1+\lfloor\sqrt{\lfloor10^6 x\rfloor}\rfloor)/1000`$
and compares rationals. For example, at $`n=5`$ the resulting
upper bound is $`351958/11375`$ against $`157/5`$. All fifteen
comparisons are strict. This proves (10), hence (7) and (1).

The verification is a written proof with rational arithmetic checks.
No independent review or Lean verification is claimed.
