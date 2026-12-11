# Infinitesimal changes of driving direction at Koebe

This separate necessary test holds also below the cutoffs in the
[large-index theorem](large-indices.md). Use its notation and fix
$`n>p\ge2`$, $`1\le k\le p`$. Consider the real functional

```math
 J(f)=\Re\left((-1)^{p-k}[z^n]\sum_{j=k}^p
      [v^j](f^{-1}(v))^k\, f(z)^j\right).
```

At $`K`$ the complex quantity inside the real part is $`C_p>0`$, so the
modulus has the same first variation as $`J`$.

## An outer variation

Let $`y=K(z)`$ and perturb $`f=K`$ by postcomposition with

```math
 T_\varepsilon(y)=y+\varepsilon V(y)+O(\varepsilon^2),\qquad
 V(y)=\frac{y^2}{1+4t y},\quad 0\le t\le1.
```

This calculation uses only coefficients. The postcomposition by itself
need not preserve univalence. Write $`\Pi`$ for Taylor truncation through
degree $`p`$ and $`g(y)=(K^{-1}(y))^k`$. The polynomial expression before
evaluation at $`y=K(z)`$ is $`\Pi(g\circ T_\varepsilon^{-1})\circ T_\varepsilon`$.
Its linear variation is

```math
 V(\Pi g)'-\Pi(Vg')=(1-\Pi)(V(\Pi g)').
```

Expand the geometric series in $`V`$. For the term $`y^j`$ of $`g`$,
$`j\le p`$, retaining just degrees above $`p`$ gives
$`j(-4t)^{p-j} y^{p+1}/(1+4ty)`$ times that coefficient. By the formula
for $`D_j`$ at $`K`$ the differential of $`J`$ is therefore

```math
 A(t)B(t),\quad
 A(t)=[z^n]\frac{K^{p+1}}{1+4tK},\qquad
 B(t)=\sum_{j=k}^p j D_j(4t)^{p-j}.
```

This product is strictly positive. Indeed $`B(t)\ge pD_p`$. For
$`x=1-2t`$, $`A(t)`$ is the coefficient at $`m=n-p-1`$ of

```math
 \frac{1}{(1-z)^{2p-2}}\,
 \frac{1}{(1-z)^2(1-2xz+z^2)} .
```

The coefficient at $`l\ge0`$ of the second factor is
$`(l+2-U_{l+1}(x))/(2(1-x))`$ for $`x\ne1`$, by multiplying power series.
Here $`U_j(\cos\theta)=\sin((j+1)\theta)/\sin\theta`$ is extended by
continuity. Its modulus is at most $`j+1`$ by the geometric sum. Thus
the factor has nonnegative coefficients, including for $`x=1`$ by
continuity. Its constant term is one, so
$`A(t)\ge\binom{n+p-4}{2p-3}`$.

## Application to a short change in the Loewner evolution

Use the [radial equation](inverse.md) with $`\lambda_s=1`$ except for
$`s_0-\varepsilon\lt s\lt s_0`$, where $`\lambda_s=\lambda`$ is any fixed unit
number other than $`1`$ and $`0\lt s_0\le1`$. This gives a univalent function.
In fact $`Y_s=K(w_s)/s`$ is constant outside that interval and each
constant-direction flow is a rotation of the usual Koebe slit flow.
On the interval its derivative in the direction of decreasing $`s`$ is

```math
 2(\lambda-1)Y_s^2\frac{1-w_s}{1+\lambda w_s}.
```

To first order evaluate this at $`Y_s=y`$, $`w_s=K^{-1}(s_0 y)`$.
Only the real parts of coefficients contribute to the differential of
$`J`$ at $`K`$. For real $`y`$ near zero, rationalizing the denominator shows

```math
 \Re\left(2(\lambda-1)y^2\frac{1-w_s}{1+\lambda w_s}\right)
 =-2(1-\Re\lambda)\frac{y^2}{1+4t y},\qquad
 t=s_0(1+\Re\lambda)/2 .
```

Hence the derivative with respect to the length of that interval is
$`-2(1-\Re\lambda) A(t) B(t)<0`$. This excludes an improving variation
of this particular kind. The derivative degenerates as $`\lambda\to1`$,
so this does not establish local maximality for arbitrary small
changes of the driving function.
