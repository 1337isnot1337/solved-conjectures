# The sharp inverse bound

[Goodman project](README.md) · [Linear threshold](linear.md)

## The common Loewner parametrization

By the classical radial slit representation and density theorem
([one formulation](https://arxiv.org/pdf/nlin/0412016#page=4), equations
(4) and (5) and the accompanying text), it suffices to work with

```math
s\,\partial_s w_s=w_s\frac{1-\lambda_s w_s}{1+\lambda_s w_s},
\quad w_1=z,\quad |\lambda_s|=1,\qquad
f=\lim_{s\downarrow0}w_s/s.
```

Here $`s=e^{-t}`$ and the minus sign in the driving direction is
absorbed into $`\lambda_s`$. Each $`w_s`$ is a univalent self-map of the
disk with derivative $`s`$ at zero. The estimates involve only finitely
many coefficients. They pass to locally uniform limits. If necessary
one can rotate the approximants and use compactness of the rotations.
Here $`a_2=[z^2] f`$ and $`K=z/(1-z)^2`$.

The differential equation gives

```math
a_2=2\int_0^1\lambda_s\,ds,\qquad
2-\Re a_2=\int_0^1|1-\lambda_s|^2\,ds.
```

## A positive integral representation

Write $`x=1-s`$ and $`h_x(v)=-w_s^{-1}(-sv)`$ near zero. Differentiation
of the inverse identity gives

```math
\partial_x h_x=\frac{2\lambda_s v^2}{1-\lambda_s sv}\,h_x',
\qquad h_0(v)=v.
```

The same transport equation holds for $`h_x^\alpha`$ for any $`\alpha>0`$,
understood as $`v^\alpha(h_x/v)^\alpha`$ with unit constant in the
parentheses. Thus $`d_l(x)=[v^l](h_x/v)^\alpha`$ satisfies $`d_0=1`$ and

```math
d_l'(x)=2\sum_{i=0}^{l-1}(\alpha+i)(1-x)^{l-i-1}
                \lambda_{1-x}^{l-i}d_i(x),\qquad d_l(0)=0\quad(l>0).
```

The coefficient at the endpoint is $`[v^l](-f^{-1}(-v)/v)^\alpha`$.
Replacing all directions by $`1`$ gives $`f=K`$. If
$`H=-K^{-1}(-v)`$, then $`H=v(1+H)^2`$. Lagrange inversion applied to
$`(1+H)^{2\alpha}`$ gives the endpoint majorant

```math
B_l(\alpha)=\frac{\alpha}{\alpha+l}\binom{2\alpha+2l}{l}.
```

The recurrence has nonnegative weights apart from the phase factors.
In particular, for integers $`p\ge k\ge1`$,

```math
 \left|[v^p](-f^{-1}(-v))^k\right|
 \le [v^p]H^k=\frac{k}{p}\binom{2p}{p-k}.
```
