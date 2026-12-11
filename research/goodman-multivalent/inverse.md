# Quantitative control of the inverse coefficients

These estimates are used in the [large-index theorem](large-indices.md).
Let $`f(z)=z+\sum_{j\ge2}a_jz^j`$ be univalent in the disk. Rotate it so
that $`a_2\ge0`$ is real and put $`\delta=2-a_2`$. Write $`K(z)=z/(1-z)^2`$.
For $`1\le k\le j`$ put

```math
D_j=\frac{k}{j}\binom{2j}{j-k},
\qquad \xi_j=\frac{(-1)^{j-k}[v^j](f^{-1}(v))^k}{D_j}.
```

The following three bounds will be useful. The last one controls the
modulus even when the phase is chosen after seeing the coefficient.

```math
\begin{aligned}
|\xi_j|&\le 1,
\\ 1-\Re\xi_j&\le \tfrac12(j-k)^3\delta,
\\ 1-|\xi_j|&\ge\frac{j-k}{32j}\delta .
\end{aligned}
```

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
The bounds involving $`2-\Re a_2`$ in this note and in the
[square-root estimate](root-estimate.md) also hold before rotation
except for the last modulus bound above, which uses $`a_2\ge0`$.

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
In particular $`B_{j-k}(k)=D_j`$ gives the first bound.

For clarity, every path in the iterated integral has positive step
lengths $`r_1,\ldots,r_q`$ summing to $`l`$. Its ordered integration variables
are $`0\lt x_1<\cdots\lt x_q<1`$. Apart from a positive constant its weight
is $`\prod_i(1-x_i)^{r_i-1}`$ and its phase is
$`\prod_i\lambda_{1-x_i}^{r_i}`$. After normalization, the joint law on this
path can be obtained from $`l`$ independent uniforms. For each $`x_i`$ add
$`r_i-1`$ extra uniforms required to exceed it and condition on these
inequalities and the ordering of the $`x_i`$. These conditions only
restrict the permutation of ranks, independent of the order statistics.
Thus each $`x_i`$ has density at most $`l`$, since the sum of the densities
of the $`l`$ order statistics is $`l`$.

By telescoping on the unit circle and Cauchy–Schwarz,

```math
1-\Re\prod_i\lambda_{1-x_i}^{r_i}
\le\frac l2\sum_i r_i|1-\lambda_{1-x_i}|^2 .
```

Averaging first on each path and then over paths, with their positive
weights divided by $`B_l(\alpha)`$, proves the second bound.

## Splitting off a half power

Let $`l=j-k\ge1`$. Factor the inverse power as the product of the
powers with exponents $`1/2`$ and $`k-1/2`$. Their majorants convolve to
$`D_j`$. The term of index one in the first factor has modulus
$`a_2/2=1-\delta/2`$ and its majorant is $`1`$. Keeping just this loss gives

```math
1-|\xi_j|\ge\frac{\delta}2\frac{B_{l-1}(k-1/2)}{D_j}.
```

The ratio equals

```math
\frac{k-1/2}{k}\,\frac{2j}{2j-3}\,
 \frac{(j-k)(j+k)(j+k-1)}{(2j)(2j-1)(2j-2)}
\ge \frac{j-k}{16j}.
```

This proves the assertion, including $`k=1`$. For $`j=k`$ the three
bounds are immediate.
