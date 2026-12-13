# A low-moment bound for the ten-vertex ladder

This is a partial answer to [Green's Problem 12, page 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9).
It complements the [large-moment bound](MOMENT.md) and the
[spectral criterion](SPECTRAL.md). The full problem remains open.

Let $A$ be a nonempty subset of a finite abelian group of order $N$,
with density $p$. Put $f=1_A/p$. Use uniform measures and normalized
Fourier coefficients. Let $L$ count labelled tuples
$`(x_1,\ldots,x_5,y_1,\ldots,y_5)`$ with all fifteen sums
$`x_i+y_j\in A`$ for $`j=i,i+1,i+2`$ cyclically. Define

```math
\begin{aligned}
 r(h)&=\mathbb E_t f(t) f(t+h),
 \\ x&=\mathbb E r^2-1
      =\sum_{\chi\ne1}|\widehat f(\chi)|^4 ,
 \\ d&=\mathbb E r^3-1,\qquad
 z=\sum_{\chi\ne1}|\widehat f(\chi)|^6 .
\end{aligned}
```

In the earlier notation $x=e-1$ and $d=M-1$.

**Theorem.** With these normalizations,

```math
 \frac{L}{p^{15}N^{10}}
 \ \ge\ 1+5\left(x+x^2+2z-\frac{\sqrt{3}}{2}d^2\right).
```

In particular Green's bound holds when
$`3d^4\le 4(x+x^2+2z)^2`$. The condition with $z$ omitted
uses just the second and third moments of the difference counts.
The [examples and checks](VARIANCE-CHECKS.md) give arbitrarily
sparse sets covered by this theorem outside both earlier tests.

## A pointwise inequality on a pentagon

Suppose $`h_i\ge-1`$ for indices modulo five.
Put $`v_i=h_i h_{i+2}`$. The terms of degrees four and five in
$`\prod_i(1+h_i)`$ satisfy

```math
 \sum_i v_i v_{i+1}+\prod_i h_i
 \ \ge\ -\frac{\sqrt{3}}2\sum_i v_i^2 .
```

Indeed, $`v_i v_{i+1}`$ is the product of the four $h$'s other
than $`h_{i+4}`$. If the full product is negative, choose any
negative factor $`h_{i+4}`$. The corresponding fourfold product
is positive. Together these two terms contribute
$`v_i v_{i+1}(1+h_{i+4})\ge0`$. Deleting them leaves the sum
of edge products on a five-vertex path. Its adjacency matrix has
least eigenvalue $`-\sqrt{3}`$, by the path eigenvalues
$`2\cos(j\pi/6)`$ for $`1\le j\le5`$. If the full product is
nonnegative, keep the entire cycle of edge products. The cycle
has least eigenvalue $`-2\cos(\pi/5)\gt-\sqrt{3}`$.
In either case the quadratic form counts each edge twice.

## Triple common neighbors

Write $`W(a,t)=f(a+t)`$. Row and column means are one.
Use independent uniform random variables unless otherwise indicated.
Set

```math
\begin{aligned}
 P(a,b)&=\mathbb E_t W(a,t)W(b,t)=r(b-a),\qquad g=P-1,
 \\ R(a,b,c)&=\mathbb E_t W(a,t)W(b,t)W(c,t),\qquad H=R-1 .
\end{aligned}
```

Both kernels are symmetric in their row arguments. Integrating a
single argument of $H$ gives $g$. Each one-argument marginal of $g$
is zero. In particular, $`\mathbb E H=0`$. Squaring $R$ introduces
two column variables and integrating the three rows gives
$`\mathbb E R^2=\mathbb E r^3`$. Hence $`\mathbb E H^2=d`$.
This second moment is still $d$ conditional on any one row, by
simultaneous translation.

On five independent rows $`a_i`$, put
$`h_i=H(a_i,a_{i+1},a_{i+2})`$. Integrating Green's five columns
gives $`L/(p^{15}N^{10})=\mathbb E\prod_i(1+h_i)`$.
The two triples in $`v_i=h_i h_{i+2}`$ meet in just one row.
Conditional on that row they are independent. Thus
$`\mathbb E v_i=0`$ and $`\mathbb E v_i^2=d^2`$.
For adjacent triples the two shared rows instead give
$`\mathbb E h_i h_{i+1}=\mathbb E g^2=x`$.

## The two cubic terms

Each of the two types occurs five times. For three consecutive
triples, integrating the two outer rows gives

```math
\begin{aligned}
 \mathbb E h_0h_1h_2
 &=\mathbb E_{a,b,c} g(a,b) H(a,b,c)g(b,c)
 \\ &=\mathbb E_{b,t} W(b,t)
       \left(\mathbb E_a g(a,b)W(a,t)\right)^2
 \ \ge\ x^2 .
\end{aligned}
```

Here the subtracted constant of $H$ integrates to zero. The last
step is Jensen under the probability law weighted by $`W(b,t)`$.
The inner function has mean $`\mathbb E gP=x`$ under this law.

For the other type put $G=W-1$. Integrating the row appearing only
in the third triple leaves $`g(a,d')=\mathbb E_u G(a,u)G(d',u)`$
between the two end rows. Consequently

```math
 \mathbb E h_0h_1h_3
 =\mathbb E_{b,c,u}
   \left(\mathbb E_a H(a,b,c)G(a,u)\right)^2 .
```

For fixed $u$ the inner function of $b,c$ has mean zero. Its
projections onto functions of $b$ and functions of $c$ are
$`J(b,u)=\mathbb E_a g(a,b)G(a,u)`$ and $`J(c,u)`$.
These mean-zero projections are orthogonal, so the displayed
quantity is at least $`2\mathbb E J^2=2z`$.
Indeed $g$ is the kernel of $`GG^*`$ with the uniform measures,
and $J$ is the kernel of $`GG^*G`$. The singular values of $G$ are
the absolute values of the nonconstant Fourier coefficients of $f$,
with zero for the constant mode.

Combining the constant, linear, quadratic and cubic terms with
the pointwise inequality proves the theorem.
