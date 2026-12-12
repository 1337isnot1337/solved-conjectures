# The dimension of a constant-volume product

The key point is that the vertices move **independently**. A single rigid motion would give just one parameter. Here every choice of one parameter per vertex must give the same positive volume.

## Theorem

Let $`x_i:I_i\to\mathbb R^d`$ be nonconstant real analytic arcs on open intervals, for $`1\le i\le r`$, with $`r\ge2`$. Write $`x_i=x_i(t_i)`$. Suppose one of the following holds on the product of the intervals.

* The simplex on the $r$ points has constant positive $`(r-1)`$-volume.
* The simplex on the $r$ points and a fixed origin has constant positive $r$-volume.

Then $`d\ge2r`$. Both thresholds are attained by choosing one circle in each of $r$ mutually orthogonal two-planes, all centered at the origin.

## 1. Reciprocal vectors

Let $X$ have columns $x_i$. Use the coefficient space $`H=\mathbf 1^\perp\subset\mathbb R^r`$ in the first case and $`H=\mathbb R^r`$ in the second. Let $Q$ have orthonormal columns spanning $H$. Define

```math
L=XQ,\qquad M=L^T L,\qquad D=\det M,\qquad
Y=LM^{-1} Q^T,\qquad B=Y^T Y=QM^{-1} Q^T .
```

In either case $D$ is a fixed positive multiple of the squared volume. In the first case, using the basis $`e_j-e_r`$ for $`j\lt r`$ instead of an orthonormal basis multiplies the Gram determinant by $r$. Thus $M$ is invertible and $D$ is constant. The entries $`B_{ii}`$ are positive because $`Q^T e_i\ne0`$. In the first case $B$ has zero row sums.

Write $y_i$ for column $i$ of $Y$. The matrix $`XY^T=LM^{-1}L^T`$ projects orthogonally onto the moving space $`T=XH`$. Decompose the velocities by

```math
w_{ij}=x_i'\cdot y_j,\qquad
n_i=x_i'-\sum_j w_{ij}x_j\ \in T^\perp .
```

Each row of $W$ belongs to $H$. Write $`\partial_i=\partial/\partial t_i`$. Differentiation of the determinant gives $`2w_{ii}=\partial_i\log D=0`$. The other identities we need are

```math
\begin{aligned}
\partial_j y_i &= -w_{ji}y_j + B_{ji} n_j,
\\ \partial_j B_{ii} &= -2B_{ij}w_{ji},
\\ \partial_j w_{i\ell} &= -w_{ij}w_{j\ell}+B_{j\ell}(n_i\cdot n_j)
\qquad (j\ne i).
\end{aligned}
```

Indeed $`\partial_j L=x_j'e_j^T Q`$. In differentiating $Y$, the derivative of $L$ gives $`B_{ji}x_j'`$ in column $i$. The two terms from differentiating the inverse subtract $`B_{ji}XY^T x_j'`$ and $`w_{ji}y_j`$. The other formulas follow by dot products.

## 2. Two moving vertices

We show that for any distinct $i,j$,

```math
w_{ij}w_{ji}=0 .
```

First suppose that at least one other vertex is available, counting the fixed origin if present. Hold all other vertices fixed, take one of them as origin, and project away the linear span of the remaining fixed differences. Write $`u(s),v(t)`$ for the two projected moving points. Computing the volume by base and successive heights gives

```math
A(s)C(t)-(u(s)\cdot v(t))^2=c>0,
\qquad A=|u|^2,\quad C=|v|^2.
```

At least one of $A,C$ is constant. Otherwise restrict to intervals where both have nonvanishing derivative and the dot product is nonzero. Such intervals exist by analyticity and the identity. Use $`a=A(s), b=C(t)`$ as coordinates. Up to sign the dot product is $`\sqrt{ab-c}`$, while it is a sum of at most $d$ products of a function of $a$ and a function of $b$. All its $a$-derivatives at $a_0$ would therefore lie in one fixed space of functions of $b$ of dimension at most $d$. For orders $`m=0,1,\ldots`$ these derivatives are nonzero constant multiples of

```math
\sqrt{a_0 b-c}\left(\frac b{a_0 b-c}\right)^m .
```

They are linearly independent since the ratio is nonconstant on an interval.

The reciprocal vector $y_i$ is perpendicular to the differences of the vertices other than $i$ and pairs to one with the difference from any other vertex to $x_i$. This follows from $`Y^T X h=h`$ for $`h\in H`$, using the origin as needed. Thus its squared norm is the inverse squared height, which is $`C(t)/c`$ in this projection. Similarly $`B_{jj}=A(s)/c`$. Consequently $`(\partial_j B_{ii})(\partial_i B_{jj})=0`$ at every parameter tuple, even though the constant factor in the two-variable argument could depend on the fixed vertices.

By Section 1 this gives $`B_{ij}^2 w_{ij}w_{ji}=0`$. If $`B_{ij}`$ is not identically zero, analyticity gives the claim. If $`B_{ij}`$ vanishes identically, differentiating it in variables $i,j$ gives $`-B_{ii} w_{ij}=0`$ and $`-B_{jj} w_{ji}=0`$, respectively. The only case without a third vertex is the first case with $r=2$, where the zero row sums and zero diagonal of $W$ already give $W=0$.

## 3. Orthogonal normals and the order of dependence

For $`i\ne j`$, differentiating $`w_{ii}=0`$ in variable $j$ now yields $`B_{ji}(n_i\cdot n_j)=0`$. If $`B_{ji}`$ vanishes identically, so does $`w_{ij}`$ by Section 2, and differentiating $`w_{ij}=0`$ in variable $j$ gives $`B_{jj}(n_i\cdot n_j)=0`$. Thus, using analyticity in the first alternative as well, distinct normals are orthogonal. It follows that

```math
\partial_j w_{i\ell}=-w_{ij}w_{j\ell},\qquad
\partial_j n_i=-w_{ij} n_j \qquad (i\ne j).
```

The second identity follows by differentiating the velocity decomposition.

Draw an arrow $`i\to j`$ when $`w_{ij}`$ is not identically zero. There are no opposite arrows. Two successive arrows $`i\to j\to\ell`$ force $`i\to\ell`$ by the first identity, since a product of two nonzero analytic functions on the connected box cannot vanish identically. The relation is therefore a strict partial order.

No $n_i$ vanishes identically. At a sink it equals $`x_i'`$. If it vanished identically elsewhere, the second identity would propagate this along arrows to a sink. We can shrink the box so that all $r$ normals are nonzero. They are independent in $`T^\perp`$. This gives $`d\ge 2r`$ in the fixed-origin case and $`d\ge 2r-1`$ in the first case.

## 4. The last dimension

Suppose we are in the first case with $`d=2r-1`$. The normals form a basis of $`T^\perp`$. Since $`\partial_j |n_i|^2=0`$ for $`j\ne i`$, we can make $`|n_i|=1`$ by separate analytic changes of parameter, integrating the positive speed $`|n_i|`$. This rescales each row of $W$ by a nonzero factor and preserves the order.

Choose a source $i$. Then $`\partial_i n_j=0`$ for $`j\ne i`$. Differentiating orthonormality gives $`\partial_i n_i\in T`$. For any $`h\in H`$, differentiation of $`n_i\cdot Xh=0`$ gives

```math
(\partial_i n_i)\cdot Xh=-h_i\, n_i\cdot x_i'=-h_i .
```

Hence $`\partial_i n_i=-y_i`$. For every $`j\ne i`$, commuting mixed derivatives now gives

```math
-B_{ji} n_j=-\partial_j y_i
=\partial_j\partial_i n_i
=\partial_i(-w_{ij}n_j)
=-(\partial_i w_{ij})n_j .
```

It follows that $`B_{ji}=\partial_i w_{ij}`$. Summed over $`j\ne i`$, the left side is $`-B_{ii}\lt0`$ and the right side is zero. This contradiction proves the theorem.
