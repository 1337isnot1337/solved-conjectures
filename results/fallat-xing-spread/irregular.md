# What an irregular block costs

In this note a block $`K`$ is a symmetric binary mask on a subset of the $`n`$ vertices, each of mass $`1/n`$. It acts by summation with this mass, so the ordinary matrix of the operator is the mask divided by $`n`$. Integrals and inner products use these same weights, without renormalizing the subset. Write $`L`$ for its mass and $`\mathbf1`$ for the constant function on it. Let

```math
\rho=\lambda_{\max}(K),\quad h=\langle \mathbf1,K\mathbf1\rangle,\quad
D=h-\rho^2,\quad \Delta=\max_i (K\mathbf1)_i .
```

Thus $`D`$ is the sum of squares of all eigenvalues other than one Perron eigenvalue, by binarity. For $`0<\delta\le.163`$ put

```math
U(K)=\langle\mathbf1,K(I+\delta K)^{-1}\mathbf1\rangle,\qquad
U_c(b)=\frac{b^2}{1+\delta b} .
```

The subscript denotes a complete block of mass $`b`$, allowing arbitrary isolated vertices. The corresponding quantities for $`t>\rho`$ are

```math
w(K)=\langle\mathbf1,K(tI-K)^{-1}\mathbf1\rangle,\qquad
w_c(b)=\frac{b^2}{t-b}\quad (0\le b\lt t).
```

We prove two estimates needed to keep the integer rounding loss in the [near-one proof](near-one.md).

## Resolvent bounds

For any nonempty mask choose a nonnegative unit Perron function $`f`$, put $`W=\langle\mathbf1,f\rangle^2`$ and $`R=\mathbf1-\rho f/\sqrt W`$. By $`K_{ij}\le1`$ we have $`W\ge\rho`$ and $`\rho f\le\sqrt W`$ pointwise, so $`R\ge0`$. Here $`K_{ij}`$ denotes the kernel value. Also $`\langle R,K\mathbf1\rangle=D`$.

The vector $`a=(I+\delta K)^{-1}\mathbf1`$ satisfies $`1-\delta\Delta\le a_i\le1`$. Indeed $`a\mapsto\mathbf1-\delta Ka`$ is a contraction on the unit cube in the sup norm. Consequently

```math
U(K)-U_c(\rho)=\langle R,Ka\rangle\ge (1-\delta\Delta)D . \tag{1}
```

For $`t>\rho`$, nonnegativity of the resolvent series gives $`w(K)\ge w_c(\rho)`$ by the same projection. For an upper bound, expand the first term of the series to obtain

```math
0\le w(K)-w_c(\rho)
=\frac{D}{t}+\frac1t\langle R,K^2(tI-K)^{-1}\mathbf1\rangle
\le \frac{D}{t}\left(1+\frac{\Delta}{t-\rho}\right).
\tag{2}
```

In the eigenbasis containing $`f`$, the products of coordinates of $`R`$ and $`\mathbf1`$ are $`W-\rho`$ on $`f`$ and squares elsewhere. Hence the inner product is at most $`\langle R,K^2\mathbf1\rangle/(t-\rho)`$, and $`K^2\mathbf1\le\Delta K\mathbf1`$. For a zero mask all comparisons are immediate.

We also need a bound on the largest degree. If $`D<\rho^2`$ then

```math
\Delta\le \rho+\frac{\rho D}{\rho^2-D}+nD . \tag{3}
```

In fact $`0\le\langle R,KR\rangle=h-2\rho^2+\rho^3/W`$ gives $`W\le\rho^3/(\rho^2-D)`$. The squared norm of row $`i`$ as a function is its degree, and equals $`\rho^2 f_i^2`$ plus the sum of $`\mu_j^2 f_{j,i}^2`$ for the remaining orthonormal eigenfunctions. The first term is at most $`W`$ and $`f_{j,i}^2\le n`$, giving (3).

## A discrete lower bound

Assume all looped vertices form a clique, all unlooped vertices are mutually nonadjacent and the active part (vertices of positive degree) has a vertex adjacent to every active vertex, itself included. If it has at least five vertices and contains a vertex without a loop, then

```math
n^2D\ge.68 . \tag{4}
```

This assertion uses only principal submatrices of the unscaled mask. With two unlooped vertices that have no edge between them, their submatrix with the universal vertex has eigenvalue $`-1`$. Thus if just one vertex has no loop, either it meets every looped vertex or it meets some and misses some. In the first case use it and four looped vertices, getting eigenvalue $`2-2\sqrt2`$. In the second take one neighbor and one nonneighbor among the looped vertices with it. The characteristic polynomial $`X^3-2X^2-X+1`$ has a root below $`-3/4`$ and two above $`1/2`$, by its signs at $`-3/4,1/2,1,3`$. Interlacing bounds the sum of the nonleading squares in each case, proving (4).

## The secondary block

Assume $`n\ge21`$, and use the hypotheses and notation of the [localization lemma](two-cliques.md). Let $`K`$ have mass $`L\le1-p`$ and the structure in (4). Suppose $`\rho<t`$ and $`w(K)=w_c(q)`$. If its active part is not complete, we claim

```math
n^2\big(U(K)-U_c(q)\big)>.514(1-u^2),\qquad u=2n\sqrt V<1 .
\tag{5}
```

In this application either the active part is complete or it contains an unlooped vertex. The active mass is at least $`q`$ by comparing the nonnegative resolvent series with the complete mask on those vertices when the active mass is below $`t`$. Since $`q>.21`$, there are at least five active vertices, so $`G=n^2D\ge.68`$.

By (2), $`\rho\le q`$. Subtract the two fractions $`w_c(q),w_c(\rho)`$ in (2) and cancel $`t-\rho`$. This gives

```math
q^2-\rho^2\le C D,\qquad
C=\frac{t-q}{t}\,\frac{t-\rho+\Delta}{t-q\rho/(q+\rho)}.
```

Since $`U_c(q)-U_c(\rho)\le q^2-\rho^2`$, the left side of (5) is at least $`G(1-\delta\Delta-C)`$ by (1). Recall that $`t>.225`$, $`t-q\le1.08\sqrt V<.026u`$ when $`u>0`$, $`q>.21`$, $`p<.293`$ and $`1-p<.784`$.

First let $`G\ge2`$. Replace $`\Delta`$ in $`C`$ by $`1-p`$. The resulting fraction increases with $`\rho`$ on $`[0,q]`$. The derivative has the sign of

```math
q^2(1-p)-2tq\rho+(q-t)\rho^2
\ge q^2(1-p-3t+q)>0
```

using $`t\le p`$. Evaluating at $`\rho=q`$ gives

```math
C\le\frac{2\cdot.026u(.784+.026)}{.225^2}<.84u .
```

We have $`1-\delta\Delta>.87`$ and $`2(.87-.84u)>.514(1-u^2)`$ on $`[0,1]`$.

Now let $`G<2`$. The spectral bound $`w_c(q)=w(K)\le L\rho/(t-\rho)`$ implies

```math
\rho\ge\frac{tq^2}{q^2+L(t-q)}
\ge\frac{.225\cdot .21^2}{.21^2+.784\cdot .026}>.15 .
```

By (3) and $`D<2/n^2`$ we obtain

```math
\Delta<.293+\frac{.15\cdot2}{21^2\cdot .15^2-2}+\frac{2}{21}<.43 .
```

Finally $`t-\rho\le t-q\rho/(q+\rho)`$ and $`t-q\rho/(q+\rho)\ge t/2`$, so

```math
C\le\frac{.026u}{.225}\left(1+\frac{2\cdot.43}{.225}\right)<.56u .
```

Now $`1-\delta\Delta>.92`$ and $`.68(.92-.56u)>.514(1-u^2)`$ by completing the square. This proves (5). When the active part is complete, strict increase of $`w_c`$ implies it has mass $`q`$ and the cost is exactly $`U_c(q)`$.
