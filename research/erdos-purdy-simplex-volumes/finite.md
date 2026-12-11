# Finite point sets below the dimension threshold

Fix $`r\ge2`$. For the unpinned problem take $r$ vertices and measure $`(r-1)`$-volume. For the pinned problem take $r$ vertices in addition to the origin and measure $r$-volume. Count unordered choices giving one prescribed positive volume.

**Theorem.** In either problem, if $`d\lt2r`$, the count among $n$ distinct points of $`\mathbb R^d`$ is at most

```math
O_{d,r}\left(n^{r-1/s^{r-1}}\right),\qquad s=3^d+1 .
```

In particular, taking $`r=k+1`$ and $`d=2k+1`$ gives a positive power saving for the second display of Erdős and Purdy on [p. 248](https://old.renyi.hu/~p_erdos/1971-20.pdf#page=3). This is an upper bound. It does not give an asymptotic equivalent with a smaller exponent.

## Finite products give analytic products

For a finite set $P$ let $Z(P)$ be the common real zero set of the polynomials of total degree at most two vanishing on $P$. If $`|P|\ge s`$, then $Z(P)$ contains a nonconstant real analytic arc.

Indeed, let $F$ be the sum of the squares of a basis of these polynomials. Suppose its real zero set is finite, and take disjoint small closed balls around all its zeros. On the union of their boundaries $F$ has a positive minimum. For all sufficiently small $`\epsilon>0`$, the function $`F+\epsilon\sum_i x_i^4/4`$ therefore has an interior minimum in every ball.

For completeness we bound the number of distinct critical points by elementary linear algebra. Put $`f_i=\partial_i F+\epsilon x_i^3`$. In the polynomials of total degree at most $`2d+1`$, take one row for every monomial $m$. Use $m$ itself if all exponents are at most two. Otherwise choose one $i$ with $`x_i^3`$ dividing $m$ and use $`(m/x_i^3)f_i`$. The determinant in the monomial basis is a polynomial in $`\epsilon`$ with leading coefficient one, because the leading term in $`\epsilon`$ of each replacement row is $`\epsilon m`$. We can choose $`\epsilon`$ arbitrarily small and positive so this matrix is invertible.

On the common zero set of the $`f_i`$, all monomials through degree $`2d+1`$ are now linear combinations of those with individual exponents at most two. The latter span is closed under multiplication by each coordinate, so it contains every polynomial restriction. Since polynomials separate any finite list of distinct points by interpolation, the common zero set has at most $`3^d`$ points. The interior minima already give at least $s$, a contradiction.

An infinite real algebraic set contains an analytic arc by [semialgebraic decomposition into Nash cells](https://smf.emath.fr/sites/default/files/2020-01/ilovepdf_merged-PS24__sample.pdf#page=15), since a finite union of zero-dimensional cells is finite.

The equation for the prescribed **squared** volume is polynomial of degree at most two in each vertex separately. Indeed the exterior product of edge vectors is affine in each vertex, including the base vertex by alternation. If the equation holds on $`P_1\times\cdots\times P_r`$, it still holds after replacing one $P_i$ by $`Z(P_i)`$, with the other arguments fixed. Repeat for all factors. A product with all parts of size $s$ would therefore give a product of arcs contradicting the [dimension theorem](dimension.md). This argument works simultaneously for any collection of volume constraints on subsets of the factors.

## Counting without a complete product

Here is the partite counting argument, included to specify the loss. For $b$ parts of size at most $n$, let $E$ be a set of tuples with no complete product of size $s$ in each part. For $b=1$ there are at most $`s-1`$ entries. For $`b\ge2`$, pad the parts to size $n$ and write $d_u$ for the number of extensions of a prefix $u$ of length $`b-1`$. Each $s$-subset of the last part has a common neighborhood with no such product in the first $`b-1`$ parts. Inductively,

```math
\sum_u \binom{d_u}{s}
\le \binom ns O_{b,s}\left(n^{b-1-1/s^{b-2}}\right).
```

Since $`d_u^s=O_s(1+\binom{d_u}{s})`$, the power mean inequality bounds the mean of $d_u$ by $`O_{b,s}(n^{1-1/s^{b-1}})`$. Multiply by $`n^{b-1}`$ to finish the induction.

Apply this with $r$ copies of the point set. Positive volume excludes repeated vertices. Each unordered choice is counted $r!$ times, proving the assertion.
