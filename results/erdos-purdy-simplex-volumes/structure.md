# Equality in the dimension obstruction

This continues the [dimension proof](dimension.md) at $`d=2r`$. It gives a necessary form for every product in the [weighted reduction](triangles.md). We use $X$ for the matrix of positions, and $X'$ for the matrix of velocities (one independent variable per column). A prime on an entry of row $i$ of $W$ means $`\partial_i`$.

**Conclusion.** After restricting the intervals and choosing separate parameters, every vertex moves on a genuine ellipse

```math
x_i=c_i+A_i\binom{\cos(\sqrt{b_i}\,t_i)}{\sin(\sqrt{b_i}\,t_i)},\qquad b_i>0 .
```

The $`2r`$ columns of the matrices $A_i$ together form a basis. Place the origin at the fixed vertex if prescribed. Otherwise one common translation can be chosen so that

```math
\sum_i b_i(A_i A_i^T-c_i c_i^T)=I_{2r} .
```

The centers $c_i$ lie in the span of the direction planes of their strict predecessors. In the unpinned case $`\sum b_i c_i=0`$ in these coordinates. Neither the choice of origin in this last case nor the speeds are assumed common across different hyperedges.

## Normal frame

Normalize all normals to be unit as in Section 4 of the dimension proof. When there is no fixed vertex, let $e$ be a local analytic unit vector orthogonal to $T$ and the $r$ normals. There is just one dimension left. Such a vector is obtained by projecting a suitable fixed vector and normalizing on a small box. In the fixed-origin case there is no dimension left, and all terms involving $e$ or the scalars $p_i$ below are zero.

The derivatives of the orthonormal frame satisfy

```math
\begin{aligned}
\partial_i n_i&=-y_i+\sum_k w_{ki} n_k+p_i e,
\\ \partial_i e&=-p_i n_i .
\end{aligned}
```

Indeed the component in $T$ is determined by differentiating $`n_i\cdot Xh=0`$ for $`h\in H`$. The other components follow by orthonormality and $`\partial_i n_k=-w_{ki}n_i`$ for $`k\ne i`$. For $e$, differentiate $`e\cdot Xh=0`$ as well.

For $`i\ne j`$, compare $`\partial_j\partial_i n_i`$ with $`\partial_i(-w_{ij}n_j)`$. The components along $e$ and $n_j$ give, respectively,

```math
\partial_j p_i=-w_{ji}p_j,\qquad
\partial_i w_{ij}+\partial_j w_{ji}=B_{ij}+(W^T W)_{ij}+p_i p_j.
```

For the second identity the coefficient on the first side of the mixed derivative comparison is $`-B_{ij}+\partial_j w_{ji}-\sum_k w_{ki}w_{kj}-p_i p_j`$. In particular, with $`W'_{ij}=\partial_i w_{ij}`$,

```math
B+W^TW+pp^T=D_b+W'+(W')^T,\qquad
D_b=\mathop{\mathrm{diag}}(b_i),\quad
b_i=B_{ii}+\sum_k w_{ki}^2+p_i^2 .
```

Here $p$ is a column vector. Each $b_i$ is positive.

## A common choice of origin

Suppose there is no fixed vertex. Write $`S=\sum_j p_j`$. Since the rows of $W$ sum to zero, $`\partial_i S=\partial_i p_i`$. Choose a source $i$. In its row of the matrix identity, summing over all columns gives $`p_i S=b_i`$, since column $i$ of $W$ vanishes. Thus

```math
p_i(S-p_i)=B_{ii}>0 .
```

The right hand side is constant by the derivative formulas for $B$ and the source property. Since $`\partial_i(S-p_i)=0`$, we have $`\partial_i p_i=0`$. Also $`\partial_j p_i=0`$ for every $`j\ne i`$ by the source property. So $p_i$ is a nonzero constant, and hence $S$ is a nonzero constant. In particular $`\partial_j p_j=0`$ for every $j$.

Now $`C=e+Xp`$ is constant. Its derivative in $t_j$ is $`-p_j n_j+p_j x_j'-p_j\sum_i w_{ji}x_i=0`$. Translating the origin to $`C/S`$ makes $`e+Xp=0`$. The frame, $W$ and $B$ are unaffected because the coefficient space has zero coordinate sum. We use this translation for the rest of the proof. In the pinned case $`e+Xp=0`$ already.

## The ellipse equations

The diagonal entries $b_i$ are constant. Differentiation in their own variable gives zero term by term. For $`j\ne i`$, use the derivative formulas for $B,W,p$ to obtain

```math
\partial_j b_i=-2w_{ji}\left(B_{ij}+(W^TW)_{ij}+p_i p_j-\partial_j w_{ji}\right)
=-2w_{ji}\partial_i w_{ij}=0 .
```

The last equality uses the absence of opposite arrows. Let $N$ be the matrix with columns $n_i$. Since $`Y=XB`$, we get from the frame equations

```math
X'=N+XW^T,\qquad X''=-XB+NW+ep^T+X(W')^T .
```

Substituting the matrix identity and $`e=-Xp`$ gives

```math
X''+XD_b=X'W-XW' .
```

The right side in column $i$ is independent of $t_i$ because each $`w_{ki}`$ is, and the diagonal is zero. The left side in that column depends only on $t_i$. Thus both equal a constant vector $`b_i c_i`$. Solving this scalar-frequency equation in each coordinate gives the asserted formula with two columns in $A_i$.

Write $C_0$ for the matrix of these centers. The right side of the last display gives $`C_0 D_b=X'W-XW'`$. It follows by induction in the order of dependence that $c_i$ belongs to the span of the columns of $A_k$ for strict predecessors $k$. In the unpinned case summing the columns gives $`\sum_i b_i c_i=0`$.

Finally, the ellipse equations yield

```math
\begin{aligned}
\sum_i b_i(A_i A_i^T-c_i c_i^T)
 &=X'(X')^T+XD_b X^T-C_0D_b X^T-XD_b C_0^T
\\ &=NN^T+X(B+pp^T)X^T
\\ &=I_{2r}.
\end{aligned}
```

For the middle line substitute the formulas for $X'$ and $`C_0D_b`$. The terms involving $NWX^T$ and its transpose cancel. The last line uses the orthogonal projections onto the normals, $T$ and the remaining direction. The positive sum $`\sum_i b_i A_i A_i^T=I_{2r}+\sum_i b_i c_i c_i^T`$ has full rank. This proves the basis assertion, in particular ruling out degenerate ellipses.
