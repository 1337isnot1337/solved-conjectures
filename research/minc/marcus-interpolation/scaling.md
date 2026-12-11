# Scaling a cross block

Let $U$ be a complex $k$ by $k$ matrix of operator norm at most one, with $k\ge2$. For **any** positive diagonal $D,E$ of determinant one,

```math
k\left|\mathop{\mathrm{per}} U\right|\le\|DUE\|_F^2.
\tag{1}
```

## Two norm comparisons

For every square matrix $Y$ of order $k$, with singular values $s_j$,

```math
k\left|\mathop{\mathrm{per}} Y\right|\le\sum_j s_j^k.
\tag{2}
```

Indeed, take the unit vector $w$ equal to the normalized sum of the tensor products of all orderings of the standard basis. Then $\mathop{\mathrm{per}}Y=\langle w,Y^{\otimes k}w\rangle$. Inserting a singular value decomposition and using Cauchy–Schwarz bounds its modulus by the geometric mean of two expressions $\langle v,S^{\otimes k}v\rangle$, where $S$ is diagonal with entries $s_j$ and $v$ is obtained from $w$ by the same unitary on each factor. Each single tensor position has uniform coordinate distribution when a basis tensor is drawn with probabilities equal to the squared coefficients of $v$. For $w$ the one-position reduced matrix is $I/k$ by inspection, and conjugating it by the unitary leaves it unchanged. The expectation of the product of the $k$ singular values in the sampled positions is at most the expectation of the average of their $`k`$th powers, proving (2).

Now set $Y(z)=D^z U E^z$ and $\theta=2/k$. All these matrices have the same permanent. On the line $\Re z=0$ the operator norm is at most one. On $\Re z=1$ the Frobenius norm is $`\|DUE\|_F`$. For completeness the Schatten interpolation used here is

```math
\sum_j s_j(Y(\theta))^k \le \|DUE\|_F^2 .
```

If $U=0$ or $k=2$ this is immediate. Otherwise, use the positive singular values $s_j$ at $\theta$ with unit left and right singular vectors $l_j,r_j$, and put $p_j=s_j^k/\sum_i s_i^k$. Apply the three-lines theorem to

```math
\sum_j p_j^{1-z/2} l_j^*Y(z)r_j.
```

The function is bounded on the closed strip. Its modulus on the two boundary lines is at most one and $`\|DUE\|_F`$, respectively, by the triangle inequality and Cauchy–Schwarz. Its value at $\theta$ is $(\sum_j s_j^k)^{1/k}$. This proves the interpolation estimate and then (1).

## Passing from vectors to groups

Use the groups and weights in the [proof](README.md). For fixed $i,j$ take $U=A_{ij}$ and define

```math
s_{ab}=|U_{ab}|^2 \frac{u_b}{u_a},
\qquad
d_a=\sum_{b\in I_j}s_{ab}
\quad (a\in I_i).
```

Here indices of the block are the original vector indices. If a row vanishes, the following bound is immediate. Otherwise put $\bar d=(\prod_a d_a)^{1/k}$. Apply (1) to the diagonal factors with squares

```math
D_{aa}^2=\frac{v_i}{u_a}\frac{\bar d}{d_a},\qquad
E_{bb}^2=\frac{u_b}{v_j}.
```

Each has determinant one. The squared Frobenius norm after scaling is $k(v_i/v_j)\bar d$, hence

```math
c_{ij}\frac{v_j}{v_i}
\le\left(\prod_{a\in I_i}
 \sum_{b\in I_j}|A_{ab}|^2\frac{u_b}{u_a}\right)^{1/k}.
```

Summing over $j\ne i$ and applying Hölder to the $k$ sequences gives $R_i\le(\prod_{a\in I_i}r_a)^{1/k}$. We used that all within-group off-diagonal entries vanish.
