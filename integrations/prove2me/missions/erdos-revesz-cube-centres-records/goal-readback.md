For every integer $`d\ge3`$, consider all sequences $`\omega`$ of steps in $`\{\pm e_i:1\le i\le d\}`$, where the $`e_i`$ are the coordinate unit vectors of $`\mathbb Z^d`$. Give this space the law $`\mathbb P_d`$ of independent uniform steps. Write $`\mathbb N=\{0,1,\ldots\}`$, $`S_n=\sum_{0\le k<n}\omega_k`$ and $`V_n=\{S_k:1\le k\le n\}`$. For $`n,r\in\mathbb N`$ put
```math
C_n(r)=\{z\in V_n:z+\{-r,\ldots,r\}^d\subseteq V_n\},
\quad R_n=\max\bigl(\{0\}\cup\{r\le n:C_n(r)\ne\varnothing\}\bigr),
\quad M_n=C_n(R_n).
```
Let $`F(r,n)`$ mean that $`n\ge1`$, $`R_n\ge r`$, and $`R_k<r`$ for every integer $`1\le k<n`$. Regard lattice points as real vectors and use the Euclidean norm.

For every $`\omega`$ and every $`n\in\mathbb N`$ with $`n\ge1`$, $`M_n\ne\varnothing`$.

In addition, for $`\mathbb P_d`$-almost every $`\omega`$, all three assertions hold simultaneously.

**1.** For every $`r\in\mathbb N`$ there exists $`n\in\mathbb N`$ such that $`F(r,n)`$.

**2.** For every real $`\varepsilon>0`$ there exists $`N\in\mathbb N`$ such that for every $`n\ge N`$ and every $`z\in M_n`$,
```math
   \left|\frac{\log(1+\|z\|_2)}{\log n}-\frac12\right|<\varepsilon.
```

**3.** For every $`v\in\mathbb R^d`$ there exist strictly increasing sequences $`r,t:\mathbb N\to\mathbb N`$ such that for every $`j\in\mathbb N`$, $`r_j\ge1`$ and $`F(r_j,t_j)`$, and such that for every real $`\varepsilon>0`$ there exists $`J\in\mathbb N`$ for which every $`j\ge J`$ and every $`z\in M_{t_j}`$ satisfy
```math
   \left\|\frac{z}{\sqrt{t_j}}-v\right\|_2<\varepsilon.
```
