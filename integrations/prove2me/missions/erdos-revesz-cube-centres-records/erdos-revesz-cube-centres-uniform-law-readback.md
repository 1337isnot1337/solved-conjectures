For every integer $`d\ge3`$, let $`\Omega_d=\{\pm e_i:1\le i\le d\}^{\mathbb N}`$ be the space of sequences of signed coordinate unit vectors in $`\mathbb Z^d`$, with $`\mathbb N=\{0,1,\ldots\}`$. Equip it with the product law $`\mathbb P_d`$ of independent uniform steps. For $`\omega\in\Omega_d`$, $`n,r\in\mathbb N`$, and $`z\in\mathbb Z^d`$, define
```math
S_n=\sum_{0\le k\lt n}\omega_k,\qquad V_n=\{S_k:1\le k\le n\},\qquad
Q_r(z)=z+\{-r,\ldots,r\}^d,
```
```math
C_n(r)=\{z\in V_n:Q_r(z)\subseteq V_n\},\qquad
R_n=\max\bigl(\{0\}\cup\{r\in\mathbb N:r\le n,\ C_n(r)\ne\varnothing\}\bigr),
\qquad M_n=C_n(R_n).
```
Let $`T_n(z)`$ be the least $`k`$ with $`1\le k\le n`$ and $`S_k\in Q_{R_n}(z)`$, or zero if there is no such $`k`$.

For every $`\omega\in\Omega_d`$ and every integer $`n\ge1`$, $`M_n`$ is nonempty and $`1\le T_n(z)\le n`$ for every $`z\in M_n`$.

Let $`\nu_d`$ be the product of Lebesgue measure restricted to $`[0,1]`$ and the standard Gaussian probability measure on $`\mathbb R^d`$. For every continuous $`f:\mathbb R\times\mathbb R^d\to\mathbb R`$ such that there exists a real $`B`$ with $`|f(x)|\le B`$ for all $`x\in\mathbb R\times\mathbb R^d`$, put
```math
A_n(\omega)=\frac{1}{|M_n|}\sum_{z\in M_n}
 f\!\left(\frac{T_n(z)}{n},\frac{z}{\sqrt n}\right),
\qquad
g(u,y)=f\!\left(u,\sqrt{u/d}\,y\right).
```
Here the average weights distinct centres equally, $`A_0=0`$, and the real square root is taken as zero on negative arguments.

For every integer $`n\ge1`$, $`A_n`$ is integrable with respect to $`\mathbb P_d`$. The function $`g`$ is integrable with respect to $`\nu_d`$, and
```math
\lim_{n\to\infty,\ n\in\mathbb N}\int_{\Omega_d} A_n(\omega)\,d\mathbb P_d(\omega)
=\int_{\mathbb R\times\mathbb R^d} g(u,y)\,d\nu_d(u,y).
```
