## Quadratic bounds for lemniscate area

There exist two positive real constants $a$ and $b$ such that for every real $c$ with $0<c<1$, all three statements below hold.

1. For every continuum $K\subseteq\mathbb C$ of capacity $1-c$, every positive integer $n$, and every ordered tuple $`z=(z_0,\ldots,z_{n-1})`$ with $z_i\in K$ for all $0\le i<n$, one has $A(z)\ge a c^2$.

2. The closed segment $S_c=[-2(1-c),2(1-c)]$ on the real axis in $\mathbb C$ is a continuum of capacity $1-c$.

3. There exist a positive integer $n$ and an ordered tuple $`z=(z_0,\ldots,z_{n-1})`$ with $`z_i\in S_c`$ for all $0\le i<n$ such that $A(z)\le b c^2$.

The same $a$ and $b$ work for every $c$. The integer and tuple in the third statement may depend on $c$. In both area bounds, entries may repeat, and every occurrence contributes a factor in

```math
A(z)=\mathop{\mathrm{area}}\left\{w\in\mathbb C:
\left|\prod_{i=0}^{n-1}(w-z_i)\right|\le 1\right\}.
```

Here $|\cdot|$ is complex modulus and area is planar Lebesgue measure. The inequalities are in $[0,+\infty]$, with $a c^2$ and $b c^2$ viewed as finite nonnegative values.

A continuum of capacity $1-c$ means a compact connected subset $K$ of the complex plane containing at least two distinct points for which

```math
\lim_{k\to\infty}D_{k+2}(K)=1-c,
\qquad
D_m(K)=\sup_{(x_0,\ldots,x_{m-1})\in K^m}
\left(\prod_{0\le i\lt j\lt m}|x_i-x_j|\right)^{2/(m(m-1))}
\quad(m\ge 2).
```

The supremum is real, the exponent is real, and repetitions among the $x_i$ are allowed. The limit means that for every real $\varepsilon>0$ there is a nonnegative integer $N$ such that $|D_{k+2}(K)-(1-c)|<\varepsilon$ for every integer $k\ge N$.
