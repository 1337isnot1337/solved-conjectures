## Fekete diameter

Let $`\mathbb N=\{0,1,2,\ldots\}`$. For any $K\subseteq\mathbb C$ and $m\in\mathbb N$, let $D_m(K)$ be the supremum in $\mathbb R$ of all real numbers $r$ for which there exists an ordered tuple $`(x_0,\ldots,x_{m-1})`$ with $x_i\in K$ for every $0\le i<m$ and

```math
r=\left(\prod_{0\le i\lt j\lt m}|x_i-x_j|\right)^{2/(m(m-1))}.
```

The points may repeat. The modulus is the usual complex modulus. Each index pair with $i<j$ contributes once, and all other pairs contribute $1$. An empty product is $1$. The exponent uses real arithmetic, with division by zero giving $0$, and the power is a real power. The real supremum is taken to be $0$ for an empty set of values or one unbounded above.

Thus $D_0(K)=1$ even for $K=\varnothing$, since there is one empty tuple. For nonempty $K$, $D_1(K)=1$. For $K=\varnothing$ and every $m\ge 1$, $D_m(K)=0$.

## Continuum of capacity $d$

For any $K\subseteq\mathbb C$ and any $d\in\mathbb R$, $K$ is a continuum of capacity $d$ if and only if $K$ is compact and connected in the usual topology of the complex plane, contains at least two distinct points, and satisfies

```math
\lim_{k\to\infty}D_{k+2}(K)=d.
```

That is, for every real $\varepsilon>0$ there exists $N\in\mathbb N$ such that for every $k\in\mathbb N$ with $k\ge N$, one has $|D_{k+2}(K)-d|<\varepsilon$.

## Centered segment

For each real $c$, the centered segment is the set

```math
S(c)=\{t+0i:t\in\mathbb R,\ -2(1-c)\le t\le 2(1-c)\}.
```

Both endpoints are included when $c\le 1$. The set is $`\{0\}`$ when $c=1$ and empty when $c>1$.

## Lemniscate area

For any $n\in\mathbb N$ and any ordered tuple $`z=(z_0,\ldots,z_{n-1})`$ of complex numbers, the lemniscate area is

```math
A(z)=\mathop{\mathrm{area}}\left\{w\in\mathbb C:
\left|\prod_{i=0}^{n-1}(w-z_i)\right|\le 1\right\}.
```

Area means planar Lebesgue measure with values in $[0,+\infty]$. Equality at level $1$ is included. Repeated entries each contribute a factor. When $n=0$, the product equals $1$ everywhere, so the area is $+\infty$.
