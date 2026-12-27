For every real $\eta>1$ there exist a strictly increasing sequence $`(n_k)_{k\ge 0}`$ of nonnegative integers with $n_0=0$ and a function $G\colon\mathbb C\to\mathbb C$ with all the following properties.

The successive gaps satisfy

```math
n_{k+1}-n_k>\eta^{k+1}\qquad(k\ge 0).
```

The exponents and their differences satisfy

```math
\lim_{k\to\infty} n_{k+1}^{1/(k+1)}=\eta,
\qquad
\lim_{m\to\infty}
\inf_{\substack{j,k\in\mathbb Z\\1\le j,\;j+m\lt k}}
(n_k-n_j)^{1/(k-j)}=\eta,
```

where $k$ and $m$ in the two limits run through nonnegative integers.

For every $z\in\mathbb C$ with $|z|<1$, the series

```math
\sum_{j=1}^{\infty}\frac{z^{n_j}}{j}
```

converges unconditionally to $G(z)$. For every compact set $`K\subseteq\{z\in\mathbb C:|z|\le 1,\ z\ne 1\}`$, the partial sums

```math
S_N(z)=\sum_{j=1}^{N}\frac{z^{n_j}}{j}
```

converge uniformly to $G$ on $K$ as $N\to\infty$.

The function $G$ is complex analytic in the open unit disc and is unbounded there. Its only singular radius is $1$. Explicitly, for every $\xi\in\mathbb C$, one has $\xi=1$ if and only if $|\xi|=1$ and for every $\varepsilon>0$ and $B\in\mathbb R$ there are $u\in\mathbb C$ and $r\in\mathbb R$ satisfying

```math
|u|=1,\qquad |u-\xi|<\varepsilon,\qquad 0\lt r<1,\qquad |G(ru)|>B.
```
