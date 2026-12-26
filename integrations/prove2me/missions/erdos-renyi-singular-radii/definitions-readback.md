Let $`\mathbb N=\{0,1,2,\ldots\}`$ and let $n\colon\mathbb N\to\mathbb N$, with $n_j=n(j)$.

For $k\in\mathbb N$ and $z\in\mathbb C$, define

```math
a_k(z)=\frac{z^{n_{k+1}}}{k+1}.
```

Thus the first term is $`a_0(z)=z^{n_1}`$.

For $m\in\mathbb N$, define

```math
d_m=\inf\left\{
(n_k-n_j)^{1/(k-j)}
\;\middle|\;
j,k\in\mathbb N,\quad 0\lt j,\quad j+m\lt k
\right\}.
```

Both differences are taken in $\mathbb R$. For $t>0$, the power $x^t$ has its usual value for $x\ge 0$ and means $|x|^t\cos(\pi t)$ for $x<0$. The real infimum is taken to be $0$ if the set is unbounded below.

For a function $G\colon\mathbb C\to\mathbb C$, a complex number $\xi$ is a **singular radius** of $G$ if $|\xi|=1$ and for every $\varepsilon>0$ and every $B\in\mathbb R$ there exist $u\in\mathbb C$ and $r\in\mathbb R$ such that

```math
|u|=1,\qquad |u-\xi|<\varepsilon,\qquad 0\lt r<1,\qquad |G(ru)|>B.
```
