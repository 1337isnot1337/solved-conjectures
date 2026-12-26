# A strict lower bound for maximal prefix power sums

Let $z=(z_0,z_1,\ldots)$ be any infinite sequence of complex numbers with $|z_j|=1$ for every integer $j\ge 0$. Points may repeat. For nonnegative integers $k$ and $m$, write

```math
P_k(z,m)=\left|\sum_{j=0}^{m-1} z_j^k\right|,
\qquad
B_k(z)=\sup_{m\in\{1,2,\ldots\}}P_k(z,m).
```

The first $m$ terms start at $z_0$. The empty sum gives $P_k(z,0)=0$, and $P_0(z,m)=m$. The supremum runs over all positive prefix lengths and may be $+\infty$.

For every such sequence and every positive integer $n$,

```math
\sum_{k=1}^{n} B_k(z)>\frac{n\log n}{2\pi},
```

where $\log$ denotes the natural logarithm. For each exponent $k$, take the supremum over prefix lengths separately before summing. The lengths are unrestricted by $n$ and may differ among exponents. The sum lies in $[0,+\infty]$, so the inequality holds automatically if any included supremum is infinite. At $n=1$ the assertion is $B_1(z)>0$. The case $n=0$ is excluded.
