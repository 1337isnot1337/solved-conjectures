# Power sums of initial segments

Write $`\mathbb N=\{0,1,2,\ldots\}`$. An infinite complex sequence $z=(z_j)_{j\in\mathbb N}$ is a **unit sequence** if $|z_j|=1$ for every $j\in\mathbb N$. The first point is $z_0$, and points may repeat.

For any complex sequence $z$ and any $k,m\in\mathbb N$, let

```math
P_k(m)=\left|\sum_{j=0}^{m-1}z_j^k\right|.
```

The sum uses the first $m$ terms in their given order. The empty sum is zero, so $P_k(0)=0$. The convention $w^0=1$ for every complex $w$, including zero, gives $P_0(m)=m$.

Regard each magnitude as a finite element of the extended nonnegative reals $[0,+\infty]$. For each fixed $k\in\mathbb N$, define

```math
B_k=\sup_{m\ge 1} P_k(m),
\qquad
A_k=\limsup_{m\to\infty}P_k(m)
   =\inf_{M\in\mathbb N}\ \sup_{m\ge M} P_k(m).
```

Both $m$ and $M$ range over integers. The supremum defining $B_k$ includes every positive prefix length. The limit superior defining $A_k$ uses the tails of the sequence of magnitudes. Both quantities may take the value $+\infty$. In particular, $A_0=B_0=+\infty$.
