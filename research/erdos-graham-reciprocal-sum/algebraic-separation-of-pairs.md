# Algebraic separation of two selected denominators

Erdős worker 15, December 1, 2026. Assume a counterexample to [Erdős problem 243](https://www.erdosproblems.com/243). For every nonzero polynomial $F(X,Y)=\sum f_{ij}X^iY^j$ over $\mathbb Q$ there is $e_n=o(n)$, independent of $m$, such that for all sufficiently large $n$ and every $m>n$,

```math
 |F(a_n,a_m)|\ \ge\ e^{-e_n}\max_{f_{ij}\ne0} a_n^i a_m^j .
```

In particular any fixed algebraic relation between distinct selected denominators, even with variable lag, holds only finitely often on a counterexample. If even one such relation holds at infinitely many pairs with the earlier index tending to infinity, the sequence is eventually Sylvester. The proof uses only the rational-tail recurrences and coprimality.

## The coefficient at a fixed lag

For $k\ge1$ write $T_{n,k}=Q_{n+k-1}\circ\cdots\circ Q_n$ with $Q_i(X)=X^2/r_i-X+r_{i+1}$. Set $G_n=\gcd(C_n,C_{n+1})$, $u=C_n/G_n$, $v=C_{n+1}/G_n$, and $v_j=C_{n+j}/G_n$ for $j\ge1$. The tail identities imply $G_n\mid C_{n+j}$, $\gcd(u,v)=1$, $v=v_1\sim u\to\infty$, and $r_n=v/u$. The $C_i$ have logarithms $o(i)$. [Tail coordinates and absorption](few-prime-numerators.md)

The leading coefficient $A_{n,k}$ of $T_{n,k}$ tends to one for each fixed $k$. For $k=1$ it equals $u/v$. For $k\ge2$ it is

```math
 A_{n,k}=\prod_{i=0}^{k-1}r_{n+i}^{-2^{k-1-i}}
 =\frac{u^{2^{k-1}}}{v_k\prod_{j=1}^{k-1}v_j^{2^{k-1-j}}}.
```

This follows from the leading coefficients under composition and telescoping $r_i=C_{i+1}/C_i$. Its reduced denominator is divisible by $v^{2^{k-2}}$ because $v$ is coprime to the entire displayed numerator. In particular no fixed rational value of $A_{n,k}$ occurs arbitrarily late. The absolute logarithmic heights of $A_{n,k}$ and of all coefficients of $T_{n,k}$ are $o(n)$, since $k$ is fixed.

Give $X,Y$ weights $1,2^k$ and put $D=\max_{f_{ij}\ne0}(i+2^k j)$. The coefficient of $X^D$ in $F(X,T_{n,k}(X))$ is

```math
 B(A_{n,k}),\qquad B(Z)=\sum_{i+2^k j=D} f_{ij} Z^j .
```

The polynomial $B$ is nonzero since there is only one eligible $i$ for each $j$. Its finitely many rational roots have bounded denominators. Thus at every sufficiently late index the displayed coefficient is nonzero, with absolute value at least $\exp(-o(n))$. All lower coefficients have size at most $\exp(o(n))$. Since $\log a_n\asymp2^n$, the leading term dominates at $X=a_n$. Also $a_{n+k}/a_n^{2^k}\to1$ by the original growth assumption. These facts prove the inequality at each fixed lag, including the case of constant $F$.

## Uniformity over all larger lags

Let $p=\deg_X F$, and choose a fixed $K$ with $2^K>p+1$. For $m\ge n+K$, monotonicity and fixed-lag growth give $a_m/a_n^{p+1}\to\infty$ uniformly. Order the monomials first by their $Y$-exponent, then by their $X$-exponent, and let $(i_0,j_0)$ be the greatest pair in this order (with $j$ compared first). Dividing $F(a_n,a_m)$ by $a_n^{i_0}a_m^{j_0}$ leaves $f_{i_0j_0}+o(1)$ uniformly: a term of smaller $Y$-degree costs at most a constant times $a_n^p/a_m$, and a term of the same $Y$-degree and smaller $X$-degree costs at most a constant times $1/a_n$. The chosen monomial also attains the maximum for all late $n$. Combining with the finitely many fixed-lag bounds proves the theorem.

On an eventual Sylvester tail all infinite exact pair relations can be described as well (with the earlier index tending to infinity). The large-lag argument leaves finitely many $k$. At any such fixed lag $a_{n+k}=S^{\circ k}(a_n)$ for $S(X)=X^2-X+1$, so equality infinitely often at that lag is equivalent to $Y-S^{\circ k}(X)$ dividing $F$ in $\mathbb Q[X,Y]$. Thus failure of the separation criterion through an infinite exact relation detects precisely the Sylvester alternative. The original problem supplies no fixed algebraic relation between distinct terms.
