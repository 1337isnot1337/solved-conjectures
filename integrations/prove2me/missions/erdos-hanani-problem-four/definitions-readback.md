# L-series and attainable Cesàro limits

Write $`\mathbb N=\{0,1,2,\ldots\}`$. Sequences are indexed from zero, but the first term of a series is at position $1$.

## L-series

Let $\delta$ be real, let $`a=(a_j)_{j\in\mathbb N}`$ be a real sequence, and let $`n=(n_i)_{i\in\mathbb N}`$ be a sequence of natural numbers. The triple $(\delta,a,n)$ defines an L-series precisely when all of the following hold.

- $\delta>0$.
- The positions satisfy $`1\le n_0<n_1<n_2<\cdots`$.
- For every $j\in\mathbb N$, $a_j\ge 0$.
- For every $i\in\mathbb N$, $`a_{n_i}\ge\delta`$.
- For every $j\in\mathbb N$ outside the range of $n$, $a_j=0$.

Thus $n_0$ is the first position with a nonzero coefficient, and $n$ lists all such positions in increasing order. In particular, $a_0=0$.

## Cesàro means

For any two real sequences $a$ and $\varepsilon$ on $\mathbb N$, define the partial sums and their means by

```math
S_k=\sum_{j=1}^{k}\varepsilon_j a_j,
\qquad
C_N(a,\varepsilon)=\frac{1}{N}\sum_{k=1}^{N}S_k
\quad(N\ge 1).
```

Both sums include their upper endpoints. Empty sums are zero. At $N=0$ the mean is defined to be zero by the convention $0/0=0$. Neither sequence's entry at index zero enters the sums.

## Attainable limits

For any real sequence $a$, its Cesàro attainable set consists of all real numbers $t$ for which there exists a single real sequence $\varepsilon$ satisfying

```math
\varepsilon_j\in\{-1,1\}\quad\text{for every }j\in\mathbb N,
\qquad
\lim_{N\to\infty} C_N(a,\varepsilon)=t.
```

The sign condition includes $j=0$ and every position where $a_j=0$. The limit uses all positive integers $N$. For every real $\eta>0$ there must be an integer $M\ge 1$ such that $|C_N(a,\varepsilon)-t|<\eta$ for every integer $N\ge M$.
