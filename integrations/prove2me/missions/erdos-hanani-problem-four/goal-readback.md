# An L-series whose attainable Cesàro limits are exactly the even integers

Write $`\mathbb N=\{0,1,2,\ldots\}`$. For a real number $\delta$, a real sequence $`a=(a_j)_{j\in\mathbb N}`$ and a sequence $`n=(n_i)_{i\in\mathbb N}`$ of natural numbers, the L-series condition is that $\delta>0$, that $`1\le n_0<n_1<n_2<\cdots`$, and that

```math
a_j\ge 0\quad(j\in\mathbb N),\qquad
a_{n_i}\ge\delta\quad(i\in\mathbb N),\qquad
a_j=0\quad\text{if }j\notin\{n_i:i\in\mathbb N\}.
```

The first nonzero term occurs at position $n_0$. The series starts at position $1$, and $a_0=0$.

For any real sequences $a$ and $\varepsilon$ indexed by $\mathbb N$, the Cesàro mean at a positive integer $N$ is the average of the first $N$ partial sums of the weighted series,

```math
C_N(a,\varepsilon)
=\frac{1}{N}\sum_{k=1}^{N}\sum_{j=1}^{k}\varepsilon_j a_j.
```

Both upper endpoints are included. Every position counts in the average, even when the coefficient there is zero. Empty sums are zero, and $C_0(a,\varepsilon)=0$ under the convention $0/0=0$.

A real number $t$ is **attainable** for $a$ if there exists a sequence $\varepsilon$ with $`\varepsilon_j\in\{-1,1\}`$ for every $j\in\mathbb N$ such that $C_N(a,\varepsilon)\to t$ as $N\to\infty$. The signs at index zero and at zero coefficients are required but have no effect. The same sequence of signs must work for every tolerance. For each real $\eta>0$ there must be an integer $M\ge 1$ such that $|C_N(a,\varepsilon)-t|<\eta$ for all integers $N\ge M$. Write $A(a)$ for the set of all attainable real numbers.

## Existence statement

There exist a real sequence $a$ and a sequence $n$ of natural numbers satisfying the L-series condition with $\delta=1$ such that, as $i\to\infty$ through the natural numbers,

```math
n_{i+1}-n_i=o\!\left(n_i^{9/16}\right)
\qquad\text{and}\qquad
a_{n_i}=o\!\left(n_i^{7/16}\right),
```

and for this same $a$,

```math
A(a)=\{2z:z\in\mathbb Z\}\subseteq\mathbb R.
```

The powers are real powers of the positive positions $n_i$. The two growth conditions mean that for every real $c>0$ there is an $I\in\mathbb N$ such that for every $i\ge I$,

```math
0\lt n_{i+1}-n_i\le c\,n_i^{9/16}
\qquad\text{and}\qquad
1\le a_{n_i}\le c\,n_i^{7/16}.
```

For each integer $z$, including zero and negative integers, some choice of signs gives the limit $2z$. The signs may depend on $z$. Every choice for which the means converge to a real number gives an even integer as its limit. There is no requirement that every choice yield a limit.
