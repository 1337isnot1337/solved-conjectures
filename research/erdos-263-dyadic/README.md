# How often can a rational reciprocal sum approach the dyadic reference sequence?

[Issue 1377](https://github.com/1337isnot1337/solved-conjectures/issues/1377) · [Source check](sources.md) · 11 December 2026

**Partial theorem.** Put $E_n=2^{2^n}$. Suppose the positive integers $b_n$ satisfy $b_n/E_n\to1$ and their reciprocals sum to a rational number. Fix $0<\delta<1$. If $m>n$ are any two indices satisfying

```math
 |b_j-E_j|\le E_j^{1-\delta}\qquad(j=n,m),
```

then, uniformly as $n\to\infty$ through such pairs,

```math
 m-2n+\log_2 n\longrightarrow+\infty.
```

Thus there are at most $\log_2 N+O(1)$ such indices up to $N$. For example, if $|b_j-E_j|\le E_j^{0.99}$ at infinitely many pairs $n,\lfloor 3n/2\rfloor$, the series is irrational. Only relative convergence is needed between the two indices. This leaves the general [Erdős–Graham question](https://www.erdosproblems.com/263) open.

The [one-index estimate](quadratic-gap.md) rules out isolated visits at a smaller absolute error scale. It also allows rational multiples of the reference sequence.

The [algebraic approximation theorem](algebraic-approximation.md) gives a different obstruction on a full tail. Its square-root application answers the [specific question left by Jongsma](https://github.com/dionyziuz/erdos263-palomar/blob/46ac8be49a7cc7075a37444ebf0c9c1d41db3e64/paper/main.tex#L559) about $b_n=\lfloor E_n(1+c/\sqrt{n+1})\rfloor$ with irrational $c>0$.

The [index-scale theorem](relations.md) treats arbitrary real coefficients **and** positive real powers, finite sums with logarithms, and even reciprocal logarithms. It also excludes exponentially accurate polynomial-coefficient linear recurrences under rationality.

The [algebraic-base extension](algebraic-bases.md) proves the same approximation and index-relation criteria for every real algebraic base $A>1$ in place of 2. The sparse estimates below still refer to base 2.

## Integer coordinates

Write the sum as $p/q$ with positive integers $p,q$. For $n\ge1$ put

```math
 D_n=q\prod_{j\lt n} b_j,\quad
 C_n=D_n\sum_{j\ge n}1/b_j,\quad
 G_n=\gcd(C_n,D_n),\quad u_n=C_n/G_n.
```

The series converges by comparison with the reference series. The $C_n$ are positive integers by subtraction of the finite prefix. We use the [rational tail identities](../erdos-graham-reciprocal-sum/turning-heights.md)

```math
 C_{n+1}=b_n C_n-D_n,\qquad D_{n+1}=b_n D_n,
 \qquad r_n=C_{n+1}/C_n,\qquad x_n=D_n/C_n=b_n-r_n .
```

In particular $G_n\mid G_{n+1}$ and $\gcd(C_n,C_{n+1})=G_n$. Since $b_{n+1}\sim b_n^2$, the tail starting at $n$ is asymptotic to $1/b_n$ by eventual geometric growth. Taking the ratio of two successive tails gives $r_n\sim b_n^2/b_{n+1}\to1$. Hence $\log C_n=o(n)$ and $x_n/E_n\to1$.

Both $u_n$ and $C_{n+1}/G_n$ tend to infinity. Otherwise, since their ratio tends to one, $r_n$ equals one at some sufficiently late index. Then $x_n$ is integral and

```math
 x_{n+1}=x_n b_n/r_n=x_n(x_n+1).
```

The next ratio $r_{n+1}=b_{n+1}-x_{n+1}$ is integral and within $1/2$ of one, so this recurrence persists forever. For large $j$ on this tail, $x_j^2 < x_{j+1}$ and $x_{j+1}+1 < (x_j+1)^2$. Iterating and taking $2^k$-th roots at $j+k$ places $E_j$ strictly between the consecutive integers $x_j$ and $x_j+1$. Strictness follows already from the first step because the lower roots are increasing and the upper roots decreasing. This is impossible.

## A separation inequality at arbitrary lag

Fix $m=n+t$ with $t\ge1$, put $k=2^{t-1}$ and form

```math
 W=\prod_{i=0}^{t-1} r_{n+i}^{2^{t-1-i}}
   =\frac{C_m/G_n}{u_n^k}
      \prod_{i=1}^{t-1}(C_{n+i}/G_n)^{2^{t-1-i}} .
```

All factors in the numerator on the right are integers. One is $C_{n+1}/G_n$ or a positive power of it, also when $t=1$. This integer exceeds one eventually and is coprime to $u_n$. So $W\ne1$ for **every** lag, regardless of cancellation in later tails. As $u_n^k W$ is integral,

```math
 |\log W|\ge\log(1+u_n^{-k})\ge \tfrac12 u_n^{-k}.
```

For the negative logarithm case use $-\log(1-z)\ge\log(1+z)$ for $0<z<1$. All logarithms without a subscript are natural.

On the other hand $x_{j+1}=x_jb_j/r_j$ and $E_{j+1}=E_j^2$. Write $s_j=\log(b_j/E_j)$ and $z_j=\log(x_j/b_j)=O(1/E_j)$. Then

```math
 \log r_j=2s_j-s_{j+1}+z_j-z_{j+1}.
```

The weights in $W$ telescope the $s$ terms and sum to less than $2k$. For one absolute constant $K$ and all sufficiently large $n$, uniformly in $m>n$, this proves

```math
 \boxed{\quad \tfrac12 u_n^{-k}\le 2k|s_n|+|s_m|+Kk/E_n .\quad}
```

In particular the intermediate perturbations have disappeared.

## Two consequences

At the two indices in the theorem the right side is $O(kE_n^{-\delta})$. Consequently

```math
 \delta\,2^n\log 2\le k\log u_n+\log k+O(1).
```

As $\log u_n=o(n)$ and $\log k\le k$, this forces $kn/2^n\to\infty$. Taking binary logarithms proves the spacing claim. For the count, list the large qualifying indices as $n_i$. Eventually $n_{i+1}\ge2n_i-\log_2 n_i\ge 3n_i/2$. Thus the sum of $\log_2(n_i)/(2n_i)$ converges. The product of one minus these terms is positive, so iteration gives $n_i\gg 2^i$.

The same inequality applies to much larger errors. If $\lambda>0$ and $\beta\ge1$ are fixed and $|b_j/E_j-1|\le\exp(-\lambda j^\beta)$ at $j=n,m$, then

```math
 m-n-(\beta-1)\log_2 n\longrightarrow+\infty .
```

Indeed $\lambda n^\beta\le k\log u_n+\log k+O(1)$, since the $1/E_n$ term is still smaller. In particular exponential relative accuracy at infinitely many pairs of bounded separation implies irrationality.

## What remains

The proof uses no restriction on the signs of the errors. The spacing estimate alone cannot rule out arbitrary relative errors of order $1/\sqrt n$. The additional theorems exclude certain structured sequences even in this range. The main loss is the exponent $2^{t-1}$ in the denominator of $W$. A new estimate would have to exploit which integer numerators can occur, or find an independent obstruction to persistent larger errors. This is a written research argument without independent review or Lean verification.
