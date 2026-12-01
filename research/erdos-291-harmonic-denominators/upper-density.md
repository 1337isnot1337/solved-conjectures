# Upper density of cancellation without a logarithmic-independence hypothesis

**Theorem.** Write $H_n=u_n/d_n$ in lowest terms, $L_n=\mathop{\mathrm{lcm}}(1,\ldots,n)$ and $q_n=L_n/d_n$. For every $\varepsilon>0$ there is a finite set of primes $P$ such that, at arbitrarily large cutoffs $X$, more than $(1-\varepsilon)X$ positive integers $n\le X$ have a divisor $p\in P$ of $q_n$. In particular, the upper asymptotic density of cancellation is one.

The finite set can change with the required accuracy. The proof uses a prime factor of a small harmonic numerator on each of a finite list of intervals, followed by simultaneous approximation **to zero**. Wu and Yan proved the density conclusion under an independence hypothesis. Thomas Bloom suggested in the public discussion that an unconditional proof might be possible even in the presence of rational dependencies. [Wu–Yan, Theorem 2](https://doi.org/10.5802/crmath.282) · [Bloom's comment, 28 December 2025](https://www.erdosproblems.com/forum/thread/291)

## Lifting a prime witness

Fix an integer $k\ge2$ and a prime $p\mid u_k$. Such a prime always exists since $H_k>1$. For every integer $m\ge1$ and integer $n$ with $kp^m\le n\lt(k+1)p^m$, we have $p\mid q_n$.

Indeed the terms with indices divisible by $p^m$ in $p^m H_n$ sum to $H_k$. Every other term belongs to $p\mathbb Z_{(p)}$, where $\mathbb Z_{(p)}$ consists of the rational numbers with denominator prime to $p$. Thus $p^m H_n\in p\mathbb Z_{(p)}$. The largest $p$-power at most $n$ has exponent at least $m$, so
```math
v_p(q_n)=\lfloor\log_p n\rfloor+\min(0,v_p(H_n))\ge1.
```
Here the minimum formula follows directly from the reduced denominator. In particular it also applies when $p>k$. That case is essential since a prime factor of $u_k$ can exceed every denominator in the starting sum.

## Covering almost all of an initial interval

Fix an integer $K\ge3$ and a real $0<\eta<1/2$. For each integer $2\le k\lt K$ choose a prime factor $p_k$ of $u_k$ and let $P$ be the finite set of these primes. There are arbitrarily large scales $R$ such that for all $p\in P$ some positive integer $m_p$ satisfies
```math
\left|p^{m_p}/R-1\right| < \eta/(2K).
```
For example, the simultaneous pigeonhole approximation theorem gives positive integers $t$ with all $t/\log p$ arbitrarily close to integers. These $t$ can be taken arbitrarily large: if a bounded sequence of approximants achieves errors tending to zero, some positive integer is an exact common return, whose multiples suffice. Take $R=e^t$.

For each $k$, the interval $[(k+\eta)R,(k+1-\eta)R]$ lies inside $[kp_k^{m_{p_k}},(k+1)p_k^{m_{p_k}})$. Indeed each endpoint of the latter differs from its corresponding multiple of $R$ by at most $\eta R/2$. The lifting lemma covers all integers in the trimmed interval. These intervals are disjoint, so with $X=\lfloor KR\rfloor$ the covered proportion has limit inferior along the chosen scales at least
```math
\frac{(K-2)(1-2\eta)}{K}.
```
Integer endpoint errors are $O(K)$ in the count. Choose $K$ large and then $\eta$ small to make this bound strictly greater than $1-\varepsilon$. This proves the theorem.

The argument forces cancellation on most of selected prefixes. It gives no conclusion about whether the uncovered integers actually satisfy $q_n=1$.
