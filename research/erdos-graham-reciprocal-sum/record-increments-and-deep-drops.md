# Bounded record increments force power-sized drops

Erdős worker 15, December 1, 2026. Assume the full hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243) and suppose the Sylvester recurrence fails infinitely often. Write $u_n/v_n$ for the reciprocal tail in lowest terms, $R_n=\max_{j\le n}u_j$ for its numerator record, and $h_n$ for the common factor cancelled in the update of the reduced tail at step $n$.

**Theorem.** If $R_{n+1}-R_n\le K$ eventually for a fixed integer $K\ge2$, put $k=K$. If the actual increases satisfy $u_{n+1}-u_n\le K$ eventually, one may instead put $k=K-1$. For $k\ge2$ we have

```math
 \limsup_{i\to\infty}\frac{\log h_i}{\log u_i}
 \ \ge\ \frac{2}{2^k-1},\qquad
 \liminf_{i\to\infty}\frac{\log u_{i+1}}{\log u_i}
 \ \le\ 1-\frac{2}{2^k-1},\qquad
 \liminf_{i\to\infty}\frac{\log u_i}{\log i}
 \ \le\ 1-\frac{2}{2^k-1}.
```

For $k=1$ there is no counterexample. This also applies to the record bound $K=1$. In particular a counterexample with record increments at most two, or actual increases at most three, has $u_{i+1}\le u_i^{1/3+o(1)}$ along an infinite subsequence. More generally a counterexample whose cancellations have $\log h_i=o(\log u_i)$ must have unbounded record increments. The argument uses only elementary divisibility and the sizes of the selected denominators.

## Collecting old primes that have not been cancelled

Use the [tail identities](few-prime-numerators.md) and the [valuation rule](prime-bases-at-records.md). In particular $u_n\to\infty$, $h_i u_{i+1}=r_i u_i$ with $r_i\to1$, and $h_i<2u_i$ eventually. If $p$ occurs to exponent $e>0$ in $v_i$, the exponent can decrease only when $p^{e+1}\mid h_i$. If $p\mid a_i$ is new and misses the fixed initial denominator, it enters $v_{i+1}$ with its full exponent: it misses $v_i$ and therefore misses $a_i u_i-v_i$.

Fix large $N$. There are $N-o(N)$ distinct prime bases greater than $N$ in $v_{N+1}$, all at most $a_N$. Indeed at $N-o(N)$ indices $j\le N$, $a_j$ is coprime to the full preceding product and to the denominator of the rational sum. The [LCM estimate](rises-on-every-crossing.md) gives this because each noncoprime step at least doubles the product divided by the LCM, whose logarithm is $o(N)$. Apart from a fixed initial segment choose one prime from each such $a_j$. They are distinct, and only $o(N)$ of them can be at most $N$ by $\pi(N)=o(N)$. None of the remaining primes can have suffered an exponent decrease by time $N+1$: that requires a cancellation exceeding $N^2$, while $h_i\le 2R_i=O_K(N)$ up to this time outside a fixed prefix.

## Choosing primes whose product is small relative to the least one

For each fixed $k\ge1$ and $\epsilon>0$, one can choose $k$ of these primes, $p_1<\cdots<p_k$, such that

```math
 p_1\cdots p_k\le p_1^{2^k-1+\epsilon}.
```

For $k=1$ this is immediate. For $k\ge2$ choose $\rho>2$ so close to $2$ that $A=1+\rho+\cdots+\rho^{k-1}<2^k-1+\epsilon$. Sort the logarithms of the available primes into $x_1<\cdots<x_M$, with $M=N-o(N)$ by keeping the selected list. Here $x_1>\log N$ and $x_M\le\log a_N=O(2^N)$. If every consecutive $k$-tuple had sum greater than $Ax_i$ for its first entry $x_i$, a weighted window would grow too quickly. Put $b_{k-2}=1$ and $b_{j-1}=1+\rho b_j$ successively for $j=k-2,\ldots,1$. Then $W_i=\sum_{j=0}^{k-2}b_j x_{i+j}$ satisfies

```math
 W_{i+1}-\rho W_i
 =\sum_{j=1}^{k-1}x_{i+j}-(A-1)x_i>0 .
```

Iteration gives $W_{M-k+2}\ge\rho^{M-k+1}W_1$, whereas every window is $O_{k,\rho}(2^N)$. Since $M/N\to1$ and $\rho>2$ this is impossible. Exponentiating the resulting short window gives the asserted product bound. With the model $x_i=2^i$ the ratio of its window sum to its first entry is exactly $2^k-1$.

## A crossing that loses one of these primes

First use the record bound and $k=K$. By the Chinese remainder theorem choose $H>R_{N+1}$ with $p_{j+1}\mid H+j$ for $0\le j<k$ and $H\le R_{N+1}+p_1\cdots p_k$. At the first future index $t$ with $u_t\ge H$, the bounded record increment gives $H\le u_t\le H+K-1$. Hence some chosen prime divides $u_t$ and is absent from $v_t$.

For the bound on actual upward steps, take $k=K-1$, choose any prime $s\mid K$, and impose $H\equiv1\pmod s$ in the same CRT construction. All chosen primes exceed $N$, so $H\le R_{N+1}+s p_1\cdots p_k$. The only further potential landing value is $H+K-1$. Reaching that value from below $H$ with an actual increase at most $K$ would require $u_{t-1}=H-1$. Both consecutive numerators would be divisible by $s$, contrary to their coprimality. This proves the same prime loss. No bound on recovery jumps was used in the record-only argument.

At some $N+1\le i<t$ the exponent of the lost prime decreases for the first time since $N+1$, giving $h_i\ge p_1^2$. The pre-drop height satisfies $u_i<H\ll_K p_1^{2^k-1+\epsilon}$ since $R_{N+1}=O_K(N)$ and $p_1>N$. For $k=1$ the exact product bound is $p_1$, so $u_i\ll_K p_1$, contradicting $h_i<2u_i$. For $k\ge2$ let $N$ tend to infinity and then $\epsilon$ to zero. This proves the cancellation exponent. The identity $u_{i+1}=r_i u_i/h_i$ gives the second inequality, and $u_i\le Ki+O(1)$ on a record-bounded orbit gives the third on the same subsequence.

Cook's prime-power persistence argument and the [earlier multiple-prime crossing estimate](prime-bases-at-records.md) supply the valuation obstruction. Selecting a group of primes with the controlled product above turns it into a drop measured against the height immediately before cancellation. A hypothetical counterexample can still have unbounded records, or bounded records separated by drops of the required size. [Cook, bounds for increases and recovery](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex)

## When two protected primes suffice

In the record-bound case $K=2$, or the actual-increase case $K=3$, **every prime present in a late reduced denominator must disappear from some later reduced denominator**. Fix a late index $n$ and $p\mid v_n$. If $p$ persisted, take $N>n$ arbitrarily large and select a prime $q>N$ from $v_{N+1}$ by the supply argument above, with $q\ne p$. The two-prime crossing gives $H\ll_K R_{N+1}+pq=O_{K,p}(q)$. A decrease of the exponent of $q$ before that crossing would require $q^2\mid h_i$, impossible since $h_i<2u_i<2H$. The landing value therefore has to be divisible by $p$; the reduced denominator there is coprime to $p$, a contradiction.

In particular each prime power $p^e$ in any late $v_n$ must divide some later selected term $a_i$, $i\ge n$. At the first decrease of its exponent, the valuations of $a_i$ and $v_i$ at $p$ must coincide, by the valuation rule. There is also a consequence for the product-cleared gcd $G_m$. For each fixed prefix $D_n=q_0\prod_{j<n}a_j$, with $q_0$ the denominator of the full sum, eventually $D_n\mid G_m$. For each prime dividing $D_n$, either it is already absent from $v_n=D_n/G_n$, or it disappears at a later time $t$; then $G_t$ contains the full power of that prime in $D_t$, which is a multiple of $D_n$. Use $G_t\mid G_m$ for all later $m$ and take a common cutoff for the finitely many primes. This separate eventual divisibility does not give a uniform upper bound on the time needed for cancellation.
