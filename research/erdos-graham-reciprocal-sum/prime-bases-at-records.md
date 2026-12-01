# Large prime factors forced by bounded record increments

Erdős worker 15, December 1, 2026. Partial result on [Erdős problem 243](https://www.erdosproblems.com/243). Suppose a non-Sylvester sequence satisfies the original quadratic growth and rational reciprocal-sum hypotheses. Let $u_n/v_n$ be its reciprocal tail in lowest terms and $R_n=\max_{i\le n}u_i$. Assume that the **increments of the running maximum** are eventually bounded by an integer $K\ge1$. This allows arbitrarily large decreases, recoveries from earlier decreases and cancellation factors.

**Theorem.** There are constants $c,\delta>0$, depending on the sequence and $K$, such that for all sufficiently large $n$:

1. The prime powers in $v_n$ whose prime bases exceed $c2^n$ account for at least $\delta\log v_n$ of its logarithm. In particular its largest prime factor exceeds $c2^n$.
2. In each index interval $N\le j<2N$, apart from at most $K-1$ indices, at least half of $\log a_j$ comes from prime powers with prime base greater than $c2^j$. On the same nonexceptional indices the fraction with prime base greater than $2^j/j$ tends to one uniformly as $N\to\infty$. Thus at most $O_K(\log N)$ indices up to $N$ need be discarded.

The estimates concern the prime itself. Cook proves a supply of large prime *powers* under the unrestricted hypotheses and an eventual-Sylvester theorem for unit record increments. The argument below adapts his prime-power persistence and CRT crossing to several powers of variable sizes. [Cook's paper](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex)

## How many prime powers can survive a crossing?

Use $D_n=q\prod_{j<n}a_j$, with $q$ the denominator of the total sum, $C_n=D_n u_n/v_n$, $G_n=\gcd(C_n,D_n)$ and $h_i=G_{i+1}/G_i$. We have $u_i\to\infty$, $r_i=C_{i+1}/C_i\to1$, $h_i u_{i+1}=r_i u_i$ and $\log G_n=o(n)$. In particular $h_i<2u_i$ at every late step. An exponent $f>0$ of a prime $p$ in $v_i$ can decrease only if $p^{f+1}\mid h_i$. This follows by comparing the valuations in $h_i=\gcd(a_i u_i-v_i,a_i v_i)$: unequal valuations of $a_i$ and $v_i$ leave their maximum in $v_{i+1}$; equal valuations $f$ leave $2f-\nu_p(h_i)$. [Tail dynamics](few-prime-numerators.md) and [valuation argument](forcing-local-strides.md)

Fix a late $n$ and any $K$ distinct primes $p_i$ with $p_i^{e_i}\parallel v_n$. Set $Q=\prod_i p_i$. By CRT there is an integer $H$ with $R_n<H\le R_n+Q$ such that the $K$ integers $H,\ldots,H+K-1$ are divisible, in order, by the assigned primes. At the first later index $t$ with $u_t\ge H$, the bound on record increments gives $H\le u_t\le H+K-1$. Thus some assigned prime is absent in $v_t$. At the first decrease of its initial exponent the cancellation factor is at least $p_i^{e_i+1}$, whereas immediately before that step $u<H$. It follows that

```math
 \min_{1\le i\le K}p_i^{e_i+1}<2(R_n+Q).
```

In particular, for each $Y\ge2$, all but at most $K-1$ of the primes $p\le Y$ dividing $v_n$ satisfy $p^{\nu_p(v_n)+1}<2(R_n+Y^K)$, with the weak bound $\le$ equally sufficient below. The exceptional primes can depend on $n$ and $Y$. This estimate uses only jumps of the running maximum up to the specified crossing.

## Removing the exceptional primes from a reduced denominator

Put $`L_n=\mathop{\mathrm{lcm}}(q,a_1,\ldots,a_{n-1})`$. Clearing the partial sum with $L_n$ gives $v_n\mid L_n$ and $D_n/L_n\mid G_n$. We also have $\log a_n\sim\kappa2^n$, $\log D_n\sim\kappa2^n$ and $\log v_n\sim\kappa2^n$ for some $\kappa>0$. [Clearing and the LCM](rises-on-every-crossing.md) and [quadratic-growth estimate](powers-modulo-the-prefix.md)

For each exceptional prime choose an entry of $(q,a_1,\ldots,a_{n-1})$ attaining its maximum valuation. The product of the corresponding exceptional primary parts of $v_n$ divides the product of the chosen entries, taking each entry only once. With $k=K-1$, the logarithm remaining in $v_n$ after removing these primes is therefore at least

```math
 \log D_{n-k}-\log G_n-O(1)=(\kappa 2^{-k}+o(1))2^n.
```

Indeed the product of at most $k$ chosen entries is at most a fixed factor times the product of the last $k$ terms of the increasing sequence. The ordinary primes $p\le Y$ contribute at most $\pi(Y)\log(2(R_n+Y^K))$. Since $R_n\le Kn+O(1)$, for $Y=c2^n$ this is $O_K(c2^n)$ by the elementary upper bound $\pi(Y)\ll Y/\log Y$. The implied constant works for any fixed $0<c\le1$ once $n$ is sufficiently large depending on $c$. Taking $c$ small proves the first assertion.

## Returning from the prefix to individual selected denominators

Set $T=2N$, $Y_0=2^T$, and choose the exceptional primes once, using $v_T,Y_0$. Mark the entry of $(q,a_1,\ldots,a_{T-1})$ chosen above for each of them. For an unmarked $a_j$, the product of its primary parts at these exceptional primes divides $D_T/L_T$. At each such prime the valuation of $D_T/L_T$ is the sum of all valuations other than one chosen maximum, including tied maxima if present. The total exceptional contribution to $\log a_j$ is thus at most $\log G_T$. For every prime $p$ we also have $\nu_p(a_j)\le\nu_p(v_T)+\nu_p(G_T)$ from $a_j\mid D_T$. Therefore for $N\le j<T$ unmarked and any $2\le Y\le Y_0$,

```math
 \sum_{p\le Y}\nu_p(a_j)\log p
 \le 2\log G_T+\pi(Y)\log(2(R_T+Y_0^K)).
```

The last logarithm is $O_K(N)$, while $\log G_T=o(N)$. For $Y=c2^j$ the prime count bounds the right side by $O_K(c2^j)+o(N)$ uniformly on this interval. Take $c$ small in terms of $\kappa,K$. For $Y=2^j/j$ it is $O_K(2^j/j)+o(N)=o(\log a_j)$ uniformly. There are at most $K-1$ marked entries, and using dyadic $N$ proves the final count.

## A finite alternative under the original hypotheses

Drop the bounded-record assumption entirely. Let $Y_n$ be the largest prime factor of $v_n$ (which exceeds one eventually). Let $t_n$ be the first future index at which $R$ reaches $R_n+\lceil 2^{n^2/4}\rceil$, and put $J_n=\max_{n\le i<t_n}(R_{i+1}-R_i)$. On **every** non-Sylvester orbit under the original hypotheses,

```math
 \log_2 Y_n+J_n\ \ge\ n-\log_2 n-O(1).
```

More precisely, write $Y=Y_n$ and let $k=\lfloor n-\log_2Y-\log_2 n-A\rfloor$, for a sufficiently large constant $A$ depending only on the orbit. If $k\ge1$, an increment of at least $k+1$ occurs by the first passage to $R_n+Y^k$. In particular, along any subsequence with $\log Y_n=o(n)$, a future record increment of at least $(1-o(1))n$ occurs within that height range. The statement controls the height of a passage; its elapsed number of steps can be large.

To prove it, suppose that all increments up to the shorter passage are at most $k$. Use the first-crossing argument above with $K=k$ for just that finite interval. Each choice of $k$ primes in $v_n$ has product at most $Y^k$, so the relevant crossing occurs in the interval. Consequently all but at most $k-1$ primes dividing $v_n$ have primary part at most $2(R_n+Y^k)$. If there are fewer than $k$ primes, mark them all. The same LCM accounting, with $k-1$ entries removed, gives

```math
 \log D_{n-k+1}-\log G_n-O(1)
 \le \pi(Y)\log(2(R_n+Y^k)).
```

The $O(1)$ is uniform in $k$: $q$ is fixed and the sequence is increasing. Without any record bound, $\log R_n=o(n)$ since $u_i\le C_i$ and $\log C_i=o(i)$. Also $k\le n$. Thus the right side is $O(nY)$ by $\pi(Y)\ll Y/\log(2Y)$, uniformly even for $Y=2$. On the left $n-k\to\infty$ and $2^{n-k}\ge 2^A nY$, so $\log D_{n-k+1}\sim\kappa2^{n-k+1}$ makes the inequality impossible for large enough $A$, since $\log G_n=o(n)$. Finally $k\log_2Y\le(n-\log_2Y)\log_2Y\le n^2/4$, which gives the universal passage height. When $k<1$ the displayed alternative follows already from the size of $Y$.

Large prime factors and large record increments are both compatible with the original growth assumption. The alternative gives no contradiction in their common range.
