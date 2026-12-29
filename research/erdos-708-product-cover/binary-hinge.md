# An additive-error threshold-two inequality for every set of primes

**Scope.** [Ali Romman’s Lean theorem](https://github.com/aliromman/math/blob/96b1fe6931e208eac114c9d70b424017af5d360d/conjectures/ErdosSuranyi708/Proof.lean#L24-L30) already gives the factor-two bound for every positive input size. See [the chronology](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-708-product-cover/almost-all-shifts.md) for its 28 November release and later refinements. The binary-weight estimate below concerns a particular method and leaves the full fractional dual untreated.

Let $I$ be any interval of $M\ge3$ positive integers. For any set of primes $P$ define $X(b)=\sum_{p\in P}v_p(b)$ and $H_s(x)=\max(0,x-s)$. Then, with an absolute constant,

```math
\sum_{m=1}^M H_2(X(m))\le \sum_{b\in I}H_1(X(b))+O(M/\log M).
```

This is uniform in the location of $I$ and the choice of $P$. If $\sum_{p\le M,\ p\in P}1/p\ge10$, the inequality holds with **zero** error. The same conclusions hold when distinct prime factors are counted. In particular this gives an $o(n)$ error for every binary weight choice when $M=o(n\log M)$ in [Erdős #708](https://www.erdosproblems.com/708). The general fractional dual uses arbitrary weights between zero and one. [Previous project record](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos708/README.md)

## A truncated inclusion–exclusion polynomial

Omit primes above $M$, which do not occur on the left and can only help on the right. Expand the indicator that no prime of $P$ divides $b$ as a tree of squarefree products of strictly decreasing primes. A node $d$ contributes $\mu(d)1_{d\mid b}$. Its children append a prime below its last prime. At each nonempty node of **even** depth with smallest prime $q$, discard the entire subtree if $dq>M$. Keep every node not discarded in this way, including the empty node. Write $L(b)$ for the sum of the kept terms. Every kept product is at most $M$: for an odd-depth product beyond depth one its even-depth parent passed the test, and an overweight even-depth product fails its own test.

The exact sum of a discarded subtree with root $d$ is

```math
1_{d\mid b}\prod_{p\in P,\ p\lt q}(1-1_{p\mid b}).
```

It is nonnegative, hence $L(b)\le1_{X(b)=0}$. For $m\le M$ at most **one** discarded subtree can contribute. Indeed its $q$ must be the smallest prime of $P$ dividing $m$. If some other prime of $P$ dividing $m$ is absent from $d$, that prime is at least $q$ and therefore $dq\le m\le M$, contrary to the stopping rule. Thus $d$ must equal the entire squarefree $P$-part of $m$. No subtree is missing if $m$ has fewer than two distinct $P$-primes.

As $H_1(X)=X-1+1_{X=0}$ for every nonnegative integer $X$, we have

```math
X(b)-1+L(b)\le H_1(X(b)),\qquad
X(m)-1+L(m)\ge H_2(X(m))\quad(1\le m\le M).
```

The linear term $X$ has at least as large a sum on $I$ as on $[1,M]$. Every prime power has at least as many multiples there. Every kept divisor has at most one more multiple in $I$ than in $[1,M]$. Therefore the possible loss on comparing the two polynomial sums is bounded by the number of integers $d\le M$ supported on $P$.

## Counting the loss

Put $\lambda=\sum_{p\in P}1/p$. When $\lambda\le10$, the reciprocal sum over all $P$-supported integers is at most $\prod_{p\in P}(1-1/p)^{-1}=O(1)$, since $\sum_p p^{-2}$ converges. Write $f$ for their indicator. By the Chebyshev bound on the sum of the von Mangoldt function,

```math
\sum_{d\le M} f(d)\log d
=\sum_{v\le M} f(v)\sum_{p^j\le M/v,\ p\in P}\log p
\ll M\sum_{v\le M} f(v)/v\ll M.
```

Separating $d\le\sqrt M$ gives the asserted $O(M/\log M)$ count.

When $\lambda\ge10$, let $Y$ count distinct $P$-primes in a uniform integer of $[1,M]$. Then $\lambda-1\le\mathbb EY\le\lambda$, and $\mathbb E[Y(Y-1)]\le\lambda^2$ by the two-prime counts. Thus $\mathrm{Var}(Y)\le3\lambda$ and $\Pr(Y\le1)\le3\lambda/(\lambda-2)^2\lt1/2$. In particular the source average of $\min(X,2)$ is at least one. Since the sum of $X$ on the target is at least its source sum, subtracting $M$ gives the desired exact inequality.

The proof uses the parity of a stopped inclusion–exclusion subtree. Whether the same one-unit loss can be guaranteed for nonintegral prime weights is a separate question.
