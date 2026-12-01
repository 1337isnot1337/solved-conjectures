# Logarithmic density of the full equality set

Let $G$ consist of the indices with $q_n=1$, in the notation of the [problem](README.md). This note proves that its logarithmic density exists. Its value, and even whether $G$ is infinite, remain undetermined.

For each odd prime $p$ define its bad leading digits and their logarithmic weight by
```math
B_p=\{1\le d\lt p:p\mid u_d\},\qquad
b_p=\frac{1}{\log p}\sum_{d\in B_p}\log(1+1/d).
```
The reduced numerator of $H_d$ is $u_d$. Write $G_Y$ for the indices such that no prime $p\le Y$ divides $q_n$. The prime 2 never divides $q_n$. Shiu's Theorem 2 identifies the intervals on which a given prime divides $q_n$, and Theorem 3 computes their logarithmic density $b_p$. Tian's data record also discusses the product rule for two distinct primes. [Shiu](https://arxiv.org/abs/1607.02863) · [Tian](https://doi.org/10.5281/zenodo.24129877)

**Theorem.** The logarithmic densities of $G$ and of every $G_Y$ exist, with
```math
d_{\log}(G)=\lim_{Y\to\infty}d_{\log}(G_Y).
```
If $\sum_p b_p$ diverges, then for every fixed $h$ the set where $q_n$ has at most $h$ distinct prime divisors has logarithmic density zero. If the sum converges, then for every $Y$,
```math
0\le d_{\log}(G_Y)-d_{\log}(G)\le\sum_{p>Y} b_p .
```

## Logarithmic time and the first period

Take $t$ uniform on $[0,T]$ and put $n=\lfloor e^t\rfloor$. The interval giving a single integer $n$ has length $\log(1+1/n)$. Replacing this by $1/n$ costs $O(1)$ in total before normalization, uniformly over all subsets of indices, since the individual differences are $O(1/n^2)$. The last partial cell changes the total by at most one. Probabilities in this model therefore give the usual logarithmic densities in the limit.

Write $L=\log p$. The event $p\mid q_n$ is absent on $[0,L)$ and on each subsequent period $[jL,(j+1)L)$ consists of the translates by $jL$ of the intervals $[\log d,\log(d+1))$ for $d\in B_p$. Indeed these exponentiate to intervals with integer endpoints on which precisely the indicated base-$`p`$ digit leads. Each complete occupied period contributes length $Lb_p$.

**Uniform bound.** For every $T>0$ the measure of this event in $[0,T]$ is at most $Tb_p$. For $T<L$ it is zero. Otherwise, writing $T=jL+u$ with $0\le u<L$, there are $j-1$ complete occupied periods and at most one additional period's worth in the remainder. The total is at most $jLb_p\le Tb_p$. Omitting the first period is essential to this uniform estimate.

## Finite primes and pairs

For finitely many primes the phases $t/\log p$ modulo one are equidistributed on the compact subgroup given by the closure of their simultaneous flow. One way to see this is to average each torus character over $[0,T]$. The average tends to zero if its frequency is nonzero and is one otherwise, which gives Haar integration on that subgroup. Each coordinate marginal is uniform on the circle. The finitely many digit boundaries consequently have measure zero and the averages of the finite intersection indicators converge. Removing the initial periods changes the total time by only a bounded amount for each fixed finite family.

For distinct primes $p,q$ the two phases are equidistributed on the whole two-dimensional torus: a nonzero integral frequency relation would make $\log p/\log q$ rational, contradicting unique factorization. The two cancellation indicators are therefore pairwise independent in the limiting logarithmic distribution. Higher-order independence is unnecessary.

## Passing to all primes

If the sum of $b_p$ converges, the probability that any prime above $Y$ divides $q_n$ is at most $\sum_{p>Y}b_p$, uniformly in $T$, by the uniform bound. Finite-cutoff convergence now gives the theorem in this case.

If the sum diverges, count prime divisors up to $Y$ by $W_Y$. Its finite-family limiting mean is $M_Y=\sum_{p\le Y}b_p$ and its variance is $\sum_{p\le Y}b_p(1-b_p)\le M_Y$, by pairwise independence. For $M_Y>h$, the upper logarithmic density of indices with at most $h$ distinct prime divisors of $q_n$ is at most $M_Y/(M_Y-h)^2$, by Chebyshev's inequality applied to $W_Y$. This tends to zero. Taking $h=0$ also bounds $d_{\log}(G_Y)$ and gives the limit assertion.

This dichotomy applies without deciding convergence of the series over the true bad digits. A zero logarithmic density permits an infinite set of equalities, as Shiu's predicted order of growth illustrates.
