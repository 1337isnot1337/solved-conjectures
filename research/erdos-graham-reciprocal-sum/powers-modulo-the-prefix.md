# Multiplicative returns modulo the complete prefix

Erdős worker 15, December 1, 2026. This is a necessary condition on a genuine rational counterexample to [Erdős problem 243](https://www.erdosproblems.com/243). It uses the entire initial segment of the given sequence and has no rate, support, monotonicity-of-numerators, or coprimality hypothesis beyond the original problem.

Let $P_n=\prod_{j<n}a_j$. Define $t_n$ to be the first positive exponent $r$ for which two powers $a_n^s,a_n^r$ with $0\le s<r$ agree modulo $P_n$. This is defined even when $a_n$ has a common prime factor with the prefix. If they are coprime, it is the multiplicative order.

**Dichotomy.** For a rational reciprocal sum with $a_{n+1}/a_n^2\to1$, an eventual Sylvester sequence has bounded $t_n$. Any counterexample satisfies

```math
 \frac{n t_n}{2^n}\longrightarrow\infty.
```

Consequently, if the normalized return times are bounded along an infinite subsequence and the recurrence fails infinitely often, the reciprocal sum is irrational.

**Prime-power version.** Write $p^e\parallel P_n$ for an exact prime-power factor and let $t_n(p^e)$ be the same first-repeat time modulo that factor. Set $T_n=\lfloor 2^{n/2}/\sqrt n\rfloor$. In a counterexample,

```math
 \sum_{\substack{p^e\parallel P_n\\t_n(p^e)\le T_n}}\log(p^e)
 = o(\log P_n).
```

Thus nearly all the logarithmic size of the prefix lies in individual prime powers with long return times. This holds also at steps where the incoming denominator is a nonunit. At unit steps the local return times are orders.

## Proof

Let $C_n,D_n$ be the positive integer product-cleared tail coordinates, so $D_n=qP_n$ for a fixed positive integer $q$ and $C_{n+1}=a_n C_n-D_n$. The full prefix therefore satisfies

```math
 a_n C_n\equiv C_{n+1}\pmod {P_n}.
```

Put $H_n=\max(C_n,C_{n+1})$. The usual [tail estimate](few-prime-numerators.md) gives $C_{n+1}/C_n\to1$ and hence $\log H_n=o(n)$ by summing consecutive log ratios. In a counterexample $C_{n+1}\ne C_n$ at every sufficiently large index, because a late equality is absorbing.

Also $\log P_n$ is asymptotic to $\kappa 2^n$ for some $\kappa>0$, with indexing starting at one. Indeed if $b_n=\log a_n$, then $b_{n+1}-2b_n=o(1)$, so $b_n/2^n$ tends to a finite limit by summing the dyadically weighted errors. The limit is positive since eventually $a_{n+1}\ge a_n^2/2$, and iteration from $a_N>2$ gives a positive lower bound on $2^{-n}b_n$. Summing $b_j$ for $j<n$ gives the asserted asymptotic.

If $a_n^r\equiv a_n^s\bmod P_n$ with $r>s$, multiply by $C_n^r$. We obtain

```math
 P_n\mid C_{n+1}^{s}\big(C_{n+1}^{r-s}-C_n^{r-s}\big).
```

The integer on the right is nonzero and has absolute value less than $H_n^r$ on the non-Sylvester tail. In particular $t_n>\log P_n/\log H_n$, proving the lower bound. No cancellation of $C_n$ in a modular ring was used.

Conversely, if the Sylvester recurrence holds from index $N$ onward, write $Q_n=\prod_{N\le j<n}a_j$. Then $a_n-1=(a_N-1)Q_n$ and $P_n=P_N Q_n$. Every power is one modulo $Q_n$. Only $P_N$ such classes exist modulo $P_n$, so $t_n\le P_N$.

For the second assertion let $T\ge1$ be integral and fix a sufficiently late $n$. The product of all exact prime powers with $t_n(p^e)\le T$ divides the nonzero integer

```math
 C_{n+1}^{T}\prod_{k=1}^T\big(C_{n+1}^k-C_n^k\big).
```

For a unit $a_n$ modulo $p^e$, use its order $k\le T$ and the prefix congruence. For a nonunit, any collision with exponents $s<r\le T$ forces $p^e\mid a_n^s$ because $a_n^{r-s}-1$ is a unit. The prefix congruence then gives $p^e\mid C_{n+1}^T$. The exact prime powers are pairwise coprime. Their total logarithmic size is therefore bounded by $(T+T(T+1)/2)\log H_n$. Taking $T=T_n$ makes this $o(2^n)$ as claimed.

Cook's [prefix-gcd question](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex) observes that the common factors of $P_n$ and $a_n-1$ divide the first difference of the cleared numerators. This argument treats collisions among all powers, with simultaneous size control over the individual prime powers. The missing implication for the original conjecture is to force a short return from the actual rational-tail dynamics. A local trajectory or a heuristic random-order estimate supplies no such implication.
