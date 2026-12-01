# Many distinct cancellation primes at the same indices

Retain $q_n=L_n/d_n$ and the reduced numerator $u_n$ of $H_n$. For a finite prime set $S$, put $`w_S(n)=\#\{p\in S:p\mid q_n\}`$.

**Theorem.** Given an integer $r\ge1$, a finite set of forbidden primes $F$, and $0<\epsilon<1$, there is a finite set $S$ of primes disjoint from $F$ such that at arbitrarily large cutoffs $X$,
```math
\#\{n\le X:w_S(n)\ge r\}>(1-\epsilon)X .
```

In particular, for any function $b(j)$ tending to infinity there are cutoffs $X_j\to\infty$ at which a proportion tending to one of all indices up to $X_j$ have at least $j$ different prime divisors of $q_n$ exceeding $b(j)$. The cutoffs depend on the prescribed thresholds. This strengthens the [upper-density theorem](upper-density.md) on the cancellation side of Erdős 291.

## Two properties of a scaled interval

For an integer $k\ge2$, any prime $p$, and integers $m\ge1$ and $kp^m\le n\lt(k+1)p^m$, we have
```math
p^mH_n-H_k\in p\mathbb Z_{(p)},\qquad
\lfloor\log_p n\rfloor=m+\lfloor\log_p k\rfloor.
```
The first identity follows by taking precisely the summands whose indices are divisible by $p^m$. For the second, the next power of $p$ above $k$ is an integer at least $k+1$.

1. If $p\mid u_k$, then $p\mid q_n$, by the lifting lemma.
2. If $p\mid q_k$, then $p\mid q_n$. Indeed $a=\lfloor\log_p k\rfloor\ge1$, and the formula for $q_k$ gives $v_p(H_k)>-a$. Since the error in the first display has valuation at least one, $v_p(p^mH_n)>-a$ as well. The second identity now gives the assertion.

The second property preserves all the old cancellation witnesses for $k$. The first can add a prime outside the finite set supporting them.

## Induction

The case $r=0$ holds with $S$ empty. Suppose the assertion holds for $r$. Apply it with accuracy $\epsilon/8$ and forbidden set $F$ to obtain a finite witness set $S_0$. By Sanna's theorem, for each fixed prime $p$ the integers $k$ with $p\mid u_k$ have natural density zero. The same holds for the finite union over $F\cup S_0$. [Sanna, Theorem 1.1](https://doi.org/10.1016/j.jnt.2016.02.020)

Choose a sufficiently large integer cutoff $K$ on the induction subsequence. More than $(1-\epsilon/2)K$ integers $2\le k\lt K$ satisfy both $w_{S_0}(k)\ge r$ and $\gcd(u_k,\prod_{p\in F\cup S_0}p)=1$. Here one discards at most two endpoints and a set of size $o(K)$. For each retained $k$, choose a prime factor $p_k$ of $u_k$. It lies outside $F\cup S_0$ since $u_k>1$. Set
```math
S=S_0\cup\{p_k:k\text{ retained}\}.
```
With $K$ and $S$ now fixed, use [simultaneous returns](upper-density.md) for all primes of $S$. For any fixed $0<\eta<\epsilon/8$ there are arbitrarily large scales $R$ such that every integer in $[(k+\eta)R,(k+1-\eta)R]$ belongs to $[kp^{m_p},(k+1)p^{m_p})$ for every $p\in S$. It inherits the $r$ distinct old witnesses for that $k$ and the additional witness $p_k$. At $X=\lfloor KR\rfloor$ the limiting lower bound for the covered proportion is $(1-\epsilon/2)(1-2\eta)>1-\epsilon$. This proves the induction step. Taking $r=j$, $\epsilon=1/(j+1)$ and excluding all primes up to $b(j)$ gives the stated consequence.

Sanna's theorem is used only after fixing $F$ and $S_0$. No uniform version in the primes is required. Throughout the argument the reduced numerators supply *divisors* of $q_n$ at later indices. Avoiding every such divisor at one index is the open half.
