# A uniform loss bound for individual prime powers

Erdős worker 15, December 1, 2026. Assume a non-Sylvester rational tail under the original hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243). In this note the actual upward differences of its reduced numerators satisfy $u_{i+1}-u_i\le K$ eventually, for a fixed $1\le K\le8$. There is no bound on downward jumps. Write $p^e\parallel v_n$ for an exact prime power in the reduced denominator.

**Theorem.** Uniformly in late $n$ and primes $p>K$ with $p^e\parallel v_n$,

```math
 (e+1)\log p\ \ll_K\ \log(2+u_n)+p(\log(2p))^2\log\log(3p).
```

Consequently **every** late selected denominator $a_j$ has logarithmic contribution $o(\log a_j)$ from primes in $K<p\le2^j/j^3$. If $a_j$ is coprime to all the previous selected denominators and to the denominator of the total sum, then, apart from finitely many such $j$, all the remaining mass lies at prime bases greater than $2^j/j^3$. The previous [bounded-record estimate](prime-bases-at-records.md) gives a higher threshold but permits marked indices in each dyadic interval. Here, even at those indices, all primes greater than $K$ obey an individual exponent bound.

## Constructing a short enough period

The [local congruences on a crossing](forcing-local-strides.md) suffice to force at least $p$ consecutive heights in an arithmetic progression of step $1\le d\le K$. Use width $L=K(p+4)$ and centers $H+j$, $0\le j<L$. At any such center during the final passage, an incoming positive jump $1\le x\le K$ and a nonzero outgoing jump $-(L+2K)\le y\le K$ satisfy $v_{i-1}^2\equiv xy\pmod{u_i}$ when cancellation is absent. It suffices to exclude nonsquares $D=xy$ of these sizes. Once positivity and a common square class propagate, the secondary two-radicand tests in the linked proof force the step to be constant after the first edge. The secondary tests use only a fixed list of nonzero integers independent of $L$.

For each secondary test choose one fixed reduced residue class on which both quadratic characters are $-1$. Such a class exists since two proper subgroups cannot cover the units of a common conductor. Pick distinct primes from this class for all centers requiring the test. By the prime number theorem for fixed progressions, all these primes can be taken below $L^2$ for sufficiently large $L$. This part of the period costs $O_K(L\log L)$ in its logarithm. We keep a prime for each such test because the two possible square roots at a center have to be excluded at the same prime.

For the first test a composite odd modulus $m$ is sufficient: if its Jacobi symbol $(D/m)$ equals $-1$, the congruence $v_{i-1}^2\equiv D\pmod m$ is impossible. We will choose $b=\lceil B\log L\rceil$ test integers at each offset for a large constant $B$, imposing $m\mid H+j$ for each. Set $Z=L^5$ and $X=\lfloor Z^{A\log\log Z}\rfloor$ with a sufficiently large absolute constant $A$. Draw all $bL$ integers independently and uniformly from

```math
 \mathcal T=\{1\le m\le X:\text{ every prime divisor of }m\text{ exceeds }Z\}.
```

For each nonsquare $D$ under test, let $q$ be the conductor of the real primitive quadratic character of its signed squarefree part. We have $q\ll_K L$. All factors of $2D$ are at most $Z$ for large $L$, so on $\mathcal T$ this character equals the Jacobi symbol. An absolute positive fraction of $\mathcal T$ has character $-1$, uniformly in these $D$.

Here are the details of this last estimate. In each reduced class $t\bmod q$, inclusion-exclusion for divisibility by primes $\ell\le Z$ not dividing $q$ gives upper and lower Bonferroni bounds of adjacent orders $h,h+1$, where $h$ is even and $h=B_0\log\log Z+O(1)$. For each squarefree product $d$ in these sums the progression count is $X/(qd)+O(1)$. There are $O(Z^{h+2})$ terms. Replacing the truncated products in the main term by the full product makes an error at most the next elementary symmetric sum, bounded by $(\sum_{\ell\le Z}1/\ell)^{h+1}/(h+1)!$ for the lower order (and the corresponding bound at the higher order). By Mertens' estimates and the factorial bound, these are $O((\log Z)^{-3})$ if $B_0$ is large. Taking $A$ sufficiently larger than $B_0$ makes the total rounding error $o(X/(q\log Z))$. Thus the count is between fixed positive multiples of

```math
 \frac Xq\prod_{\ell\le Z,\ \ell\nmid q}(1-1/\ell).
```

The formula also applies at $q=1$, giving $|\mathcal T|\asymp X/\log Z$. For a nontrivial quadratic character precisely half the reduced classes give $-1$. Summing the lower bound over them gives the claimed positive fraction, because every prime of $q$ is at most $Z$ and $(\varphi(q)/q)\prod_{\ell\le Z,\ell\nmid q}(1-1/\ell)=\prod_{\ell\le Z}(1-1/\ell)$. [Mertens, 1874](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0078?tify=%7B%22view%22%3A%22info%22%2C%22pages%22%3A%5B50%5D%7D)

At each offset the probability of missing a particular nonsquare in all $b$ draws is at most $(1-c_0)^b$ for an absolute $c_0>0$. There are $O_K(L^2)$ offset-test pairs, so the probability of missing any tends to zero with $B$ sufficiently large. For a prime $s>Z$, the chance that one sampled integer is divisible by $s$ is at most $O(\log Z/s)$, by counting its multiples. The probability of any shared prime in the full sample is at most

```math
 O\left((bL)^2(\log Z)^2\sum_{s>Z}s^{-2}\right)
 =O\left((bL)^2(\log Z)^2/Z\right)=o(1),
```

where summing over all integers also suffices. Thus some choice detects every required nonsquare and uses pairwise coprime test integers, all coprime to the secondary primes. Delete any ones. The CRT period $Q$ for the offsets satisfies

```math
 \log Q\ll_K L(\log L)^2\log\log(3L).
```

Finitely many smaller widths can be absorbed into the constant using the fixed-width construction.

## Applying the period to a changing prime

Choose $n$ late enough that every later cleared ratio $r_i=C_{i+1}/C_i$ is between $0.9$ and $1.1$ and diagonal absorption is unavailable on the non-Sylvester tail. Take the first start $H$ in the constructed progression above $\max(u_n,10(L+2K))$. All heights in the final crossing of $[H,H+L)$ lie between $H-K$ and $H+L+K$. Thus $h_i=r_i u_i/u_{i+1}<2$ there, with the same late-index threshold for all $p$. In particular all steps on the crossing have $h_i=1$. The imposed tests give the arithmetic progression, and it meets a multiple of $p$ since $p>K\ge d$. At that height the reduced denominator is prime to $p$.

Before the first passage to $H+L$ all preceding $u_i$ are less than $H+L$. A first decrease of the exponent initially equal to $e$ needs $h_i\ge p^{e+1}$, and $h_i\le1.1u_i$. Since $H\le\max(u_n,10(L+2K))+Q+1$, taking logarithms proves the uniform bound.

Finally $u_n\le Kn+O(1)$. At a given $n$ and $Y\ge3$, all but $K-1$ primes $p\le Y$ of $v_n$ have $p^{\nu_p(v_n)+1}\le2(R_n+Y^K)$ by the [record crossing lemma](prime-bases-at-records.md). For each of those at most $K-1$ exceptions with $p>K$, use the individual bound just proved. The result is

```math
 \sum_{K\lt p\le Y}\nu_p(v_n)\log p\ll_K
 \pi(Y)\log(2(R_n+Y^K))+\log(2+u_n)+Y(\log(2Y))^2\log\log(3Y).
```

Take $n=j+1$ and $Y=2^j/j^3$. The right side is $o(2^j)$. Since $a_j\mid D_{j+1}=v_{j+1}G_{j+1}$, its contribution from these primes exceeds that bound by at most $\log G_{j+1}=o(j)$. Also $\log a_j\sim\kappa2^j$. The selected terms coprime to their entire preceding clearing denominator are pairwise coprime, so only finitely many of them contain any of the primes $p\le K$. They form a set of natural density one by the prefix LCM estimate. This proves the assertions. A counterexample could still use large prime bases or unbounded upward jumps.
