# Unconditional simultaneous squarefreeness of the allowed differences

Fix $C_0>0$. There is an absolute $c>0$ such that every sufficiently large interval $[5\cdot2^{K-2},7\cdot2^{K-2}]$ contains exponentially many odd integers $n$ with all of the following properties.

* All $K$ allowed differences $n-2^k$ are squarefree and have least prime factor greater than $C_0K$.
* $n-2$ is composite, and all but $O_{C_0}(\log K)$ of the differences are composite.
* No prime of binary order at most $cK/\log K$ divides $n-2^t$ at **any** positive exponent $t$.

More precisely the logarithm of the count is $K\log 2-\log F+o_{C_0}(K)$, where $F$ is the product of the odd primes $p\le\min(C_0K,K+1)$ at which 2 is primitive. The theorem is unconditional.

There is also a simultaneous version under GRH. For every fixed $1<\lambda<2\log2/(3A)$, where $A$ is Artin's constant, one may impose squarefreeness in the [pairwise-coprime theorem](pairwise-coprime.md) with the same count exponent $\log2-A\lambda$. Here the upper endpoint is about 1.236. In this version even prime factors belonging to different allowed differences are distinct.

## An unconditional upper bound for the forced modulus

A primitive-root prime for 2 has $(2/p)=-1$. Among primes with this sign, the ones splitting completely in $L=\mathbb Q(\zeta_3,2^{1/3})$ cannot have primitive root 2: they are 1 modulo 3 and 2 is a cube. The splitting field of $X^3-2$ has group $S_3$, since it is an irreducible cubic of nonsquare discriminant $-108$. Its only quadratic subfield is $\mathbb Q(\sqrt{-3})$. Thus it is disjoint from $\mathbb Q(\sqrt2)$, and Chebotarev in their fixed compositum gives density $1/12$ for primes splitting in $L$ and inert in $\mathbb Q(\sqrt2)$. The inert primes alone have density $1/2$. Partial summation gives, unconditionally,

```math
\log F\le (5/12+o(1))K.
```

This finite exclusion is the first odd-prime correction in Artin's density calculation. Its role here is the strict inequality $5/12<(2/3)\log2$. [Hooley, *On Artin's conjecture*](https://doi.org/10.1515/crll.1967.225.209)

## The underlying sieve without GRH

Write $C=C_0$ and $b=(\log2-5/12)/12$. Use the progression and residue filters in the [logarithmic-prime proof](logarithmic-primes.md), with cutoff $CK$, smoothness parameter $b/(20(C+1))$, and a forcing prime $r\in(K^4,2K^4)$ of order greater than $K$. Such an $r$ exists since all primes of order at most $K$ have total logarithm $O(K^2)$. As before let $F_0$ be $F$ enlarged by the fixed odd prime factors of the exceptional modulus, and impose odd parity, $F_0\mid n$ and $n\equiv2\pmod r$. The number $H$ of progression entries satisfies $\log H=K\log2-\log F+O_C(\log K)$ and $H\ge e^{10bK}$. For primes outside $F_0$ up to $CK$, exclude the whole subgroup when 2 is nonprimitive, and otherwise exclude the first $K$ powers. The small-prime proof gives density $\rho=e^{-o_C(K)}$ and relative error exponentially small in $K$ on every subprogression of length at least $e^{4bK}$ whose step is coprime to its filter modulus. This includes primitive-root primes immediately above $K+1$, for which the product of principal Fourier coefficients was estimated in that proof.

For the middle primes take $D=cK/\log K$, $c=b/10000$, and $Z=K^6$. The [Bonferroni calculation](pairwise-coprime.md) applies without a hypothesis here: the sum of the middle weights is at most

```math
D\sum_{CK\lt p\le Z}1/p\le (\log6+o(1))cK/\log K
```

by Mertens' theorem, below one hundredth of its truncation order $J\sim bK/(12\log K)$. Thus before removing the primes above $Z$, the set $\mathcal B$ passing the small and middle filters has size $(1+o(1))H\rho V=: (1+o(1))N$, where $V=e^{-o(K)}$ is the middle product. In the index variable of the progression, every residue modulo $l\le e^{bK}$ coprime to **the small and middle filter primes** contains $(N/l)(1+O(e^{-c_1K/\log K}))$ members. This follows by the identical two truncations, since their lengths and local CRT counts do not depend on how the small total middle weight was obtained. In particular this holds for primes below $Z$ that do not participate in a filter, and for $l=r$ on the progression index. The large short-order primes above $Z$ remove $o(N)$ entries, by the same direct bounds using their number $O(K^2)$. The upper-bound sieve on a single difference in that proof also applies verbatim, giving at most $O(N\log K)$ prime differences summed over all $n\in\mathcal B$ and $1\le k\le K$. The only conditional ingredients of the earlier construction were the large-order cutoff estimate and the asymptotic for $\log F$; the bounds above replace both here.

## Removing large squares

Put $X=2^{K+1}$ and $Y=X^{1/3}$. For an $n$ in our interval all differences are positive and smaller than $X$. The estimate on the forced modulus gives

```math
F\le X^{2/3-\epsilon},\qquad N=(X/F)X^{-o(1)}
```

for some fixed $\epsilon>0$. Under GRH in the simultaneous version, use instead $F$ from the pairwise-coprime theorem, with $\log F=(A\lambda+o(1))K$. The stated condition on $\lambda$ gives the same strict margin. All the following bounds hold in both settings.

A square of a prime $p\le CK$ is already impossible. For middle filter primes up to $Z$ even the first power is excluded. The forcing prime $r$ can divide only $n-2$, because its order exceeds $K$ (in the conditional construction it exceeds $\lambda K$). A second factor of $r$ imposes one congruence modulo $r$ on the progression index. It removes $O(N/r)$ entries. Any remaining prime $CK<p\le e^{bK/2}$ is coprime to the step and filter moduli, or is a short-order filter prime already removed. Each forbidden square gives one class modulo $p^2$ per exponent. The progression count above shows a total loss

```math
\ll NK\sum_{p>CK}p^{-2}\ll N/\log K=o(N).
```

For $e^{bK/2}<p\le Y$, count directly in the original progression at cost $O(H/p^2+1)$ per prime and exponent. The sum is $O(KH e^{-bK/2}+KY)=o(N)$ by the strict margin.

Finally $p>Y$ and $p^2\mid n-2^k$ imply $n=2^k+p^2v$ with $1\le v\le X/Y^2$. Modulo the odd squarefree $F$ we have $p^2v\equiv-2^k$. Thus $v$ is invertible modulo $F$, and for fixed $v,k$ the possible $p$ occupy at most $2^{\omega(F)}$ classes modulo $F$, since a nonzero quadratic has at most two roots at each prime. Counting **all integers** in these classes up to $\sqrt{X/v}$ bounds the loss by

```math
\ll K\,2^{\omega(F)}
\left(\frac{X}{FY}+\frac{X}{Y^2}\right)
\le X^{o(1)}\left(\frac{X^{2/3}}F+X^{1/3}\right)=o(N).
```

Here $\omega(F)=O(K/\log K)$ since all its prime factors are $O(K)$. This argument counts square divisibility across the entire range, including primes larger than the length of a filtered progression.

Only $o(N)$ inputs have been discarded in the square and short-order steps. The average upper bound on prime differences still applies, so a positive proportion have at most the stated multiple of $\log K$ prime differences. This proves the lower count. A counted integer must be divisible by $F$, since missing a primitive-root prime $p\le\min(C_0K,K+1)$ gives a divisor at some allowed exponent, with the difference greater than $p$ throughout the interval. This gives the matching upper count. The unconditional result rules out any argument requiring a square divisor of an allowed difference at every sufficiently large noncandidate.
