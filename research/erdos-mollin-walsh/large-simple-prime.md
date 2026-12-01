# Powerful neighbors with a large least prime of exponent one

**Partial theorem for Erdős #364.** There are infinitely many positive integers $n$ such that $n-1$ and $n+1$ are powerful, $n$ is not powerful, and its least prime of exponent one satisfies

```math
\min\{p:v_p(n)=1\}\gg (\log\log n)^2.
```

More precisely, for every sufficiently large integer $Y$ and **every** prime $R$ between $Y$ and $2Y$, a center exists with $v_R(n)=1$, no simple prime at most $Y$, and $\log\log n\ll\sqrt Y$. Here a simple prime is a prime of valuation exactly one. The constants are absolute. This controls the size of a witness in genuine nonexamples of the conjectured triple. The [fixed-base result](least-witness.md) gives a different bound while keeping the real quadratic field and its unit fixed.

## Constructing the base and the index

Put $Z=\sqrt Y$ and let $W$ be the product of primes at most $Z$. We will choose a positive base $x$ satisfying

```math
x\equiv0\pmod{4W^2},\qquad x\equiv R\pmod{R^2}.
```

Put $d=x^2-1$ and $\epsilon=x+\sqrt d$. No factorization of $d$ is required. Thus $d$ is odd and greater than one. No prime at most $Z$ divides $d$. Write $T_k(x)$ for the Chebyshev polynomial evaluated at $x$, the rational part of $\epsilon^k$.

An odd prime $p$ between $Z$ and $Y$ can have at most one prime $r>Z$ with $4r$ dividing $p-1$ or $p+1$. Exactly one of $p-1,p+1$ is divisible by four, and its quotient by four is less than $Z^2$. Call this $r$ the parent of $p$ if it exists. Then $2r\le p$, so repeatedly taking parents yields a finite chain.

For a parent $r$ of $p$, let $E_{p,r}$ be the classes $z\bmod p$ that are the half-trace $(u+u^{-1})/2$ of an element of multiplicative order $4r$ in $\mathbb F_{p^2}^\times$. There are at most $r-1$ such classes: in the cyclic group there are $\varphi(4r)=2(r-1)$ elements of this order, paired without fixed points by inversion. This bound does not require that every half-trace be in the prime field.

Define a set $B(x)$ of primes between $Z$ and $Y$, in increasing order. Include $p$ if either condition holds:

1. $x\bmod p$ is one of $0,1,-1$.
2. Its parent $r$ exists, $r\in B(x)$, and $x\bmod p\in E_{p,r}$.

Take the odd index $k=d\prod_{p\in B(x)}p$, and let $n=T_k(x)$. Every prime of $k$ exceeds $Z$. The norm calculation in the [fixed-base proof](least-witness.md) gives $n^2-1=d^3(U_k/d)^2$ and $4\mid n$, since $d\mid k$. Indeed if $\epsilon^k=n+U_k\sqrt d$, then $U_k\equiv kx^{k-1}\pmod d$. This works for nonsquarefree $d$ as well. Thus both neighbors are powerful.

To check the middle term, first observe that $x$ divides $T_k(x)$ because $k$ is odd. Every prime at most $Z$ therefore occurs at least twice. Suppose $Z<p\le Y$ divides $n$. We have $p\nmid d$ by the norm identity. If $x\equiv\pm1\pmod p$, the recurrence for Chebyshev polynomials would give $n\equiv\pm1\pmod p$, also impossible. Take a root $u$ of $u^2-2xu+1=0$ over $\mathbb F_{p^2}$. Its order $m$ divides one of $p-1,p+1$, since its Frobenius conjugate is either itself or its inverse. The identity $u^{2k}=-1$ implies $m=4s$ for an odd divisor $s$ of $k$. If $s=1$, the half-trace is zero and $p\in B(x)$. Otherwise $s$ is a single prime $r>Z$, since $s\le(p+1)/4<Z^2$ and all prime factors of $k$ exceed $Z$. This is the parent of $p$. If $r\mid d$ then $x\equiv\pm1\pmod r$, so $r\in B(x)$; all other prime factors of $k$ in this size range already belong to $B(x)$. Rule 2 now gives $p\in B(x)$.

In either case $p\mid k$. The congruence $T_p(z)\equiv z^p\pmod p$ and the linear coefficient $p(-1)^{(p-1)/2}$ show that $p\mid T_k(x)$ and $p\mid k$ imply $p^2\mid T_k(x)$, by composing $T_p$ with $T_{k/p}$. At the specified larger prime $R$, we have $R\nmid k$ because $R\mid x$, $R\nmid d$ and all primes in $B(x)$ are at most $Y$. As $v_R(x)=1$, the linear coefficient $k(-1)^{(k-1)/2}$ of $T_k$ gives $v_R(n)=1$.

## Bounding the price of the index

It remains to choose $x$ so that both the base and the prime product in $k$ have small logarithm. Pick the least nonnegative solution $x_0$ of the two displayed congruences and let $M=4W^2R^2$. Average over

```math
x=x_0+Mt,\qquad 1\le t\le H,\qquad
H=Y^{2+\lceil\log_2 Y\rceil}.
```

For fixed $p$, membership in $B(x)$ requires some ascending chain $r_0,\ldots,r_j=p$ of successive parents. At its first prime $x$ must lie in at most three residue classes. At each subsequent $r_i$ it must lie in at most $r_{i-1}-1$ classes. The primes are distinct and coprime to $M$. Their product is at most $H$, since each step at least doubles the preceding prime. By the Chinese remainder theorem each allowed combined residue of $t$ occurs at most twice its uniform proportion in this average. Hence the probability of this particular chain is at most

```math
2\frac{3}{r_0}\prod_{i=1}^j\frac{r_{i-1}-1}{r_i}\le\frac{6}{p}.
```

The bound also covers a chain of length zero. Looking backwards from $p$ the parent is unique, so there are at most $1+\log_2 Y$ possible starting vertices. By a union bound and linearity of expectation,

```math
\mathbb E\!\sum_{p\in B(x)}\log p
\le 6(1+\log_2Y)\sum_{2\le m\le Y}\frac{\log m}{m}
\ll (\log Y)^3.
```

Some base in the progression attains this bound. Chebyshev's elementary estimate $\sum_{p\le Z}\log p\ll Z$ gives $\log x\ll Z+(\log Y)^2\ll\sqrt Y$. Since $d=x^2-1$, also $\log k\ll\sqrt Y+(\log Y)^3\ll\sqrt Y$. Finally $n\le(2x)^k$, so $\log\log n\le\log k+\log\log(2x)\ll\sqrt Y$. The middle term tends to infinity because it is divisible by $R>Y$. This proves the theorem.

The construction forces one large simple prime explicitly. Establishing whether the middle term can have none at all is the original open question.

The [modular arithmetic check](check_large_simple_prime.py) tests the index and the specified simple prime on twelve sample bases, without constructing the large center as an integer.
