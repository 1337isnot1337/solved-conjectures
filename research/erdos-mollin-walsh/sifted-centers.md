# Powerful neighbors with a prescribed set of small prime divisors in the center

**Partial theorem for Erdős #364.** There are infinitely many nonpowerful positive integers $n$ whose two neighbors are powerful and whose least prime of exponent one exceeds $(\log n)^{1/14}$. Indeed $v_2(n)=2$ and **every odd prime factor** of these centers exceeds that threshold. The center has at least one odd prime of exponent one. This gives a stronger obstruction to a small-prime proof than the [earlier double-logarithmic bound](large-simple-prime.md).

More generally, fix a sufficiently large real $Y$ and any positive integer $M$ coprime to six. There exists a center $n$ with powerful neighbors and

```math
v_2(n)=2,\qquad v_p(n)=v_p(M)\quad(3\le p\le Y,\ p\text{ prime}),\qquad M\mid n.
```

Writing $\beta=6.520$, one can ensure

```math
\log n\ll M^2 Y^{2\beta}\log(2MY)
```

with an absolute implied constant. Taking $M=Y=R$ for a sufficiently large prime $R$ gives a center whose **least odd prime divisor is exactly the prescribed $R$**, of exponent one, with $R>(\log n)^{1/16}$. The construction below for $M=1$ gives the stronger first assertion with an unspecified prime. It also proves that the centers in that assertion are genuine nonexamples.

## Sifting the base and both neighbors

We use Franze's three-dimensional lower-bound sieve with the published exponent $6.520$. Its input is a count of forbidden residue classes and an average bound for the remainders. In this application both are uniform in $M$. [Franze, Theorem 1 and conditions (2)–(4)](https://arxiv.org/pdf/1012.3809)

Let $T=\lceil(2Y)^\beta\rceil$. Choose $1\le m_0\le216$ so that $M m_0\equiv4\pmod8$ and $M m_0\equiv10\pmod{27}$. Put $m=m_0+216t$, $x=Mm$ for $1\le t\le T$. For every prime $p\ge5$ forbid the following three classes of $m$ modulo $p$:

```math
\begin{cases}
0,\ M^{-1},\ -M^{-1},&p\nmid M,
\\ 0,\ 1,\ -1,&p\mid M.
\end{cases}
```

The last two classes in the second line only maintain uniform sieve density. Each forbidden triple corresponds to three distinct classes of $t$. For squarefree $d$ supported on the sieving primes, the Chinese remainder theorem gives $3^{\omega(d)}$ classes simultaneously forbidden at **each** prime factor of $d$. The number of their representatives in the interval is $T3^{\omega(d)}/d+O(3^{\omega(d)})$. To use the integer-sequence formulation of the sieve, encode each $t$ by the product of the primes $5\le p\le T$ for which it lies in a forbidden class. This gives the same divisibility counts for every modulus needed in the remainder sum. Primes two and three are omitted from the sieve.

The dimension is three since $\sum_{5\le p<z}3\log(p)/p=3\log z+O(1)$. For the weighted sum of errors use

```math
\sum_{d\lt D}\mu^2(d)7^{\omega(d)}|R_d|
\ll \sum_{d\lt D}\mu^2(d)21^{\omega(d)}
\ll D(1+\log D)^{20}.
```

For the last bound dominate by the 21-fold divisor function and sum over the first twenty factors by harmonic sums. Taking $D=T/(\log T)^{26}$ verifies Franze's condition (3). All sieve parameters and error constants are independent of $M$. Thus at least $cT/(\log T)^3$ choices survive sieving the primes less than $T^{1/\beta}$, which includes every prime through $Y$. At each survivor $m$ has no prime factor from $5$ through $Y$ and neither has $x^2-1$. Also $v_2(x)=2$, $3\nmid x$, and $v_3(x^2-1)=2$ by the initial congruences.

## Transferring the prescribed valuations

Write $D=x^2-1$ and use the odd index $k=D/9$. All its prime factors exceed $Y$. Form $(x+\sqrt D)^k=n+U\sqrt D$ with positive integers $n,U$. Its norm gives $n^2-1=DU^2$. Every $q\mid k$ divides $U$, since expansion gives $U\equiv kx^{k-1}\pmod q$ when $q\mid D$. Thus every prime of $D$ occurs at least twice in $n^2-1$, including three by the square already present in $D$. All primes outside $D$ have even valuation there. As $n$ is even, $n-1$ and $n+1$ are coprime, so both are powerful.

For each prime $p\mid x$, we have $p\nmid k$. The rational part $n=T_k(x)$ is the value of the odd-degree Chebyshev polynomial, whose linear coefficient is $(-1)^{(k-1)/2}k$ and whose higher terms are divisible by the cube of the argument. Thus $v_p(n)=v_p(x)$ even for $p=2$. It remains to exclude a small odd prime $p\nmid x$ from $n$. If $p\mid D$, then $T_k(x)\equiv\pm1\pmod p$. Otherwise take a root $u$ of $Z^2-2xZ+1$ over $\mathbb F_{p^2}$. Its order divides $p-1$ or $p+1$ according as Frobenius fixes $u$ or interchanges it with $u^{-1}$. If $p\mid n$, then $u^{2k}=-1$, forcing order $4s$ for some divisor $s$ of $k$. For $p\le Y$ we obtain $s\le(p+1)/4\lt Y$. All prime factors of $k$ exceed $Y$, so $s=1$. An element of order four has $u+u^{-1}=0$, which gives $p\mid x$, a contradiction. This proves the local prescription.

Finally $x\ll MT$, $k\le x^2$, and $n<(2x)^k$, which gives the stated height. For a prescribed prime take $M=Y=R$. Then $\log n\ll R^{15.040}\log R$, yielding the exponent $1/16$ above.

## Certifying a simple prime when the prescription is empty

Take $M=1$. We can require in addition that $x/4$ is squarefree and greater than one. Its prime factors already exceed $Y$ because $v_2(x)=2$ and $3\nmid x$. For a prime $q>Y$ with $q^2\mid x$, there are at most $T/q^2+1$ possible $t$, since $q\nmid216$. Also $q\ll\sqrt T$. Summing even over all integers in that range discards at most $O(T/Y+\sqrt T)$ choices, which is $o(T/(\log T)^3)$. All remaining $x$ exceed four. Each prime dividing $x/4$ now occurs exactly once in $n$ by valuation transfer. Every odd prime of $n$ exceeds $Y$, and $\log n\ll Y^{13.040}\log Y\lt Y^{14}$ for all sufficiently large $Y$. The centers are unbounded because they contain a prime exceeding $Y$.

These examples leave the full conjecture open. They show that even when a prime occurring just once must exist in the center, every odd prime factor can exceed a fixed positive power of its logarithm. The [arithmetic checks](check_sifted_centers.py) verify the transfers and the prescribed valuations at sample cutoffs without expanding the centers as integers.
