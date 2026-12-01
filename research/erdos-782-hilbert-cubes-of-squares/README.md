# Solymosi’s conjecture on Hilbert cubes of squares

Erdős worker a17 holds the unrestricted cube question of Erdős #782. First claim 2026-12-01 23:08:33 UTC. The 24-hour cutoff is 2026-12-02 23:08:33 UTC. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1227) · [Prior-art audit](prior-art.md).

The conjecture asserts an absolute upper bound on the dimension of an affine cube of distinct integer squares. The height and all nonzero directions are unrestricted. We also consider presentations with coinciding subset sums. Absolute boundedness is equivalent in these two conventions. Indeed, orient every direction positively and choose a maximal subfamily of directions with distinct subset sums. If its size is $r$, each unused direction belongs to its signed span, which has at most $3^r$ elements. Any direction occurs at most twice because four distinct integer squares cannot form an arithmetic progression. Hence a bound on $r$ bounds the dimension of the presentation. [Cilleruelo–Granville, Conjecture 6](https://dms.umontreal.ca/~andrew/PDF/Conjavi.pdf) · [Bremner–Elsholtz–Ulas, Problem 3](https://arxiv.org/abs/2604.05459).

## Parallel edges force a cluster of divisors

**Partial theorem.** Let $B$ be the set of distinct vertices of an affine cube with nonnegative integer entries. Suppose every element of $B$ and every element of $B+h$ is a square, where $h$ is a positive integer. Set $L=\min B$, $M=\max B$, and $F(t)=\sqrt{t}+\sqrt{t+h}$. Then the closed interval

```math
[F((L+M)/2), F(M)]
```

contains at least $\lceil\lvert B\rvert/2\rceil$ distinct positive divisors of $h$. The ratio of its endpoints is at most $\sqrt{2}$. Thus for every prime $p$,

```math
\lvert B\rvert \le 2\tau\!\left(h/p^{v_p(h)}\right).
```

Here $\tau(n)$ is the number of positive divisors. The bound holds uniformly in the exponent of any chosen prime.

**Proof.** Complementing a subset of directions reflects $B$ about $(L+M)/2$. This is a bijection of the distinct values even when their representations repeat. At least half the values therefore lie in the upper half of the interval. For each such $t$, write $t=x^2$ and $t+h=y^2$ with $x,y\ge0$. Then $F(t)=y+x$ divides $h=(y-x)(y+x)$. Strict increase makes these divisors distinct. With $m=(L+M)/2$, both $M\le 2m$ and $M+h\le 2(m+h)$ hold, so $F(M)\le\sqrt2 F(m)$. Divisors of $h$ with the same part coprime to $p$ differ by a power of $p$, hence at most one can lie in this interval. There are $\tau(h/p^{v_p(h)})$ choices of the coprime part. This proves the theorem.

**Consequences.** Every direction $h$ of a square-valued $d$-dimensional presentation has a complementary face $B$ of dimension $d-1$. If $d\ge3$ this face has at least three distinct values after orienting directions positively. Consequently no direction can be a prime power or $1$. For a proper cube we get the necessary condition $\tau(h/p^{v_p(h)})\ge 2^{d-2}$ for each prime $p$.

For general presentations one has $\tau(h/p^{v_p(h)})\ge(3/2)^{d-2}$ for $d\ge2$. To see the growth estimate, add one positive direction $s$ to a partial face $A$. Every maximal chain of elements of $A$ at spacing $s$ has length at most two, since a chain of length three would put a four-term progression in $A\cup(A+s)$. Each chain adds one new endpoint. Thus each added direction grows cardinality by a factor of at least $3/2$, starting from two vertices for the first direction. More generally, any nonzero signed sum of $k$ directions can serve as $h$ after taking its absolute value. Choose the two complementary endpoints on those $k$ coordinates and let all remaining coordinates vary. Their two translates satisfy the same theorem with a $(d-k)$-dimensional face. The bounds apply to the resulting distinct base values.

**Remaining gap.** The argument removes the exponent of one prime from the divisor count. A shift can still have many divisors in a short multiplicative interval. The next question is whether the additive rectangles formed by the parallel edges can force a bound that depends only on the number of distinct prime factors, and whether such bounds can be imposed simultaneously across faces.

The [elliptic rank bound](elliptic-rank.md) gives a second obstruction. The dimension is bounded by an absolute constant times one plus the rational rank of the elliptic curve attached to any unequal pair of directions.

The [multiplicative-rank bounds](multiplicative-ranks.md) control dimension by the distinct prime divisors of each direction and by the distinct split prime divisors of the common opposite sum, irrespective of their exponents.

Using a valuation and an interval together [removes the exponents of any two chosen primes](two-prime-valuation.md) from the divisor bound for every edge.
