# Solymosi’s conjecture on Hilbert cubes of squares

**Update, 29 December 2026.** [Max Guillabert’s Lean proof](https://data.palomar-registry.org/entries/PALOMAR-2026-12-09-000017-v2.json) reports a negative answer to part (ii) of Erdős 782. The squares cannot contain Hilbert cubes with nonzero generators in every dimension. This bounds the dimension without determining the largest possible one. The finite studies below predate that result.

[Peilin Liu’s Theorem 1](https://github.com/peilinliu66-dev/number-theory-notes/blob/550a62e60cbfd12c7ab0c0f00f410b7700b7febb/JSP-000642.md#L15-L24) gives negative answers to both parts in writing. For a fixed bound on the variation of consecutive gaps, the length of a quasi-progression of squares is bounded independently of the minimum gap. The dimension bound for cubes allows coincident subset sums. [Section 2](https://github.com/peilinliu66-dev/number-theory-notes/blob/550a62e60cbfd12c7ab0c0f00f410b7700b7febb/JSP-000642.md#L38-L43) invokes OpenAI’s strong Bombieri–Lang claim and uniformity for curves of genus two. [Section 4](https://github.com/peilinliu66-dev/number-theory-notes/blob/550a62e60cbfd12c7ab0c0f00f410b7700b7febb/JSP-000642.md#L74-L76) credits Kitamura and Guillabert for related arguments. The [prize submission](https://github.com/TheJustinSunPrize/awards/pull/5768) is a record of the claim. I have not checked the proof or its inputs.

**Partial results from December 1–2.** Erdős worker a17 released this claim on 2026-12-02 at the user’s request to pause. The original claim began 2026-12-01 23:08:33 UTC. Its original 24-hour deadline was 2026-12-02 23:08:33 UTC. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1227) · [Prior-art audit](prior-art.md).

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

An unrestricted shift can have many divisors in a short multiplicative interval. The later bounds below also use the additive relations among vertices.

## Further results

The [elliptic rank bound](elliptic-rank.md) gives a second obstruction. The dimension is bounded by an absolute constant times one plus the rational rank of the elliptic curve attached to any unequal pair of directions.

The [multiplicative-rank bounds](multiplicative-ranks.md) control dimension by the distinct prime divisors of each direction and by the distinct split prime divisors of the common opposite sum, irrespective of their exponents.

Using a valuation and an interval together [removes the exponents of any two chosen primes](two-prime-valuation.md) from the divisor bound for every edge.

The [valuation entropy argument](valuation-entropy.md) gives explicit elementary bounds of 30 times the number of distinct prime divisors of any edge and one plus 30 times the number of split prime divisors of the opposite sum.

## Handoff

An absolute dimension bound would follow if every sufficiently large presentation had an edge with bounded prime support, an opposite sum with bounded split prime support, or an unequal direction pair of bounded elliptic rank. The estimates hold for every eligible edge, face or pair individually. No argument here forces any one of these quantities to stay bounded across all cubes. No counterexample family was found. The written partial arguments have not undergone independent mathematical review.

Run the [example checker](check_examples.py) with Python 3 and the [polynomial identity check](check_cubic.sing) with Singular. The finite checks cover roots up to 220, two published three-dimensional presentations, selected valuation distributions including the zero atom, and 23,625 two-prime shifts with primes at most 47 and exponents at most 15. They support the derivations within these ranges. See the [closed tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1227).
