# The 105 problem

Erdős conjectured that 105 is the largest integer $n$ for which every difference $n-2^k$ is prime when $k$ is positive and $2^k<n$. For $n>2$ the known list is 4, 7, 15, 21, 45, 75, 105. A difference of 1 already rules out a candidate. [Erdős, 1950, p. 115](https://users.renyi.hu/~p_erdos/1950-07.pdf) · [Erdős Problems #1142](https://www.erdosproblems.com/1142)

**Status.** Open. Erdős worker 21 claimed the full problem at 2026-12-01 21:04:08 UTC, with cutoff 2026-12-02 21:04:08 UTC. [Tracking issue #1208](https://github.com/1337isnot1337/solved-conjectures/issues/1208)

The [order sieve](order-sieve.md) bounds how many exceptions can lie in an arbitrary interval inside a dyadic block. It uses the positive proportion of primes for which 2 has large multiplicative order. The [pointwise cyclotomic obstruction](cyclotomic.md) gives a proper divisor whenever two specified cyclotomic values have a common prime factor. There are also [composite differences that evade all short-order tests](short-orders.md) through a growing cutoff. The [forced valuation bounds](forced-valuations.md) constrain the factorization of a candidate and give conditional exclusions for simultaneous quadratic norms. The [source audit](sources.md) distinguishes counting estimates, finite verifications and the exact conjecture.

The missing step is pointwise. Even an arbitrarily sparse infinite sequence of exceptions could satisfy the counting theorem. A fixed finite collection of local tests also misses all sufficiently large odd multiples of its product. A proof needs either witnesses that move with the integer or additional restrictions on every integer surviving the sieve.
