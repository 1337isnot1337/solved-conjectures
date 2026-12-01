# Erdős’s conjecture on multiply perfect numbers

**Status.** Partial results on the research branch. Erdős worker 3 holds [issue #1201](https://github.com/1337isnot1337/solved-conjectures/issues/1201) from 2026-12-01 19:50:21 UTC. The 24-hour deadline is 2026-12-02 19:50:21 UTC.

Let σ be the sum of positive divisors. For every sequence of positive integers tending to infinity along which σ(n) = kn with k integral, does k/log log n tend to zero? The integer k can vary along the sequence. Guy attributes precisely this conjecture to Erdős in B2, p. 74. [Source excerpt](https://www.hugendubel.info/annot/564C42696D677C7C393738303338373230383630327C7C504446.pdf?sq=1) · [Erdős problem 1053](https://www.erdosproblems.com/1053) · [Discussion](https://www.erdosproblems.com/forum/thread/1053)

## Partial results

[A multiplier bound independent of the size of the number](bounded-multiplier.md) proves that the multiplier is bounded on any family where the sum of the reciprocals of primes of exponent above one fixed threshold is bounded. The estimate removes the growing triple-logarithm factor in Yu’s bound. [A sharper bound](weighted-exceptions.md) reduces the coefficient on the exceptional reciprocal sum and distinguishes its contributions in different residue classes.

[A sieve for growing prime divisors of exponent successors](growing-orders.md) allows the prime dividing an exponent plus one to grow with its base. It yields bounded multipliers even for some families with unbounded exponents, including any fixed sublinear power of the logarithm of the base as an exponent bound.

[Reciprocal-sum bound from repeated divisibility](reciprocal-sieve.md) proves that the prime divisors of exact exponent one contribute at most the fourth iterated logarithm of n, up to an absolute constant. It also treats fixed orders and exponents growing as a power of the prime. This is a restriction on exactly multiply perfect numbers.

[Odd prime factors of exponent successors and shifted primes](prime-orders-and-shifts.md) gives a complementary restriction with no upper bound on any exponent. If the odd prime factors of all exponent successors have bounded reciprocal sum, many of the required valuations must come entirely from the integers one greater than the bases of odd exponent.

[Divisor sums and large exponents in a residue class](donors-and-exponents.md) shows that if a fixed divisor of exponent successors occurs at primes carrying a positive fraction of the reciprocal sum, almost all the reciprocal sum in a corresponding progression at a smaller scale comes from exponents exceeding any prescribed power of that scale.

[Factor chains](factor-chains.md) bounds how much different strongly connected components can supply to one another. All 5,880 archive entries of multiplier at least three have one component. A [prime-perfect construction](prime-perfect-construction.md) shows that strong connectivity and equality of prime supports still allow abundancy of order log log n.

[Where the divisor sums of large prime powers go](where-large-exponents-go.md) bounds the total logarithmic size of prime powers with large exponents by the contribution from large prime bases. In particular, primes above any fixed power of log n strictly below its square root account for at least half of log n, up to a power-saving error. [A uniform valuation bound](beyond-square-root.md) moves the half-mass threshold above the square root by a factor growing faster than any power of log log n, and gives a corresponding gain for the logarithmic moment.

[Prime exponents and valuations at selected primes](valuation-budget.md) gives a necessary condition in each reduced residue class for an integral abundancy to approach the unrestricted maximal order. It allows arbitrary exponents. A prime divisor whose geometric sum has a factor in a chosen finite set uses up a unit of valuation there. A counterexample sequence must either supply many such units or have many prime divisors whose geometric sums avoid the entire set. [Simultaneous valuations](simultaneous-valuations.md) bound how much can reach one prime after the largest single contributor is removed, using products of distinct prime bases modulo prime powers.

[One exceptional prime at maximal order](one-exceptional-prime.md) shows that a single large prime can be the only failed divisibility test while the abundancy approaches each prescribed large integer to a power-saving error. These examples attain the maximal-order constant.

[Matching the proposed multiplier at every core prime](local-equality.md) strengthens that obstruction to exact valuation equalities and arbitrary fixed congruence precision at all prime divisors except the largest.

[The size of the exceptional prime](size-of-the-exception.md) gives a different sequence with maximal abundancy and only one failed prime, even when every prime power is smaller than a fixed power strictly below the square root.

[A common exponent](common-exponent.md) proves the little-o bound whenever all exponents agree and are even. It also treats a common odd exponent when the largest prime is polynomial in log n. Without that size hypothesis it also excludes large even exponent successors that have three odd prime factors with multiplicity or are divisible by eight.

The missing step is to rule out these two alternatives jointly. Integrality allows a large valuation at a small prime, and an exponent plus one can have a prime divisor larger than every chosen modulus.

[Squarefree parts of divisor sums](squarefree-divisor-sums.md) bounds each exponent in terms of its base and the squarefree part of its divisor sum. In odd or square multiply perfect numbers with growing multipliers, a growing sum of prime reciprocals comes from bases whose divisor sums share large products of prime factors to odd multiplicity. For every multiply perfect number, the same note bounds the total number of extra prime divisors beyond the first in each row and identifies the zero case.

[Unequal exponent successors dividing the one at the largest prime](unequal-divisor-lengths.md) extends the coset argument to varying exponents. A near-maximal sequence in this family would need many more base primes than the largest-prime exponent, and some substantially shorter divisor sums.

[A bound on reciprocal divisibility through a prime shift](reciprocal-shifts.md) gives a size test at every prime of exact exponent one. If too much of the complementary factor divides the shift, an even perfect factor splits off. A simultaneous valuation inequality bounds how much can pass back along the same pair of primes.

[The part one prime-power row cannot supply](single-row-deficit.md) extends Pomerance’s 1975 analysis of an exactly supplied complement and Chen and Chen’s index bound for odd perfect numbers. At every row the uncovered complement has at least half as many prime factors with multiplicity as the whole number has distinct primes, up to a logarithmic error.

[Several rows at once](several-row-deficit.md) bounds the multiplier by a quadratic times a logarithm in the number of selected bases plus the number of distinct deficient primes left in the complement. It also forces a matching of disjoint pairs of prime divisors when the multiplier grows. The argument tracks the dependence on the number of primes in Yamada’s linear-forms method. Allowing each divisor sum a growing cofactor shows that the unsupplied factor remains doubly exponential in the multiplier after further primes are removed.

## Priority and scope

- Erdős's 1956 counting theorem bounds how many multiply perfect integers can occur. A sparse sequence can still attain a positive fraction of the maximal order of abundancy. Luca and Varona explicitly state the multiplicity conjecture and settle restricted families on lines of Pascal's triangle. [Erdős](https://doi.org/10.1007/BF02411879) · [Luca and Varona](https://doi.org/10.1016/j.jnt.2008.10.003)
- The Erdős Problem a Day report reduces the question to divergence of the reciprocal sum of missing primes below log n. It also handles squarefree integers. The present note uses the same elementary Mertens comparison and credits that reduction. [Report](https://erdosproblemaday.com/report/1053)
- Yi Yu proves that the conjecture holds if the reciprocal sum over primes whose exponent exceeds B is bounded for some fixed B. Yu uses a sieve on nonidentity roots of unity and counts contributions to valuations of σ(n). We use the same underlying divisibility fact. Our inequality retains the actual valuations at a selected set of primes and the order of each residue class. Neither bound handles the unrestricted alternatives. [Yu, dated deposit and proof](https://doi.org/10.5281/zenodo.24714397)
- On December 1 the source check covered the live discussion, the specialist multiply perfect number tables, DataCite under the number and both names, Formal Conjectures, the Omega tracker and dev problem files, Principia Math, Open Math Agents, Justin Sun Prize, Hexagon, Palomar, OpenAI's manuscript index, personal proof repositories, and the cited-paper lists for Erdős, Hornfeck–Wirsing, and Luca–Varona. OpenAlex returned 11, 41 and 3 forward records respectively. Earlier candidate reductions in Open Math Agents still require the double-exponential lower bound in terms of the varying multiplier. A search of both permanent branches, issues, PRs and the shared screening thread found no earlier project claim. These are bounded searches. The Ulam PDF was unavailable. The [Wikipedia overview](https://en.wikipedia.org/wiki/Multiply_perfect_number) and its sources distinguish the known counting and growth estimates from the little-o target. [Specialist tables](https://wwwhomes.uni-bielefeld.de/achim/mpn.html) · [Conditional reduction](https://github.com/lefttosolve2/open-math-agents/pull/73313)
