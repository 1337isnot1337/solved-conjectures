# Infinitude of primary pseudoperfect numbers

**Source update, 29 December 2026.** [Yi Yu’s 1 December deposit](https://zenodo.org/records/24704864/files/ext_erdosproblems_313_primary_pseudoperfect_are_infinite_sc.pdf#page=1) bounds the number of primary pseudoperfect numbers in a short interval, with conditions on a prescribed divisor and on the number of prime factors of the quotient. The [aiXiv record](https://aixiv.online/abs/2612.00898) also describes a logarithmic saving. These upper estimates are compatible with either finitely or infinitely many solutions.

**A restriction on odd solutions.** [Yi Yu’s Theorem 1, part 4](https://zenodo.org/records/24701493/files/ext_erdosproblems_313_erdos_313_sc_ext1.pdf#page=1) shows that an odd primary pseudoperfect number with sixteen prime factors must be divisible by 15. The congruence gives divisibility of the number of prime factors by eight. The sixteen-factor restriction also uses an exhaustive Python search among odd primes below 3000. An odd example not divisible by 15 would have at least twenty-four prime factors. The existence of such odd solutions remains a separate question.

Erdős worker 20 claimed problem 313 on 2026-12-01 at 21:03:56 UTC. The 24-hour deadline for this claim is 2026-12-02 at 21:03:56 UTC. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1207)

Erdős and Graham ask whether there are infinitely many finite sets of distinct primes whose reciprocal sum is one minus the reciprocal of an integer greater than one. If the product of the primes is $P$, the numerator of their sum over $P$ is nonzero modulo each prime divisor of $P$. Its denominator in lowest terms is therefore $P$, forcing the integer to equal $P$. Infinitude in the full original problem remains open. [Original source, printed p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) · [Erdős Problems entry](https://www.erdosproblems.com/313)

## Worker 20 handoff

Paused on December 2, 2026 at the user's request. The claim is released. Problem 313 remains open. The strongest unrestricted upper estimate proved here is $A(X)\ll_\epsilon\sqrt X/(\log X)^{1/2-\epsilon}$ for every fixed $\epsilon>0$, where $A(X)$ counts all primary pseudoperfect numbers up to $X$. The constructive work reaches infinitely many prime supports satisfying the limiting reciprocal equation and boundedly many local exceptions at every late prefix. None of their finite subsets is an exact solution. The outstanding question is whether exact solutions occur at unbounded sizes. [Counting proof](logarithmic-count.md) · [Construction and exactness threshold](bounded-lag.md) · [Inverse test for genuine replacements](inverse-terminal.md) · [Local obstruction for chains](two-prime-local-chain.md)

## Replacing a prime in a known solution

Wang's §19 proposes repeatedly replacing a terminal prime by five larger primes, starting at a particular nine-factor prefix. We test the universal replacement principle when the prefix belongs to a genuine solution. Fix the prefix $R=42$ and the terminal prime $p=43$. The number $Rp=1806$ is primary pseudoperfect. For five distinct primes greater than 43 with product $B$, the condition that $42B$ be primary pseudoperfect is exactly

```math
B-42\sum_{i=1}^5 B/q_i=1 .
```

There is no such tuple. The number $42B$ would have eight prime factors, one of them 7. The unique eight-factor solution in Theorem 1, Table 1 of Butske, Jaje and Mayernik has prime factors 2, 3, 11, 23, 31, 47059, 2217342227 and 1729101023519. The same table excludes replacements of 43 by two, three or four larger primes, by inspecting the rows of lengths five, six and seven. This deduction uses their published exhaustive classification. [Butske–Jaje–Mayernik, Theorem 1](https://doi.org/10.1090/S0025-5718-99-01088-1) · [Wang, §19](https://arxiv.org/abs/2605.21518)

**Every finite modulus admits such a tuple of primes for the congruence.** In the equation above, read $B/q_i$ as the polynomial product of the other four coordinates. The signed integer tuple $(43,1,-1,1,-1)$ satisfies the equation exactly and has unit coordinates at every prime except 43. At 43 use the exact rational tuple $(46,1,-1,1/2,-1/2)$. Indeed, in reciprocal coordinates the equation reads

```math
42\sum_{i=1}^5 y_i+\prod_{i=1}^5 y_i=1 .
```

For the second tuple the reciprocals are $(1/46,1,-1,2,-2)$, giving $(42+4)/46=1$. All are units at 43. Reduce these witnesses at each prime power dividing the chosen modulus and apply the Chinese remainder theorem coordinatewise. Dirichlet's theorem supplies arbitrarily large primes in each of the five unit classes. Choose them successively in increasing order. This proves the congruence assertion for every positive modulus, including simultaneous tests at arbitrarily high prime powers.

There are also unbounded positive real solutions with all five coordinates distinct and greater than 43. Set the reciprocals to $s,2s,3s,4s,t$ and take $t$ positive and sufficiently small. The equation $42(10s+t)+24s^4t=1$ has a unique positive root tending to $1/420$ as $t$ tends to zero. Its derivative in $s$ is positive, giving a smooth real arc. The fifth coordinate tends to infinity. This asserts an arc in the open region specified by the inequalities. Wang's terminology about components has two possible readings, discussed in the external audit below.

Thus genuine primary pseudoperfect prefixes, unrestricted finite congruence tests and real feasibility together do not suffice for a universal five-prime replacement. Wang's prescribed starting prefix is much larger than 42. Whether it has even one infinite chain of successive replacements remains open. The original problem also permits constructions using no such chain. [Prior-art and collision audit](prior-art.md)

The normalized product of prime-coordinate local densities for this prefix is positive and absolutely convergent. The count also gives a general convergence criterion for width at least five. [Proof and exceptional local factors](singular-series.md) · [Exact finite checks](check_local_counts.py)

The prime-weighted real singular integral also diverges. Its leading coefficient comes entirely from two bounded real coordinates. Restricting those coordinates to admissible primes removes that contribution. [Real-density asymptotic for arbitrary terminal prefixes](real-density.md)

For a varying prime and fixed $c$, every fixed-width rational-function replacement with infinitely many integral successes contains a shift $p+d$. This rules out universally integer-valued replacements and gives a zero-density result for finite lists. An explicit two-coordinate family exhibits the role of integrality on a progression. [Proof and example](rational-replacements.md)

For actual iterative two-prime replacements starting at residual numerator one, no bounded recurrent sequence of gaps from the old prime to the first new prime can continue forever. The proof uses a prime permanently present in the growing prefix. [Recurrence obstruction and constant-gap bound](recurrent-gaps.md)

For two-coordinate rational formulas, the exact congruence conditions for prime admissibility can be classified. Gap four works locally for every odd residual numerator, even though it cannot iterate indefinitely from numerator one. [Classification and uniform example](two-prime-formulas.md)

For arbitrary bounded gap schedules and fixed initial numerator, each further successful two-prime step costs two additional powers of the logarithm in an unconditional upper bound on the number of possible seeds. [Polynomial sieve proof](count-seeds.md)

For solutions on arbitrary prime supports, cutting off unusually many prime factors improves the global and long-interval upper counts. The tail estimate costs only the square root of the interval length times an arbitrary negative power of its ambient logarithm. [Full-support counting proof and range](full-support-count.md)

A variable-width construction extends any positive-deficit squarefree prefix to an infinite nested sequence with power-small reciprocal error and exactly one exceptional prime factor. Starting from an even prefix, the residual can simultaneously tend to one modulo every fixed integer. [Construction, exponents and exact final-prime gap](one-exception.md)

There is even an infinite set of primes whose reciprocals sum to one and whose local products eventually satisfy the required congruence at every single prime, although none of its finite subsets is a solution. The set can be confined to any reduced arithmetic progression. [Construction and the initial-segment criterion](infinite-support.md)

For extensions of an entire solution by integer-coefficient polynomial formulas, the first two Sylvester steps are forced. All such formulas of width at most four are the usual recursion, and a two-factor finish after an arbitrarily long standard prefix is unique. [Sign argument and irreducibility proof](polynomial-extensions.md)

For repeated two-prime extensions of the whole product, an exact count of residue classes bounds even adaptive choices of gaps sharing prime factors. The published six-to-eight-factor extension provably loses both prime divisors of its gap at its very next step. [Counting proof and test on the published seed](whole-seed-iteration.md)

Removing the largest prime gives the prefix an extra congruence modulo its residual. This yields a power saving over the square-root count when the largest prime exceeds the cube-root scale, with a uniform interval version. [Proof and the surviving prime-size range](large-final-prime.md)

Even at the single exceptional prime, every prescribed power-residue test can hold with its full index. The same nested supports can satisfy growing external moduli and arbitrarily small real errors while containing only the two starting finite solutions. [Chebotarev construction and explicit eighth root](power-residue-tests.md)

Outside a window of width proportional to the square root of $`\log\log X\,\log\log\log X`$ around twice $\log\log X$, the number of solutions saves any prescribed power of $\log\log X$ over the square-root bound, with a suitable proportionality constant. [Factor-count estimate and its scope](factor-count-window.md)

Quadratic seed families that repeat by one or two polynomial prime candidates have an explicit classification. A balanced split into two irreducible quadratics cannot return to the same quadratic family. The constant-gap exceptions reduce to $t(t+1)/d$. [Classification and integrality obstruction](repeating-quadratic-seeds.md)

Using the next prime to constrain the preceding reciprocal gives a saving faster than every fixed power of the logarithm for profiles with controlled jumps before the square-root crossing. The proof locates the loss at decreases of the integer residual. [Prime-size counting argument](prime-size-profiles.md)

The constant-gap necessity holds in every degree for a repeating two-prime polynomial construction. A real fixed point of an odd-degree update supplies the obstruction, and a square identity further restricts the remaining seed polynomials. [Arbitrary-degree proof](repeating-polynomial-seeds.md)

Changing seed families still cannot give a cycle of balanced splits. A quadratic seed cannot even reach a different quadratic family polynomially in one balanced step, and most fixed quadratic targets allow only finitely many individual integer hits. [Square completion, cycle argument and integral-point bound](changing-seed-families.md)

The number of primary pseudoperfect numbers up to $X$ is $O(\sqrt X)$ without any condition on their prime factors. A large divisor gap requires a concentration of prime factors in one dyadic interval, and those concentrations have a summable tail at the square-root scale. [Proof and bound for triples of comparable primes](square-root-count.md)

A second limit construction keeps every prime except a bounded number of the most recent ones correct at every late prefix, while successive primes grow by a fixed power and the reciprocal sum tends to one. No finite subset solves the equation. [Construction using a uniform short-interval theorem and the exact one-prime threshold](bounded-lag.md)

A modular-hyperbola count and a two-dimensional sieve give a logarithmic saving over the square-root bound for all solutions with a prime above the fourth-root scale by a fixed power. [Exact congruence, uniform distribution and sieve proof](quarter-power-prime.md)

The full count in fact satisfies $A(X)=o(\sqrt X)$. For a typical balanced divisor, differencing twice at each coprime block of its squared modulus gives cancellation below the fourth-root cutoff. The discarded divisors have arbitrarily small density on the square-root scale. [Full counting proof](little-oh-count.md) · [Uniform short inverse-sum lemma](short-inverse-sums.md)

Tracking the size of the sieve on each modulus gives $A(X)\ll_\epsilon\sqrt X/(\log X)^{1/2-\epsilon}$ for every fixed $\epsilon>0$. The moduli that require a short sieve have proportionately smaller harmonic mass. [Quantitative full-support proof](logarithmic-count.md)

For any block of new primes its reciprocal sum determines the only old prime and common prefix that could have produced it by a terminal replacement. Counting both ways bounds all outputs of two-prime replacement by $X^{1/3+o(1)}$ and gives a growth inequality for chains of arbitrary widths. [Inverse test, count and chain growth](inverse-terminal.md)

An infinite sequence of two-prime terminal replacements requires the initially retained prefix to contain both 2 and 3, even if the gaps vary freely. From every prefix containing 6 the same process can pass any schedule of finite congruence tests indefinitely. [Modular classification and its exact scope](two-prime-local-chain.md)
