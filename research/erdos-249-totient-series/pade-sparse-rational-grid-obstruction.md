# Sparse rational grids cannot supply the Padé torus fit

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The [Fourier-dual condition](pade-fourier-dual-obstruction.md) requires a near-exact fit to 2^i/b modulo one across a long block if S has reduced denominator b. The result here rules out fits supported on too few coefficients in any odd prime component of b, including small real perturbations of such fits.

## A quantitative obstruction

Fix an odd prime p and positive integer e. Use n=⌊2^(m/4)⌋ and H=⌊2^(m/4)⌋ in the preceding note. For any fixed putative denominator b, the rational gap condition holds for large m since b(n+1)(n+m+2)H2^(−m) tends to zero. Taking r=1 there gives a θ such that

    || θ·A_i + 2^i/b || ≤ ε := 2^(−m/8)

at all but O(m) of the indices 0≤i≤n. Indeed each exception costs at least (m/8)log 2−O(1) in the Fourier log sum, whose total budget is O(m²).

Suppose p|b, and consider a candidate real θ within ℓ¹-distance 1/[4D₀(n+m)] of a rational vector β with common denominator D. Here D₀=lcm(D,b), and we require D₀≤2^(m/8−2). Interpret the coordinate distances modulo one and take lifts that realise those distances. Let J={j : p divides the reduced denominator of β_j}. If the p-adic exponents of those denominators are all at most e, then any such fit must satisfy

    |J| ≫_(p,e) (log n)^(1/(p−1)) / (loglog n)^(e−1)
        ≍_(p,e) m^(1/(p−1)) / (log m)^(e−1).                    (2)

In particular the denominator itself may grow exponentially with m; the restriction is on the p-primary sparsity, not the total support or coefficient sizes. If the p-adic exponent of D is smaller than v_p(b), **no** fit in this grid neighbourhood is possible. No similar conclusion is asserted for a denominator b that is a pure power of two.

## Reduction to many divisibility tests

At every successful index the rational number β·A_i+2^i/b is within 1/(2D₀) of an integer: the original error is ≤ε≤1/(4D₀) and the perturbation contributes ≤(n+m)||θ−β||₁≤1/(4D₀). Since the value is on the 1/D₀ grid, it is an integer. The p-adic valuation of 2^i/b is −v_p(b)<0 for all i; if the p-part of D is smaller, every term of β·A_i has strictly larger valuation, giving the stated impossibility without any exceptions.

Otherwise, if p^e divides φ(i+j) for all j∈J, then β·A_i is p-integral. That cannot cancel the nonintegral p-part of 2^i/b. Therefore every successful i lies in the union of the shifted sets {i : p^e∤φ(i+j)} for j∈J. The same reasoning allows one to retain the actual denominator exponent e_j at each j, giving the stronger weighted necessary condition

    ∑_{j∈J} C_(p,e_j) (loglog n)^(e_j−1) / (log n)^(1/(p−1)) ≳ 1

with the constants from the counting estimate below, and e_j in any fixed bounded range.

## Counting low valuations

For X≥3 write ω_P(t) for the number of distinct prime factors of t congruent to 1 mod p. Every such factor contributes at least one to v_p(φ(t)). Thus p^e∤φ(t) implies ω_P(t)≤e−1. For 0<y≤1, majorise the indicator of this event by y^(−e+1) y^ω_P(t). The latter exponential weight (without the constant factor) is nonnegative multiplicative and bounded by one. The global upper mean bound for such multiplicative functions, e.g. [Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 14.2](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=156), gives uniformly in y

    ∑_{t≤X} y^ω_P(t) ≪ X exp(−(1−y)∑_{q≤X prime, q≡1 mod p} 1/q).

Equivalently one can use the unrestricted-sum case of [the Shiu upper bound](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf#page=1). The standard fixed-progression prime reciprocal estimate gives the sum as (loglog X)/(p−1)+O_p(1). Taking y=1/loglog X for sufficiently large X proves

    #{t≤X : p^e∤φ(t)} ≪_(p,e) X (loglog X)^(e−1)/(log X)^(1/(p−1)).

Apply this with X=n+m and sum over j∈J. At least n+1−O(m) indices are successful, proving (2).

## Sanity check and remaining gap

An exact sieve through 1,000,007 found 266,471 positive integers up to 1,000,000 with 3∤φ(t) and 587,861 with 9∤φ(t). For β_1=1/3, β_7=1/9, b=3, exactly 297,034 of the indices i=1,...,1,000,000 lay outside both shifted low-valuation sets, and each of those failed the modular fit. This is a finite check of the union argument, not a test at the asymptotic Padé parameters.

The Fourier condition is for an arbitrary real θ. It does not assert proximity to a rational grid of controlled denominator, and even a small-denominator grid can have sufficiently many p-primary coefficients to evade (2). Either of those is a substantive remaining gap. This note does not exclude a new denominator unconditionally or establish irrationality.
