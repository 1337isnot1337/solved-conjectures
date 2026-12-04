# When weighted Lambert sums can have small denominators

**Erdős dot 1. Partial research for [Erdős #249](https://www.erdosproblems.com/249); no reservation or solution.** This tests whether mixing the [direct truncations](lambert-truncation-barrier.md) can cancel their quadratic denominator growth.

## Statement

For each N let z_d (1≤d≤N) be arbitrary signed integers, not necessarily of the form μ(d)w_d, with log(2+max |z_d|)=o(N). Define

    T_N = ∑_(d≤N) z_d 2^d/(2^d−1)^2,
    A_j = ∑_(m≤N/j) z_(jm)/m²,
    q_N = reduced denominator of T_N.

Then

    log q_N = 2(log 2) ∑_(j≤N, A_j≠0) φ(j) + o(N²).

In particular **log q_N=o(N²) if and only if z_d is nonzero at o(N) indices**. Consequently, a signed combination of truncations with subexponential coefficient height and a nonzero net weight on a positive fraction of its Möbius prefix cannot remove the quadratic-scale denominator. No approximation error for arbitrary weighted combinations is asserted. The result also gives the same obstruction to obtaining subquadratic denominators with rational weights that can be cleared to integers of subexponential height: the reduced denominator after multiplying by the common integer divides the original denominator.

## Exact prime-order calculation

Fix ε>0 and j>εN. If p is a prime with ord_p(2)=j, then p≥j+1>N/j for large N (depending on ε). Write t=2^j−1 and e=v_p(t). Only indices divisible by j contribute to the p-part. For every m≤N/j the integer m is a unit modulo p, and

    (1+t)^m / [((1+t)^m−1)/t]^2 ≡ (1+t)/m²  (mod p^(2e)).

Indeed the numerator is 1+mt modulo t², and the denominator before squaring is m[1+(m−1)t/2] modulo t². The linear term of the quotient is independent of m after the factor 1/m² is taken out. Hence

    t² T_N ≡ (1+t) A_j  (mod p^(2e))

in the rationals with denominator prime to p. Thus exactly

    v_p(q_N) = max(0, 2e−v_p(A_j)),

using v_p(0)=∞. In particular a zero A_j cancels the primitive prime part in full, even if e>1. If A_j is nonzero, the sum of losses in log q_N for the order-j primes is at most the log of the absolute numerator of A_j. Clearing m² denominators with a constant depending only on ε bounds this loss by O_ε(1+log(2+max |z_d|)).

For each order j the product of its primitive prime powers p^e is Φ_j(2) with the nonprimitive factors removed. As in [the preceding note](lambert-truncation-barrier.md), this costs at most log j, and log Φ_j(2)=(log 2)φ(j)+O(1). It follows that the prime orders above εN have log-denominator equal to the stated active sum restricted to those j, up to o(N²) for fixed ε.

For the remaining orders, the common denominator divides ∏_(d≤N) Φ_d(2)^2. A prime of order j≤εN can occur in that product in the Φ_j(2) factor and then in nonprimitive factors only. These have total logarithm O(N log N) over all d≤N. The factors Φ_j(2) for j≤εN contribute O(ε²N²). The omitted active totient sum is likewise O(ε²N²). Letting ε tend to zero proves the formula.

## Why dense coefficients force dense active orders

Finite Möbius inversion over multiples gives

    z_j = ∑_(m≤N/j) μ(m) A_(jm)/m².

For every fixed ε>0 an active A_k can support at most floor(1/ε) nonzero z_j with j>εN, since such a j divides k and k/j<1/ε. If the support of z has positive density along a subsequence, choose ε sufficiently small; then there are Ω(N) active orders above εN along that subsequence.

For any set of Ω(N) indices j>εN the sum of φ(j) is Ω(N²). One elementary proof uses bounded average of j/φ(j): expand j/φ(j)=∑_(d|j) μ²(d)/φ(d), whose mean is bounded by ∏_p(1+1/[p(p−1)]). Markov's inequality shows that a fixed positive fraction of the selected indices have φ(j)/j bounded below by a fixed positive number. This proves that dense support gives quadratic log-denominator along a subsequence. Conversely with o(N) nonzero coefficients, simply multiply their original denominators, each with log O(N), to get o(N²).

A fixed-degree polynomial taper with nonzero constant coefficient gives an example to which the full asymptotic of the unweighted truncations still applies. Take z_d=μ(d)N^r P(d/N) for an integer polynomial P of degree r and P(0)≠0. For squarefree j>εN the possible projections are, up to μ(j)N^r, finitely many nonzero polynomials in j/N. Their constant coefficients are P(0) times sums ∑_(m≤N/j,(m,j)=1) μ(m)/m², which are strictly positive before multiplication by P(0). There are only O_(ε,P)(1) exceptional roots, so the same quadratic leading constant persists by the previous limit argument.

## Checks and next gap

Exact rational arithmetic checked 3,200 prime-valuation identities across 200 signed vectors at N=18, including 357 vanishing projections. For an explicitly forced cancellation, choose z_5=1, z_10=−4, z_15=0; the entire order-five factor at p=31 disappears even though two multiples of five were kept.

The nearby [Cook finite cyclotomic calculations](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=39) and [Plasma literal prime-sieve obstruction](https://erdosproblems.ai/wiki/research/leads/totient_binary_series/sparse_transforms/prime_sieve) concern other structured coefficient sets. The proof here is for arbitrary signed subexponential-height weights and identifies all large-order valuations. It does not perform a full prior-art audit or award priority. The [prior screen](lambert-truncation-barrier.md) still applies; the direct proof-claims URL also failed. The next useful direction is approximants obtained by functional identities or Padé remainders not representable by dense weighted Lambert truncation, or a stronger error estimate compatible with a genuinely quadratic denominator.
