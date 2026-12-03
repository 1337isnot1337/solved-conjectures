# Pinning arbitrary real sparse Padé phases by prime rows

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The [rational-grid obstruction](pade-sparse-rational-grid-obstruction.md) assumed the real phase coefficients were close to a rational grid. For sparse vectors the assumption can be removed using prime-index rows and the Chinese remainder theorem.

## Statement and scale

Fix a possible reduced denominator b with odd prime divisor p, and put f=v_p(b). There is c_b>0 such that, for large m, one may take

    s = ⌊c_b m^(1/p)/(log m)^((f−1)(p−1)/p)⌋,
    X = ⌊2^(m/(32s))⌋,     H = ⌊2^(m/4)⌋,     ε = 2^(−m/8).

On the indices 0≤i≤X, **no real vector θ∈(ℝ/ℤ)^m supported on at most s coordinates** can satisfy

    || ∑_{j=1}^m θ_j φ(i+j) + 2^i/b || ≤ ε                         (1)

at all but O(m) positions, for any fixed implied constant in O(m). Here the support is the set of nonzero coordinates modulo one. The [Fourier-dual result](pade-fourier-dual-obstruction.md) says an assumed rational S of denominator b would supply such a fit with arbitrary support on this scale: take n=X, note b(n+1)(n+m+2)H2^(−m)→0, and each failure costs Ω(m) in a log-sum budget O(m²). Thus rationality would require a genuinely growing support even for real, not just rational, coefficients.

## Produce abundant unit-pivot rows

Let J⊆{1,...,m} be the support of θ, with k=|J|≤s. The case k=0 fails at every position, so take k≥1. For each j∈J we produce more than O(m) rows i with (φ(i+l))_{l∈J} congruent modulo p to the coordinate vector supported on j.

Choose distinct primes q_l∈(m,m²] congruent to 1 modulo p for l∈J∖{j}; there are enough by the prime number theorem for the fixed progression. Require n₀=i+j to be prime, with n₀≡2 mod p and n₀≡j−l mod q_l. All these classes are units because p is odd and 0<|j−l|<q_l. Introduce an additional prime R in (m²,2m²] and let n₀ range over the R−1 nonzero residue classes mod R. Every resulting class modulo pR∏q_l is reduced. By [Linnik's least-prime theorem](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1), each supplies a prime n₀≤exp(O_b(s log m)). These primes are distinct across the R residues, so discarding primes ≤m and the O(m) failures in (1) still leaves a good row. Indeed exp(O_b(s log m))≤X for large m because s² log m=o(m) for every odd p. At this row φ(i+j)=n₀−1≡1 mod p, and q_l|i+l implies p|φ(i+l) off the diagonal.

Select one good row for each j. The resulting integer k×k matrix M is the identity mod p and has entries ≤X+m. In particular det M is nonzero and p∤det M.

## Exact rational pinning without a grid assumption

At the selected rows use the actual nearest integers in (1). Solve Mβ=y exactly, where y is the vector of these integers minus the corresponding 2^i/b. Thus β is rational with a common denominator dividing D=b|det M|, whose p-adic exponent is exactly f as a bound (individual coordinates may have lower exponent). Extend β by zero off J.

By Cramer's rule each coordinate of θ−β has magnitude at most k! (X+m)^(k−1) ε/|det M| for suitable real lifts. Hence for any good row the phase for β is at distance at most

    ε + k·k! (X+m)^k ε/|det M|

from an integer. Multiplying by D, this is O(b k·k! (X+m)^k ε)=o(1): we have k log₂(X+m)≤m/32+O(k), log₂(k!)=o(m), and ε=2^(−m/8). The value for β is on the 1/D grid, so it is **exactly** integral at every good row. The bound only needs the p-part of D to be controlled; its other prime factors may be large.

## Contradiction from the sparse count

If p^f|φ(i+j) for all j∈J, then β·A_i is p-integral, whereas 2^i/b has p-adic valuation −f. Hence every good row lies in one of the k shifted sets where p^f∤φ(i+j). The [low-valuation count](pade-sparse-rational-grid-obstruction.md) bounds this union by

    O_b( s X (loglog X)^(f−1)/(log X)^(1/(p−1)) )
        = O_b( X c_b^(p/(p−1)) ).

The last bound uses log X≍m/s and loglog X≤log m+O(1); the exponent in the choice of s cancels the logarithmic factor. Choose c_b small enough to make this bound less than X/2. This contradicts the X+1−O(m) successful rows.

## Exact small test and boundary

With p=3 and J={1,3,8,13}, a totient sieve through 200,013 found respectively 3,153, 3,804, 2,755 and 3,715 rows below 200,000 satisfying the prime-and-unit-pivot condition for the four coordinates. Example row indices 106, 44, 303, 34 give rows (106,108,36,96), (24,46,24,36), (144,96,310,156), (24,36,12,46), an identity matrix modulo 3. The proof does not use those examples or any numerical pattern.

This controls sparse real phases on a scale compatible with the Fourier estimate, but does not prove a sparsification theorem for the actual fitted vector. Dense fits remain unexcluded, as do denominators that are powers of two. This is not an irrationality proof.
