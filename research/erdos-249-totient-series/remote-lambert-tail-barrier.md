# Quadratic denominator cost despite arbitrarily remote Lambert corrections

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The [previous support obstruction](weighted-lambert-obstruction.md) requires density relative to the entire support cutoff. The new bound only requires density in the prefix. There is **no restriction on how far the correction terms extend**.

## Theorem

For every fixed δ>0 there are positive constants h_δ,c_δ such that the following holds for all sufficiently large M. Let z be any finitely supported integer vector, with at least δM nonzero entries among 1,...,M and

    H := log(2+max_d |z_d|) ≤ h_δ M.

Then the reduced denominator q of T=∑_d z_d 2^d/(2^d−1)^2 satisfies log q ≥ c_δ M².

In particular the result applies when the Taylor series ∑_d z_d x^d/(1−x^d)^2 matches the totient series through degree M. The nth Taylor coefficient is ∑_(d|n) z_d (n/d). Inversion forces z_d=μ(d) up to M, giving the density premise. The coefficients beyond M may be chosen with either sign, and their positions can be arbitrarily large. This theorem concerns formal Taylor matching for the numerator-x^d kernel. It makes no lower-bound assertion for the actual real approximation error, and does not treat arbitrary rational-function approximants.

## Local accounting and the last nonzero weight

Let K be the largest index with z_K≠0, let Q=log q, and put A_j=∑_{m≤K/j} z_{jm}/m². Call j active when A_j≠0. Define E_j=∑_{p≥5:ord_p(2)=j} v_p(q) log p, so ∑ E_j≤Q. By the [exact denominator formula](all-order-lambert-denominators.md), for every active j≥3,

    E_j ≥ 2(log 2) φ(j) − O(log(2j)) − log |num A_j|.

The numerator loss bounds all losses against the primitive prime powers, even when some multiples m are divisible by their associated prime p. The cyclotomic error is as in the earlier note. If U_j is the set of m with z_{jm}≠0, clearing denominators gives

    log |num A_j| ≤ H + O(1) + 2 log lcm(U_j).

In particular this is H+O(K/j), by the Chebyshev bound and ∑ m^(-2)<∞.

Assume Q≤M², since larger denominators already suffice, and initially assume H≤M. The last order K is active and A_K=z_K. The local inequality gives φ(K)≪Q+H+log(2K) when K≥3. With the standard lower bound φ(k)≫ k/loglog(k+3) this implies

    K ≪ M² loglog M.

Indeed the log(2K) term is absorbed by φ(K) for large K, and k/loglog(k+3) is eventually increasing. The same upper bound trivially holds for K<3.

## Large-order charging makes remote corrections sparse

Take L=C M loglog M with C a sufficiently large absolute constant. For every active j>L, φ(j)≫j/loglog M, using the bound on K. Also H+O(K/j+log(2j)) ≤ M+O(M/C+log M). Choose C large enough that this loss is less than (log 2)φ(j). It follows that

    ∑_{j>L active} φ(j) ≪ Q,
    ∑_{j>L active} j ≪ Q loglog M.

The inverse relation z_d=∑_m μ(m) A_{dm}/m² shows that each nonzero z_d with d>L is a divisor of at least one active j>L. Each such j has at most j/L divisors greater than L, by sending the divisor to its complementary divisor. Hence there are O(Q loglog M/L)=O(M) nonzero z_d above L.

Now count incidences (j,d) where j≤L divides one of those remote nonzero d. The elementary divisor bound τ(d)=d^{o(1)} and d≤K give at most M^{1+o(1)} incidences. In particular there are at most M^{1/2+o(1)} exceptional low orders j≤L that each encounter more than M^{1/2} remote coefficients. For any other active j satisfying αM≤j≤L, where α>0 is fixed, split U_j at L/j. The first part has lcm of logarithm O(L/j); the remote part has at most M^{1/2} entries, each at most K. Consequently

    log |num A_j| ≤ H+O_α(loglog M + M^{1/2} log M) = H+o(M).

## Charge witnesses for the dense prefix

By δM prefix support, there is a set I of Ω_δ(M) nonzero positions d with αM≤d≤M and φ(d)≥γM, for suitable fixed α,γ>0 depending only on δ. To see this, discard d<δM/4 and use the bounded average of d/φ(d), from d/φ(d)=∑_(r|d) μ²(r)/φ(r) and the convergent Euler product ∏_p(1+1/[p(p−1)]). Markov's inequality discards at most another δM/4 on choosing the upper threshold on d/φ(d) large enough.

Discard also those d dividing any exceptional low order. One exceptional order has at most L/(αM)=O_δ(loglog M) divisors in our range, so this step discards o(M) positions. Each remaining d has an active multiple j by inversion. Any such j is high or nonexceptional low, and φ(j)≥φ(d)≥γM. In the low case choose h_δ small enough, so that H+o(M)+O(log(2j)) ≤ (log 2)φ(j). Thus every active witness, high or low, satisfies E_j≥(log 2)φ(j).

A witness j can cover more than one d. The weighted charge is nevertheless bounded:

    ∑_{d|j, αM≤d≤M} φ(d) ≤ φ(j) ∑_{j/M≤m≤j/(αM)} 1/φ(m)
                             ≪_α φ(j).

Here φ(d)φ(m)≤φ(dm) and m=j/d. The last reciprocal sum is bounded on intervals with fixed multiplicative ratio, by bounded mean of m/φ(m) (or dyadic partition if α is small). Since the surviving d in I have total φ-weight Ω_δ(M²), so do their active witnesses. The disjoint prime-order charges E_j therefore give Q≫_δ M², as desired.

## Check and open step

A forced-projection test kept μ(d) up to M=40 and added z_(6d)=−36μ(d) for 21≤d≤40. Seven of the thirteen nonzero upper-prefix sites then had A_d=0, yet inversion gave an active higher witness for each and the exact reduced denominator had 3,774 bits. This is a sanity check, not the proof.

The nearby [Cook finite denominator work](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=31) and [Plasma sparse transforms](https://erdosproblems.ai/wiki/research/leads/totient_binary_series/sparse_transforms) give related barriers for other structured approximants. The present argument does not exclude exceptionally accurate evaluation at 1/2 despite the quadratic denominator, or a Padé construction outside this kernel. No priority claim. The live discussion access blocker remains recorded in the [prior screen](lambert-truncation-barrier.md).
