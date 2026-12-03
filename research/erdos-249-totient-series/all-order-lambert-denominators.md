# Exact reduced denominator at every prime order

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The previous [weighted Lambert obstruction](weighted-lambert-obstruction.md) treated orders j>εN, where all multipliers are prime to the prime under study. A p-adic singular-part calculation removes that restriction. The parallel carry investigation has not found a way around the [third-bit obstruction](squarefree-prime-cluster-carries.md).

## The exact formula

For arbitrary integer weights z_d up to N, put

    T = ∑_{d≤N} z_d 2^d/(2^d−1)^2,
    A_j = ∑_{m≤N/j} z_{jm}/m²,
    D_j = ∑_{m≤N/j} z_{jm}.

Write q for the reduced denominator of T. It is odd. For an odd prime p put j=ord_p(2), e=v_p(2^j−1), and use v_p(0)=+∞.

* For p≥5, v_p(q)=max(0,2e−v_p(A_j)), **including when p divides some multiplier m**.
* For p=3, j=2 and e=1. If v_3(A_2)≤0, the formula is again 2−v_3(A_2). Otherwise v_3(q)=0 if A_2/3−D_2≡0 mod 3 in the 3-adic integers, and v_3(q)=1 if not.

The 3-adic correction cannot be dropped: take z_2=1, z_6=−9 and all other weights zero. Then A_2=0 but D_2=−8, so the reduced denominator contains exactly one factor of 3.

## Proof by subtracting the singular part before summing

Let y∈pℤ_p be nonzero with v_p(y)=a≥1. The series for x=log(1+y) converges, and

    x/y ≡ 1 − y/2                   (mod p^(2a)), p≥5,
    x/y ≡ 1 − y/2 + y²/3            (mod 3^(2a)), p=3.

For the first assertion the log terms y^(k−1)/k with k≥3 have (k−1)a−v_p(k)≥2a, and for the second this holds for k≥4. The inequalities follow from v_p(k)≤k−3 in these ranges. Invert and square these unit congruences. For p≥5 the result is (x/y)^(-2)≡1+y mod p^(2a). At p=3 the quadratic coefficient is 3/4−2/3=1/12, so (x/y)^(-2)≡1+y+y²/12 mod 3^(2a); all mixed or cubic terms omitted in the unit expansion have valuation ≥2a, since y²/3 has valuation 2a−1≥a. On dividing by y² this gives the identities in ℚ_p/ℤ_p

    (1+y)/y² ≡ 1/x²                 (p≥5),
    (1+y)/y² ≡ 1/x² − 1/12          (p=3).

Apply them with y=2^(jm)−1. By the additive identity for the p-adic logarithm on 1+pℤ_p, x=mℓ with ℓ=log(2^j), and v_p(ℓ)=e. All terms with j∤d are p-integral. Summing the singular parts gives T≡A_j/ℓ² for p≥5, or T≡A_2/ℓ²−D_2/12 for p=3. In the latter case ℓ/3≡1 mod 3; if v_3(A_2)≤0 the pole is strictly larger than that of the correction, and otherwise multiplying by 3 and reducing proves the formula.

The same method works for the version with numerator 1. The log expansion also gives 1/y≡1/x−1/2 modulo ℤ_p (all odd p). Thus for ∑_d z_d/(2^d−1)^2 the singular residue is A_j/ℓ²−C_j/ℓ for p≥5 and A_2/ℓ²−C_2/ℓ−D_2/12 for 3, where C_j=∑_{m≤N/j} z_{jm}/m.

## Uniform finite-height bound

Set H=log(2+max |z_d|), and use natural logarithms. The exact formula gives

    log q = 2(log 2) ∑_{j≤N, A_j≠0} φ(j)
            + O(N log(2N) + H · #{j≤N:A_j≠0}).

Indeed, for each active j start from its order-j primitive prime powers in (2^j−1)^2. The total loss is bounded by the log of the reduced numerator of A_j. Clearing by lcm(1,…,⌊N/j⌋)^2 gives a bound H+O(N/j), since ∑1/m² is bounded and the Chebyshev function is O(N/j). Sum over j. Any excess over the primitive baseline is at most twice ∑_{p odd} ⌊log_p(N/ord_p(2))⌋ log p, over j≤N. Charge an occurrence (p,a) to d=ord_p(2)p^a≤N with a≥1. Since ord_p(2) divides p−1, p is the largest prime factor of d and a=v_p(d), so the total is ≤∑_{d≤N} log d. The possible 3-adic exception costs O(1). Finally the order-j primitive product differs from Φ_j(2) by a nonprimitive factor of logarithm ≤log j, and log Φ_j(2)=φ(j)log 2+O(1); see the [earlier cyclotomic calculation](lambert-truncation-barrier.md).

For z_d=μ(d), the active j are exactly the squarefree j: the m=1 term dominates the sum of absolute values over m≥2. This gives an O(N log N) error around the exact weighted totient sum for the direct truncation of T (with numerator 2^d). It quantifies how much cross-order cancellation is possible; it does not produce approximants with a better error-to-denominator ratio.

## Checks and scope

Exact arithmetic verified 8,500 prime-by-prime predictions across 250 signed vectors at N=30 and 34 possible denominator primes. The cases included forced zeros in the projection and multipliers divisible by the prime in question. [Cook's finite cyclotomic denominator calculations](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=31) concern a different family of structured truncations. No priority claim is made. The direct live discussion remains inaccessible on the checks already recorded in the [prior screen](lambert-truncation-barrier.md).
