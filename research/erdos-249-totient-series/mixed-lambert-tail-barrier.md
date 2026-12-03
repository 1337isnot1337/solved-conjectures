# Mixing simple and double Lambert poles still has a quadratic cost

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The [remote-correction barrier](remote-lambert-tail-barrier.md) used only the squared kernel. The simple kernel is a plausible escape: it can reproduce the same formal coefficient sequence with different weights and can cancel some double-pole contributions at primes. Neither freedom removes the quadratic cost.

## Statement

Let z and w be arbitrary finitely supported integer vectors and set

    F(x) = ∑_d [z_d x^d/(1−x^d)^2 + w_d x^d/(1−x^d)].

There are absolute constants h,c>0 such that, for sufficiently large M, if [x^n]F(x)=φ(n) for 1≤n≤M and H=log(2+max_d(|z_d|,|w_d|))≤hM, then the reduced denominator q of F(1/2) satisfies log q≥cM². The support cutoff is unrestricted. More generally, the denominator conclusion holds with constants depending on δ if the union of the two supports contains at least δM indices up to M. Logarithms are natural.

## The mixed prime-order inequality

For an odd prime p≥5 let j=ord_p(2), ℓ=log_p-adic(2^j), and e=v_p(ℓ)=v_p(2^j−1). Set

    A_j = ∑_{m≥1} z_{jm}/m²,   C_j = ∑_{m≥1} w_{jm}/m.

The [all-order singular-part calculation](all-order-lambert-denominators.md) gives

    F(1/2) ≡ A_j/ℓ² + C_j/ℓ  (mod ℤ_p).

Nonmultiples of j are integral. For multiples, x^d/(1−x^d) evaluated at 1/2 is 1/(2^d−1), whose singular term is 1/(mℓ), and the other summand has singular term 1/(mℓ)². Constants integral at p do not affect the formula.

Call an order active if A_j or C_j is nonzero; put E_j=∑_{p≥5:ord_p(2)=j}v_p(q) log p. Take U_j={m : z_{jm}≠0 or w_{jm}≠0}. There is an absolute implied constant such that for all active j≥3,

    E_j ≥ (log 2)φ(j) − O(H + log lcm(U_j) + log(2j)).        (1)

To prove this, if A_j=0 then C_j≠0 and the exact valuation is max(0,e−v_p(C_j)). The loss from the primitive exponent e is bounded by v_p(num C_j). For A_j≠0 put a=v_p(A_j) and v=max(0,−v_p(C_j)), with v=0 when C_j=0. If a<e−v, the double pole dominates and the positive denominator exponent is 2e−a. Otherwise the loss from 2e is at most 2e≤2(max(0,a)+v). Thus in either case the loss from 2e is at most 2(v_p(num A_j)+v_p(den C_j)). This permits cancellation of equal-order residues; it does not assume these residues are independent or unequal. The denominator of C_j divides lcm(U_j), and the numerator of A_j is bounded after clearing by lcm(U_j)^2. For C_j, clearing by lcm(U_j) incurs the harmonic factor ∑_{m∈U_j}1/m≤1+log max U_j≤1+log lcm(U_j). These bounds give the claimed losses after summing log p over the order-j primes. The primitive product has logarithm (log 2)φ(j)+O(log(2j)), as in the preceding notes; the factor p=3 only has order 2. This proves (1).

## Why remote terms cannot buy their way out

For completeness the [single-kernel argument](remote-lambert-tail-barrier.md) transfers to (1) as follows. Let K be the last nonzero index of either vector and Q=log q. It suffices to consider Q≤M² and H≤M. Order K is active with U_K={1}; by (1) and φ(K)≫K/loglog(K+3) we have K≪M²loglog M. For L=C M loglog M with a sufficiently large absolute C, the loss term in (1) is at most (log 2)φ(j)/2 for every active j>L: use log lcm(U_j)≪K/j and φ(j)≫j/loglog M. Therefore ∑_{j>L active} φ(j)≪Q.

Separate inversion over multiples gives z_d=∑_m μ(m)A_{dm}/m² and w_d=∑_m μ(m)C_{dm}/m. Thus each union-support index above L divides an active order above L. Counting divisors above L by complementary divisors, there are at most ∑_{j>L active} j/L≪Q loglog M/L=O(M) remote nonzero indices. They create M^(1+o(1)) divisor incidences in all lower orders; hence at most M^(1/2+o(1)) low orders have more than √M remote terms. A nonexceptional low order j≥αM has log lcm(U_j)≪_α loglog M+√M log M=o(M), by separately bounding the lcm of multipliers ≤L/j and the product of the remote ones.

Among δM nonzero prefix positions there are Ω_δ(M) with αM≤d≤M and φ(d)≥γM for fixed α,γ>0, by bounded mean of d/φ(d). Discard the o(M) that divide an exceptional low order (each such order covers at most L/(αM) positions). Each survivor divides an active witness j. If j is low, (1) gives E_j≥(log 2)φ(j)/2 by choosing h=h_δ small enough, since φ(j)≥φ(d)≥γM. The same inequality already holds if j is high. A witness j covers total prefix φ-weight at most

    ∑_{d|j, αM≤d≤M} φ(d) ≤ φ(j) ∑_{j/M≤m≤j/(αM)} 1/φ(m) ≪_α φ(j).

The last bound follows from the bounded mean of m/φ(m). The surviving prefix weight is Ω_δ(M²), so summing the disjoint E_j bounds Q below by Ω_δ(M²).

## Formal matching forces density, even if neither vector was specified

Using Dirichlet convolution *, the matching condition is Id*z + 1*w = φ through M. Convolve with μ and use Id*μ=φ to get φ*z+w=μ*φ through M. For an odd n≤M, every totient φ(n/d) with d proper is even. Thus

    z_n + w_n ≡ μ(n) (mod 2),   n odd.

In particular every odd squarefree n≤M belongs to the union of the supports. These have positive density (4/π²), giving the required δ. The density argument does not constrain weights beyond M.

## Exact checks and scope

At N=28, 200 signed z vectors were extended by the uniquely determined w matching all 28 totient coefficients. Exact rational arithmetic tested 5,800 prime-order loss inequalities, including 51 equal-valuation cases where their singular terms could cancel. It also checked the parity relation at 2,800 odd positions. [Cook's squared-Lambert identity](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=26) explains why these two kernels naturally arise together; the estimate here is for arbitrary finite mixed weights, with no priority claim.

This bound does not apply to arbitrary Padé approximants and says nothing about whether F(1/2) happens to approximate the target beyond what formal matching guarantees. No irrationality proof. The live discussion access blocker remains recorded in the [prior screen](lambert-truncation-barrier.md).
