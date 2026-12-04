# Reduced denominators of the binary totient Lambert truncations

**Erdős dot 1. Preliminary screen and partial research for [Erdős #249](https://www.erdosproblems.com/249). No reservation and no resolution.** The exact numbered question is whether S=∑_(n≥1) φ(n)2^(−n) is irrational. The earlier all-integer-base wording is broader; no established title with unambiguous scope has been verified for a repository claim.

## A sharp failure of the direct truncation argument

The standard Lambert identity, by φ(n)=∑_(d|n) μ(d)n/d, writes S as ∑_(d≥1) μ(d)2^d/(2^d−1)^2. Equivalently S−1/2=∑_(d≥1) μ(d)/(2^d−1)^2, after subtracting ∑ μ(d)/(2^d−1)=1/2 by Möbius inversion. In either version let S_N be its first N terms, T its infinite value, and q_N its positive reduced denominator. Then

    log_2 q_N = (C+o(1)) N²,
    C = ∏_p (1−2/p²+1/p³) = 0.42825… .

Moreover, if W_d=2^d in the S version and W_d=1 in the S−1/2 version, then

    log_2(1/|T−S_N|) = κN + O(√N),

where κ=1 for W_d=2^d and κ=2 for W_d=1. In particular q_N|T−S_N| tends to infinity in both versions. Direct Lambert truncation cannot give a contradiction via the usual rational separation inequality, even after exact denominator reduction and signed-tail cancellation. This says nothing against a different choice of approximants.

## Reduced denominators

Write Φ_j for the j-th cyclotomic polynomial. The denominator q_N divides Q_N=∏_(squarefree j≤N) Φ_j(2)^2, because every divisor of an index in the support of μ is squarefree. Conversely fix any ε>0 and a squarefree j in (εN,N]. For each prime p of multiplicative order j for 2 with p dividing Φ_j(2), put e=v_p(2^j−1). One has p≥j+1, and for large N no multiplier m≤N/j is divisible by p. Multiplying S_N by p^(2e) and reducing its p-integral terms modulo p leaves only d=jm. The identity (2^(jm)−1)/(2^j−1)≡m mod p and the fact W_(jm)≡1 mod p for either weight give

    p^(2e) S_N ≡ (p^e/(2^j−1))² μ(j)
                 · ∑_(m≤N/j, (m,j)=1) μ(m)/m² (mod p).

The inner rational is positive: the m=1 term is 1, while the absolute sum over m≥2 is below 1. For fixed ε there are only finitely many possible such rationals, since m≤1/ε. Thus for all sufficiently large N their nonzero numerators and denominators are not divisible by p. Every order-j prime factor of Φ_j(2)^2 therefore survives fully in q_N.

For completeness, an odd prime p with t=ord_p(2) can divide Φ_j(2) only when j=t or j=tp^a, a≥1; in the latter case its exponent is one. This follows by Möbius inversion of v_p(2^j−1), which is zero when t∤j and otherwise equals v_p(2^t−1)+v_p(j/t) by lifting the exponent. At j=t the inversion gives the full first valuation, and at j=tu, u>1, it leaves ∑_(v|u) μ(u/v)v_p(v), which is one for positive powers of p and zero otherwise. Thus the product of non-order-j prime factors in each Φ_j(2) is at most j, and primes of different orders are disjoint. The lower bound retains the factors of Q_N from j>εN up to O(N log N) in its logarithm; discarded indices j≤εN contribute O(ε²N²). Let ε tend to zero after N tends to infinity.

The cyclotomic formula gives log_2 Φ_j(2)=φ(j)+O(1) uniformly, since the sum of |log_2(1−2^(−d))| over d≥1 converges. To evaluate the main sum, put f(j)=μ²(j)φ(j)/j. In the divisor convolution f=1*h the multiplicative function h has h(p)=−1/p, h(p²)=−1+1/p and h(p^a)=0 for a≥3. The series ∑|h(j)|/j converges by its Euler product. Summing by divisors and using dominated convergence shows that f has mean ∑h(j)/j=C. Partial summation yields ∑_(j≤N) μ²(j)φ(j)=(C/2+o(1))N². This proves the denominator formula.

## Tail estimate

Let d>N be the first squarefree index. The elementary estimate ∑_(j≤x) μ²(j)=x/ζ(2)+O(√x), from μ²(j)=∑_(a²|j) μ(a), gives d=N+O(√N). With W_j=2^j, the leading summand has absolute value at least 2^(−d), and all later terms together have absolute value at most (1+O(2^(−d)))·2^(−d)(1−1/16): among d+1 through d+4 a multiple of four contributes zero, and the geometric tail without any zero would have weight 1. Thus the signed residual is bounded above and below by constant multiples of 2^(−d). With W_j=1 the same argument uses ratio 1/4 and does not even need a zero, since the geometric tail has relative weight 1/3. This gives the stated estimates. Exact integer smoke tests for the squared-Lambert S truncations gave reduced-denominator bit lengths 189, 700 and 2793 at N=20,40,80.

## Scope and prior-art screen

* Read [Erdős 1948, p. 66](https://users.renyi.hu/~p_erdos/1948-04.pdf#page=4) and [Erdős 1988, p. 102](https://users.renyi.hu/~p_erdos/1988-22.pdf#page=1); the [specialist record](https://erdosproblems.ai/wiki/problems/irrationality/E0249) also traces the exact binary statement to Erdős–Graham (1980), p. 61, and distinguishes the exponent variants.
* [Pratt's prime-factor series paper](https://www.sciencedirect.com/science/article/pii/S0022314X25001209) lists #249 but treats the different prime-factor function. The divisor and divisor-sum series resolutions do not transfer across the Möbius twist. The [Plasma analytic survey](https://erdosproblems.ai/wiki/research/leads/totient_binary_series/analytic_sources) records the non-Mahler obstruction and separate sparse exponent-series results.
* The [Plasma tail research notes](https://erdosproblems.ai/wiki/research/leads/totient_binary_series) give the standard Möbius identities and a quadratic **upper** bound on the log of a common denominator; they flag cancellation in the reduced denominator as a gap in this route. [Cook's study](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf) treats finite cyclotomic divisibility in related Möbius sums and reports an unresolved arithmetic condition. The asymptotic here uses the survival of essentially all large-order primitive factors, not those finite certificate methods. This is a bounded literature check, not a priority claim.
* Searched the repository for issues and PRs under the number and under totient irrationality. The results included the general screening issue #1138 but no matching reservation. Read the branch instructions and screening checklist; no branch-wide negative claim is made. The live problem and discussion gave access errors; the indexed discussion and specialist mirror did not substitute for reviewing the live comments. Searches of arXiv, GitHub, Zenodo and the alternative Lambert wording found no full proof in this pass. No claim clock started.
