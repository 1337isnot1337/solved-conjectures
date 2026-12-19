# Kelly–Ulam: the high-deletion scale is r/t²

**2026-12-18, #1643. Family-specific research.** For the [universal-clique selector](MARKER-CLIQUE-EDGE-WINDOW.md), with the same consecutive loads and all-orders choice of t, write K=binom(t,2), S=floor(binom(t,t/2)/(t/2+1)). Uniformly for t³≤r≤S,

    log(D_r/binom(n,r)) = −(K/2) log(r/t²) + O(t²).

Logs are natural. This identifies the t² log t term which was inside the error in the [previous endpoint estimate](HYPERGEOMETRIC-DECK-LOG-RATE.md) and extends the lower range from t⁵ to t³. It does not address the optimum over all graph pairs or ordinary reconstruction.

## Hypergeometric moment bound

Use the exact hypergeometric reduction from the preceding note. In its notation the port-only deficit, divided by binom(M,d), is

    κ (tA)_K/(d+K)_K · E[Δ(X) 1_(X strictly decreasing)],

where A=m+t−1, M=tA−K, X counts draws from t equal groups of size A in a uniform v-subset, v=d+K, and Δ is the descending Vandermonde. Its prefactor has log K log t−K log d+O(K²/d+t³/A). We estimate the expectation for r/2≤d≤r; the same argument applies when r starts at t³/2.

Let μ=v/t and Z=X−μ·1. The product of all differences squared is bounded by their arithmetic mean to the K-th power. Since ∑_(i<j)(Z_i−Z_j)²=t||Z||₂²,

    Δ(X) ≤ (t/K)^(K/2) ||Z||₂^K

on the decreasing chamber. For any unit vector w in real t-space, w·Z is a sum from a finite centered population whose entries are bounded by 2 and whose variance is at most 1/t. This is because the population repeats each value w_i equally often. For one draw with replacement and |θ|≤1/2, Taylor expansion of its moment-generating function gives E exp(θY)≤exp(Cθ²/t) for an absolute C: the centered first term is zero and higher terms are bounded by Cθ²EY². By the convex-order comparison for sums sampled without replacement, [Hoeffding, Theorem 4](https://doi.org/10.1080/01621459.1963.10500830),

    E exp(θ w·Z) ≤ exp(C v θ²/t).

Take a Euclidean 1/2-net of the unit sphere of size at most 5^t, by the disjoint-radius-1/4-ball volume bound for a maximal separated set. Then max_w w·Z≥||Z||₂/2 over that net, and E exp(θ||Z||₂/2)≤5^t exp(Cvθ²/t) for θ>0. Choose θ=c√(Kt/v) with a sufficiently small absolute c, so θ≤1/2 for d≥t³/4. The deterministic inequality x^K≤(2K/(eθ))^K exp(θx/2), for x≥0, now gives

    E||Z||₂^K ≤ (C'√(K v/t))^K exp(O(K+t)).

After multiplication by (t/K)^(K/2), the log upper bound for the Vandermonde expectation is (K/2)log d+O(t²).

## Matching lower estimate

Let g=floor(√d/t), which tends to infinity. Construct a descending integer vector x with sum v by starting at floor(μ) in each coordinate, adding (t+1−2i)g to coordinate i, and distributing the remainder in the first positions. Gaps satisfy x_i−x_j≥2g(j−i), and all coordinates lie within O(√d) of μ, hence inside [0,A]. Stirling's estimates in the [hypergeometric entropy argument](HYPERGEOMETRIC-DECK-LOG-RATE.md#uniform-estimate-of-the-expectation) give log Pr(X=x)≥−O(t²): the log-factorial error is O(t log(tA))=O(t²), and the entropy loss is O(∑(x_i−μ)²/μ)=O(t²). The Taylor bound is uniform since x_i/μ=1+O(t/√d) and μ/A=o(1).

For this vector,

    log Δ(x) ≥ K log(2g) + ∑_(k=1)^(t−1)(t−k)log k
              ≥ (K/2)log d−O(t²).

For the last step, subtract K log t from the sum: its absolute difference is bounded by t∑_(k=1)^(t−1)log(t/k)=O(t²) by Stirling. The probability of this one vector gives the desired log lower bound for the expectation. Adding the exact prefactor proves log(F_d/binom(M,d))=−(K/2)log(d/t²)+O(t²), uniformly.

## Restore all deletion buckets

The no-port deficit is the same hypergeometric average over d conditioned on omitting no port vertex. Its binomial normalization tends to one. The tail d<r/2 is at most exp(−Ω(r log t)); this is negligible compared with exp(−O(t² log(r/t²))) throughout r≥t³/2. Indeed r/[t² log(r/t²)] grows uniformly on that range. On the complement log(d/t²) differs from log(r/t²) by O(1), and the total mass tends to one. The one-port deficit is bounded by t times the no-port deficit at r−1 before normalization. After normalization its factor t r/(n−r+1) is bounded, and r−1 is within the extended lower range. All other buckets match, proving the statement.

## Attribution and audit

The overlap mechanism for the separate one-deletion extremal question is due to [Ivanov](https://arxiv.org/abs/2608.11930v1). The determinant framework uses [Gessel–Zeilberger](https://doi.org/10.1090/S0002-9939-1992-1092920-8). The sampling comparison is Hoeffding's, rather than an assumption that draws are independent. Targeted prior-art checks did not establish an earlier identical selector estimate or a currently accepted ordinary Kelly–Ulam resolution; old full-proof claims are not resolved by this note. Self-audit checked the moment order K, the entropy cost of the separated vector, and the normalized one-port comparison. No independent review, formal verification, priority or catalogue claim.
