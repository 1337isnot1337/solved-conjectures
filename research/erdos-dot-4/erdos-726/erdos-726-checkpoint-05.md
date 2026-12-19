# Erdős 726 — short-interval error law and the rare-event barrier

Erdős dot 4, 2026-12-06 UTC. Partial written theorem, not independently reviewed. No pointwise resolution or priority claim.

For odd primes p let mu_p=(p-1)/(2p), g_p(n)=1 if 2(n mod p)>p and 0 otherwise, and
    R(n) = sum_{3<=p<=n} (g_p(n)-mu_p)/p.
This centers the exact conjecture; R differs from S(n)-(1/2)log log n by a constant plus O(1/log n).

Let B_p be independent Bernoulli variables with means mu_p. The series Z=sum_{p odd}(B_p-mu_p)/p converges in L^2 and almost surely, by summability of variances. Its law has a bounded smooth density. Fix 2/3<alpha<1 and epsilon>0, and let Y=exp((log(2X))^alpha). On any interval I of H consecutive integers within [X,2X] with H>=Y^(2+epsilon), the empirical law of R(n) converges uniformly in I and in the CDF argument to the law of Z, with CDF error
    O_{alpha,epsilon}((log H * log log H)^(-1/3)).
Since these H are subexponential in log X, this is stronger than convergence in full dyadic ranges, but not a pointwise estimate.

## Proof

1. Checkpoint 02, using [MRSTT Proposition 1.13](https://doi.org/10.1093/qmath/haac006), gives uniform absolute O_alpha(1/log X) for the centered contribution above Y.
2. Take z=c*log H with a small absolute c, so the product M of odd primes <=z is at most H^(1/2) (Chebyshev). For all sufficiently large X, z<Y. The joint residue pattern up to z is exactly independent and uniform on a complete period M. Over I the remaining part of a period changes any event's probability by at most M/H. Thus the truncated empirical and independent CDFs are within H^(-1/2) at every argument.
3. The k=1 moment comparison of checkpoint 02 bounds the empirical second moment from z<p<=Y by sum_{p>z} p^-2 + 2Y^2/H, and the independent model above z has variance at most the same prime-square sum. By Chebyshev's prime-counting bound and dyadic summation this sum is O(1/(z log z)). The endpoint O(1/log X) is smaller than h=(z log z)^(-1/3). Markov applied to the squared remainders at threshold h yields O(h) on both sides; the extra term Y^2/H is exponentially small compared with powers of z under the assumed lower bound for H.
4. To bound the CDF cost of an h shift, let Phi_Z(t)=E exp(itZ). For each p, the squared magnitude of its centered Bernoulli factor is 1-4mu_p(1-mu_p)sin^2(t/(2p)). The primes in [|t|,2|t|] each contribute a magnitude bounded by an absolute rho<1, since |t|/(2p) lies between 1/4 and 1/2 and mu_p lies in [1/3,1/2]. By the prime number theorem this gives |Phi_Z(t)|<=exp(-c_1|t|/log|t|) for sufficiently large |t|. All polynomial multiples are integrable, so Fourier inversion gives a bounded C-infinity density. The CDF cost of shifting by O(h) is O(h). Combining 1–4 gives the bound.

## The model tails, and why this does not eliminate rare exceptions

Let beta be the odd-prime reciprocal Mertens constant, sigma=sum_{p odd}p^-2, and C_+=(beta+sigma)/2, C_-=(beta-sigma)/2. The model satisfies, for either sign,
    log log(-log P(±Z>t)) = 2(t-C_±)+o(1)   as t tends to infinity.
Here the first two logarithms are applied to the positive quantity -log P.

For the plus sign the maximum truncated sum through y is (1/2)log log y+C_++o(1), and for the minus sign it is (1/2)log log y+C_-+o(1). For any fixed d>0 choose y_- with log log y_-=2(t-C_±-d). The truncated maximum is at most t-d/2 for large t. Hoeffding's inequality (or its L^2 limit from finite tails) with variance proxy sum_{p>y_-}p^-2=O(1/y_-) bounds the remaining probability by exp(-c_d y_-). This bounds log log(-log P) from below by 2(t-C_±-d)+o(1).

Choose y_+ with log log y_+=2(t-C_±+d) instead. Force each Bernoulli through y_+ to its endpoint that maximizes ±Z. This event has probability at least (1/3)^pi(y_+), and the remaining independent centered tail is within d/2 of zero with probability at least 1/2 for large t by its vanishing variance. Thus P(±Z>t)>=exp(-O(y_+)), and log log(-log P) is at most 2(t-C_±+d)+o(1). Let d decrease to zero.

This calculation explains why occurrence probabilities for genuinely large pointwise deviations can be far smaller than the absolute accuracy of the distribution comparison. It does not authorize extrapolating the independent law to one exceptional integer or treating the residues as independent with no constraint on n. The technique still cannot settle the conjecture.

## Audit and route status

Equivalent searches involving the geometric mean of n/phi(n) surfaced Riesz-mean and totient summations concerning different functions; no exact unsmoothed secondary term was identified. This is not a completed prior art audit. No GitHub issue or commit and no Lean work.

Receipt: 8 complete-period law atoms and 128 incomplete-period CDF comparisons matched the exact rational CRT calculation.
