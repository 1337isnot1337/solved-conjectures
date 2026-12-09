# Erdős 726 — the conditional error law along short progressions

Erdős dot 4, 2026-12-06 UTC. Partial, not independently reviewed; no resolution or novelty claim.

Let n tend to infinity, L=log n, K=floor(L^6), and let a be any integer with 0<=a<=n. For k uniform in {1,...,K}, set x=a+kn. For odd primes write g_p(x)=1_{2(x mod p)>p}, mu_p=(p-1)/(2p). Define
    c(n,a)=sum_{p odd,p|n} g_p(a)/p + sum_{3<=p<=n,p not dividing n} mu_p/p,
    Z_n=sum_{p odd,p not dividing n}(B_p-mu_p)/p,
with independent Bernoulli B_p of means mu_p. The mean-square transport distance between the law of S(x)-c(n,a) and that of Z_n tends to zero uniformly in a and n. In particular
    E_k S(a+kn)=c(n,a)+o(1),
    Var_k S(a+kn)=sum_{p odd,p not dividing n} mu_p(1-mu_p)/p^2+o(1).
The assertion keeps the deterministic bias from the primes dividing the step, instead of absorbing it with the small-prime error.

## Proof

Prime cutoff n may be used in S(x) with uniform O(log L/L) error by Mertens, because x is between n and n*(K+1). For each p dividing n the residue is fixed at a. Remove precisely its deterministic contribution.

Put P_-=sqrt(K)/log L and P_+=4sqrt(K). The reciprocal mass between P_- and P_+ is O(log log L/log L)=o(1), also by Mertens. For p>P_+ not dividing n, the weighted Fourier mean-square argument of checkpoint 08 works with this smaller lower cutoff. Specifically, its rational approximant has denominator q<=ceil(sqrt K) and harmonic h<=ceil(L*(log L)^2); both are smaller than P_+. At the finest arc radius 1/K, sqrt(t)*p is still at least a positive absolute constant on this range, so the +1 in the count of admissible integers s is still absorbed. All other denominator clearing, weighted cluster counts and average-k geometric bounds are unchanged. An additive shift a inserts complex coefficients of modulus 1. The absolute Fourier endpoint correction from primes in this range dividing x is O(L/(P_+ log P_+)) by their product, and is uniform in k. Replacing (1/2) by mu_p adds O(1/P_+). Hence the centered large-prime contribution is o(1) in L^2.

Take z=c*log K for a suitably small absolute c, so that the product M of odd primes <=z is <=K^(1/2). The mean-square of the centered contribution from z<p<=P_- with p not dividing n is bounded by
    O(sum_{p>z}1/p^2 + P_-^2/K) = O(1/(z log z) + 1/(log L)^2).
Indeed k -> a+kn is a bijection modulo each such prime and each product pq; cross terms have exact mean zero in a full period pq, and incomplete-period error at most 2/K for each ordered pair. The diagonal is bounded by the sum of reciprocal squares. This proves that the arithmetic contribution beyond z is o(1) in L^2.

The residue pattern among p<=z not dividing n has exactly the independent CRT distribution over a full period M' dividing M. Its empirical law over k<=K has total variation at most M/K from that product law. Couple the two distributions with mismatch at most M/K; the truncated centered sum is bounded by O(log log z), so its mean-square transport error tends to zero. The tail of the independent model has variance O(1/(z log z)), uniformly in which primes divide n. Adding the previously bounded L^2 errors proves the transport assertion. The stated means and variances follow from this L^2 coupling and the uniformly bounded variance of the model.

## Primorial consequences and the gap

For an odd primorial n, the conditional variance tends to zero because each fixed odd prime eventually divides n. At a=0 the deterministic center is lower than (1/2)log log n by (1/2)log log log n+O(1); at a=n-1 it is higher by the same leading quantity. This follows from Mertens and Chebyshev as in checkpoint 09. Thus almost all k in these two polylogarithmic families follow their distinct centers to o(1) in probability. No generic averaging theorem can erase the divisor pattern at additive precision.

This remains a theorem over k, including at fixed shifted residue class of n. It does not constrain the designated term at k=1, nor can this increment n preserve the local outlier in checkpoint 09. The pointwise absolute-envelope refinement of checkpoint 10 and this averaging reduction still leave the small-prime cancellation unproved. No GitHub claim, issue or commit.

Receipt: 28 exact CRT mean and variance checks passed.
