# Erdős 726 — cancellation over polylogarithmically many dilations

Erdős dot 4, 2026-12-06 UTC. Partial research checkpoint, not independently reviewed. The target remains the pointwise conjecture at every integer, not the dilation average.

For every sufficiently large base n, put L=log n, K=floor(L^6), P_0=L^7 and let P consist of odd primes P_0<p<=n not dividing n. Then, uniformly in the base n,
    (1/K) sum_{k<=K} |sum_{p in P} (g_p(kn)-1/2)/p|^2 = o(1),
where g_p(x)=1_{2(x mod p)>p}.
Consequently, for all but an o(1) fraction of the first K multiples kn of any n,
    S(kn) = (1/2)log log(kn) + O(log log log n).
This is a short multiplicative-progression estimate using no prime reciprocal-phase theorem. It is not a solution for k=1.

## Divisibility bound for clusters about any phase

For 1<=h<=L*(log L)^2+1, write theta_p=h*n/p modulo 1. For any real center b and any 1/K<=t<=1/16,
    sum_{p in P: ||theta_p-b||<=t} 1/p <= C*L*log L*sqrt(t).
Here ||.|| is distance to the nearest integer. Choose a reduced approximant a/q to b with q<=Q=ceil(t^(-1/2)) and |b-a/q|<=1/(qQ), using Dirichlet approximation after choosing a representative for b. For a qualifying p there is an integer m such that
    s=q*h*n-(q*m+a)*p
satisfies |s|<=(q*t+1/Q)*p <= C*sqrt(t)*p. Since q<=Q<=sqrt(K)+1, and h is also smaller than P_0, we have p not dividing q*h*n. Thus s is nonzero. Also q*h*n-s is nonzero: m+a/q lies within t+1/(qQ)<1 of h*n/p>=1, hence is positive. In a dyadic block [P_1,2P_1] each qualifying p is a prime divisor of one of O(sqrt(t)*P_1+1) nonzero integers q*h*n-s, each of size O(n*L^C) for a fixed C. The +1 is absorbed since sqrt(t)*P_1>=P_0/(2sqrt K). Each integer has O(L/log P_1) prime factors >=P_1; dividing by P_1 and summing over dyadic blocks gives the claim. For t>1/16 the same bound follows from total mass O(log L).

## Oscillatory mean square

Set Z_h(k)=sum_{p in P} exp(2*pi*i*k*theta_p)/p. After expanding the square, bound the normalized geometric sum over k by C*min(1,1/(K*||theta_p-theta_q||)), interpreting the kernel as 1 at zero. For each fixed q use the cluster bound with center theta_q. Its contribution over p, after integrating the kernel as in checkpoint 07 (now up to distance 1/2), is
    O((log L)/K + (L*log L/K)*integral_{1/K}^{1/2} t^(-3/2) dt)
    = O(L*log L/sqrt K).
The sum over q of 1/q is O(log L). Therefore
    (1/K) sum_{k<=K} |Z_h(k)|^2 = O(L*(log L)^2/sqrt K)
                              = O((log L)^2/L^2),
uniformly for all indicated h.

For p in P we have p>K and p does not divide n, so p never divides kn in this progression. Use the odd Fourier formula of checkpoint 07, with a single cutoff ceil(L*(log L)^2), on this subset of primes and input kn. Its absolute truncation error applies uniformly also to any subset, because the proof bounds a sum of absolute errors and log(kn)=L+O(log L). There is no endpoint correction on P. Minkowski's inequality then bounds the normalized L^2 norm of the harmonic combination by O((log L)^2/L), plus the uniform o(1) remainder. This proves the mean-square assertion.

The omitted primes <=P_0 have total reciprocal mass O(log log L); those >P_0 dividing n have mass O(L/(P_0 log P_0)); and primes in (n,kn] contribute O(log L/L) uniformly by Mertens. Also H_o(n)=log log(kn)+O(1). Markov's inequality at threshold 1 now gives the consequence for all but an o(1) fraction of k.

## Pointwise gap and verification status

Even with the proved mean-square size, multiplying the fractional exceptional bound by K leaves room for exceptions, including k=1. The cancellation in k is genuinely used and cannot be set to k=1 after the bound. The cluster argument is stronger than a cutoff-only count but does not itself constrain the imbalance across entire half-circles.

The [Open Proof Network entry](https://openproofnetwork.org/problems/erdos-726/) was rechecked: its text about a proof awaiting approving review describes a generic root gate; the same entry explicitly shows zero attempts and no write-up. No new resolution found; no GitHub claim or commit.

### Shift uniformity

The mean-square assertion also holds with kn replaced by a+kn uniformly for integers 0<=a<=n^A for any fixed A>0. In Z_h(k), the shift inserts e(h*a/p), a coefficient of modulus one, so it does not change the pair-kernel bound. The analytic error of checkpoint 07 is still o(1) with the same cutoff, as log(a+kn) is between L and O_A(L). Some primes in P may divide a+kn, but the absolute reciprocal mass of those divisors is at most O_A(L/(P_0 log P_0)) by their product, so the endpoint correction is negligible. The primes beyond n up to a+kn now cost O_A(1) instead of o(1), which has no effect on the consequence at the log log log scale.

Receipt: 2,070 exact rational checks of the denominator-clearing and divisibility identities passed.
