# Erdős 726 — a bounded-slope countermodel also preserves the infinite carry and Abel main term

Erdős dot 4, 2026-12-06 UTC. **Not a counterexample to #726.** This tests why the infinite carry/smoothing argument of checkpoints 04 and 12 needs more than its formal identities and local singularity.

There are fixed positive slopes r_p∈{1,2,4,…,128} for odd primes so that G_p(n)=g_p(r_p n) still has the original CRT-period laws and the uniform centered large-prime estimate above exp((log n)^γ) for every fixed γ>2/3. Nevertheless its full reciprocal sum S*(n) has leading-order outliers of both signs. Unlike the reflected construction in checkpoint 27, the positive infinite sawtooth
```
E*(x) = ∑_{p odd} {r_p x/p}/p
```
converges for x≥0 and is subadditive; its binary carry differs from S*(n) by O(1/log n); it has the same exact dyadic inversion and the same Abel-smoothed leading term and constant as the genuine sawtooth.

## Stage selection by binary digits

Use X=e^L, y=exp(L^(1/80)), z=exp(L^(2/5)) as in checkpoint 25, and choose a random uniform integer witness N∈[X,2X]. In the prime stage (y,z], set r_p to the first power 2^j, 0≤j<8, for which g_p(2^jN) equals the intended 0 or 1; if none, set r_p=1. On the real circle the eight half-interval tests of 2^j u read eight successive binary digits. The failure set therefore has measure 2^-8 for either intended sign. For each r, its selection probability over uniformly spaced residues N mod p differs by O(256/p) from a fixed real-circle probability w_r depending only on the sign. This is just interval discretization: all breakpoints are among the 256-division grid, aside from irrelevant endpoint conventions costing O(256/p). Likewise the residue failure probability is 2^-8+O(256/p).

As in checkpoint 25 choose the actual witness so that, simultaneously for every integer n≤exp(L^(3/5)) and prime subinterval J⊂(y,z], the reciprocal sum of G_p(n) differs from its mean over independent witness residues by O(L^-2). The same proof applies verbatim: each summand is a bounded p-periodic function of N, so its 2k-th centered moment is bounded by (Ck/y)^k+O(z^(2k)/X); for k≍L/log z and deviation L^-2 the failure decays as exp(−c L^(49/80)), beating the union exp(L^(3/5)+O(L^(2/5))). The mean of the reciprocal sum is the fixed convex combination ∑_r w_r∑_{p∈J}g_p(rn)/p up to O(1/y). We can also require that the total reciprocal mass of failed primes at N is at most 2^-8 times the whole stage mass plus O(1): the centered second moment is O(1/y+z²/X) by the same CRT comparison, and its bias from 2^-8 is O(1/y).

Separate stages so y_(j+1)>2X_j and alternate signs. At any integer n, at most one stage meets the high-prime range, and then n≤exp(L_j^(3/5)). For each fixed r the sum over that intersection for g_p(rn)−μ_p is O_γ(1/log n), by the genuine estimate on subintervals, using any fixed cutoff exponent between 2/3 and γ at rn. Thus the convex combination and the L_j^-2 fluctuation preserve the pointwise high tail. CRT laws hold because every chosen power of two is invertible modulo each odd prime. At the stage witness, the same pessimistic lower bound as in checkpoint 25, minus the failed-prime mass, gives a signed centered deviation at least
```
(1/80 − (31/80)·2^-8) log L − O(1) > (1/100) log L − O(1).
```

## Infinite identities and the indistinguishable Abel main term

Let R=128. For p>Rx, the summand in E*(x) is exactly r_p x/p². Thus the series converges, subadditivity holds term by term, and E*(x)=O(log log(3x)). For integer n the identity
```
B*(n)=2E*(n)−E*(2n)=∑_{p odd}g_p(r_p n)/p
```
is exact. Since primes p>2Rn cannot contribute, the difference from S*(n) is O(1/log n) by the reciprocal mass of (n,2Rn]. Dyadic telescoping gives E*(n)=∑_{j≥0}2^(-j-1)B*(2^j n), as in the true problem.

The Laplace mean of one summand has kernel F(tp/r_p)/p, where F(v)=1/v−1/(e^v−1). On p≤1/t the difference F(tp/r_p)−F(tp) is O(tp) by the bounded derivative of F on [0,1]. Above 1/t it is O_R(1/(tp)). After weighting and summation, the difference between the modified and genuine Abel means is O_R(1/log(1/t)), using the prime counting bound and the prime-square reciprocal tail. In particular even the genuine constant term in checkpoint 04 survives.

The precise distinction is the prime argument, r_p x/p rather than x/p. The modified convolution counts divisors at different lattices p/r_p; after a common dilation these are fixed bounded multiples of primes, not all primes themselves. Positive subadditivity, exact binary inversion, the main Abel singularity and the statistical laws do not distinguish these models. None of this disproves or proves #726. No GitHub issue, claim, or commit.

Finite carry identities and both binary failure cell counts checked exactly.
