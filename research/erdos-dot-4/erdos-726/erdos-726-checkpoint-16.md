# Erdős 726 — uniform local fluctuations and a CRT obstruction at shorter scales

Erdős dot 4, 2026-12-06 UTC. Partial work, no solution or priority claim.

Let I be any H consecutive integers contained in [X,3X], with 3≤H≤X, and N uniform on I. Let μ_p=(p−1)/(2p) for odd p, and Z=∑_{p odd}(B_p−μ_p)/p for independent Bernoulli variables with means μ_p. Write S_I for the empirical mean of S over I. Uniformly in I,
```
W₂(law(S(N)−S_I), law(Z))
 ≪ (log H)^(-1/2) + log(1+(log log X)/(log H)).
```
Here W₂ is the infimum of the root mean square distance over couplings. In particular, every interval with log H/log log X→∞ has the same centered limiting law, with no use of the reciprocal prime exponential sum estimate. These intervals can be far shorter than those in checkpoint 05. In contrast, for every fixed 0<α<1 this uniform W₂ conclusion fails if it is required on all intervals of lengths H and 2H, with H=floor((log X)^α). This failure does not refute the conjecture about S(n)'s leading term.

## Uniform local law

For odd p let f_p(n)=(1_(2(n mod p)>p)−μ_p)/p. In the discrete Fourier expansion of f_p, the constant coefficient is zero, and the sum of the squared coefficient magnitudes is μ_p(1−μ_p)/p² by Parseval. For a range P<p≤2P, distinct nonzero fractions a/p are 1/(4P²)-spaced modulo one. The dual [Montgomery–Vaughan large sieve](https://doi.org/10.1112%2FS0025579300004708) therefore gives
```
|| ∑_{P<p≤2P} f_p ||_(L²(I)) ≪ ((1+P²/H)/(P log P))^(1/2).
```
The same bound holds on any partial block. The norm is normalized by H. Sum dyadically from y≤H to H using the triangle inequality: the contributions decreasing in P sum to O((y log y)^(-1/2)), and those increasing in P to O((log H)^(-1/2)). For the second assertion, one may split at P=√H; above it the logarithms are comparable to log H and the terms sum geometrically.

Take y=c log H, c small. The CRT product of the odd primes through y is M≤H^(1/4). On I the joint residue law differs in total variation from independent uniform residues by O(M/H), since each residue mod M occurs floor(H/M) or ceil(H/M) times. Coupling with equal residues except on an O(M/H) event costs O((M/H)^(1/2) log log(3y)) in W₂. The omitted random tail beyond y has root variance O((y log y)^(-1/2)). This proves that the entire p≤H portion has centered limit Z, with error O((log H)^(-1/2)).

For p>H the contribution relative to the left endpoint can change only when a prime enters the summation or divides one of the integers m,2m−1 associated with a unit step. The new primes above the left endpoint have total reciprocal mass O(1/log X); the product of the at most 2H relevant nonzero integers has logarithm O(H log X). Primes in (H,H(log X)^2] have total reciprocal mass O(log(1+log log X/log H)+1/log H), by the Chebyshev bound and partial summation. Larger primes dividing the product have total reciprocal mass O(1/(log X log H)), by bounding their count and then dividing by H(log X)^2. Thus the p>H portion is a constant plus a uniformly bounded error of the stated size. Recentering at the empirical mean costs at most the root mean square error under any coupling to Z (or center the coupling directly). This proves the bound.

## Why the shortest intervals cannot all have the same variance

Put L=log X, H=floor(L^α), and choose c small enough that M=∏_(2H<p≤cL) p≤ X^(1/4). On n₀∈[X,2X] with n₀≡0 (mod M), compare means of S over the adjacent intervals I_-=[n₀−H,n₀) and I_+=[n₀,n₀+H). All prescribed primes contribute 1/p on I_- and zero on I_+. Their total difference is log(1/α)+o(1) by prime Mertens.

Average over this progression of n₀. For every unprescribed odd prime p≤√X and each shift in the two intervals, the progression runs over complete p-cycles with both means equal up to O(pM/X). After weighting by 1/p and summing, the extra mean difference is O(M/√X)=o(1). For primes above √X, the difference of the two means is uniformly o(1), without averaging: for all steps in their union the product of m and 2m−1 has log O(H log X) and hence at most O(H) prime divisors exceeding √X; their total weight is O(H/√X). Entering primes cost O(H/X). Consequently some pair has its means separated by at least log(1/α)+o(1). To stay literally inside [X,3X], restrict n₀ to [X+H,2X], which leaves the same error estimates.

If the same W₂ limit held uniformly for I_-, I_+ and their union, each of their variances would tend to Var(Z). But the variance of the union is the average of the two half variances plus one quarter the squared difference of the means. The separation contradicts convergence of all three to the same variance. This is an obstruction to exporting the universal local law to such short scales, not to S(n)~(1/2)log log n. The local theorem still leaves interval means uncontrolled; those means contain the hard prime range revealed by checkpoint 15. No GitHub issue, claim, or commit.
