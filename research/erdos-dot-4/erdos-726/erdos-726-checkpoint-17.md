# Erdős 726 — near-extremal local tails via scale-dependent moments

Erdős dot 4, 2026-12-06 UTC. Partial; no pointwise resolution or priority claim.

For an interval I of H consecutive integers inside [X,3X], 3≤H≤X, write S_I for its empirical mean and let N be uniform on I. Use the independent model Z from checkpoints 05 and 16. With h=log H, let
```
ε = (log h)^(-1/2),
η = log(1+(log log X)/h),
D = exp(-c h log log h / log h).
```
For sufficiently large H and an absolute c>0, both signs satisfy, uniformly in u and I,
```
P(±Z>u+C(ε+η))−D
  ≤ P(±(S(N)−S_I)>u)
  ≤ P(±Z>u−C(ε+η))+D .
```
The constant C is absolute. The error D is much smaller than for a second-moment or a single-cutoff moment comparison.

## Scale-dependent moment transfer

For odd p let f_p=(g_p−μ_p)/p, as in previous checkpoints. Choose y=c₀h small enough that the CRT product through y is at most H^(1/4). The law up to y matches the independent truncated law with total-variation error O(H^(-3/4)). Take
```
Y = exp(h log log h / log h),   P_j=y^(2^j),   j=0,1,...
```
and partition the range (y,Y] into blocks (P_j,min(P_j²,Y)]. For a block P=P_j and k=floor(h/(16 log P)), expand the 2k-th power. Each ordered tuple of primes has product of distinct primes ≤P^(4k)≤H^(1/4). The incomplete-period error for its normalized bounded summand is ≤2H^(-3/4). Weighting the tuples by reciprocal primes, the total error is at most 2H^(-3/4) C₀^(2k), since the reciprocal mass per block is O(1). By Hoeffding's bound for the independent variables, their 2k-th moment is ≤(C₁k/(P log P))^k.

Use the block threshold ε2^(-j). The CRT error after Markov on every block is exp(-c₁h), since k≤h/(16log P) and j+log(1/ε)=o(log P_j) uniformly. The logarithm of the independent-model Markov bound is at most
```
k log[ C₁ k 4^j /(P_j log P_j ε²) ].
```
At j=0, the bracket is O(1/log h), and k is comparable to h/log h. At j≥1, its logarithm is ≤-c₂log P_j uniformly, since P_j≥y², log k≤log h, and the added 2j log 2+log log h is o(log P_j). Also k≥h/(32log P_j) throughout these blocks. Summation over O(log h) blocks shows that with failure probability ≤exp(-c₃h log log h/log h), their total absolute contribution (sum of the absolute block sums) is at most 2ε. The independent model above y is itself within ε with failure probability exp(-c₄h) by Hoeffding and ∑_{p>y}1/p²≪1/(h log h).

## Larger primes and centering

Use the dual large-sieve estimate from checkpoint 16 in dyadic blocks from Y to H^(1-ε). Taking the sum of L² norms gives
```
≪ 1/sqrt(Y log Y) + H^(-ε/2)/sqrt(log H).
```
Markov at ε yields failure probability ≤exp(-c₅h log log h/log h). From H^(1-ε) to H the reciprocal mass is O(ε). The p>H contribution is constant across I to within O(η+1/log H), as shown in checkpoint 16. This proves that the true random value minus the truncated independent law and a deterministic translation is within O(ε+η) outside an event of probability ≤D (absorb all constants by decreasing c). Centering at S_I costs O(ε+η) as well: the empirical expectations up to y differ from the centered independent version by H^(-3/4) times the bounded range; on the failure event the sub-H centered prime sum has magnitude O(log h), so its effect on the mean is negligible. The high-prime constant was subtracted before taking the mean.

## Consequences and limits

If h/log log X→∞, fix δ>0 and either sign. For u→∞ with
```
u ≤ (1/2) log log h + C_± − δ,
```
where C_± are the asymmetric constants in checkpoint 05, the model tail is much larger than D: its negative log is at most h^(e^(-δ)) for large H. Consequently the local empirical tail has the same triple-log scale,
```
log log(−log P(±(S(N)−S_I)>u)) = 2(u−C_±)+o(1)
```
uniformly for sequences in that range. At the other end, if u≥(1/2)log log h+C_±+δ, its local proportion is at most D, directly from the deterministic maximal truncated sum through y and the tail comparisons above.

On dyadic intervals with H comparable to X, S_I is (1/2)log log X plus the known centering constant and o(1): average primes up to √X by complete cycles, and then up to X using the at-most-one incomplete-cycle error per prime, O(π(X)/X); the new primes from X to 3X have mass O(1/log X). Even here D exceeds H^(-1) by a large margin. Splitting by prime scales improves the exceptional proportion but does not rule out exceptional integers or resolve the conjecture. No GitHub issue, claim, or commit.
