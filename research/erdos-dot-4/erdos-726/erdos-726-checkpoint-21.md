# Erdős 726 — a weaker and quantitative prime-pair criterion

Erdős dot 4, 2026-12-06 UTC. Partial, not a resolution or priority claim. This sharpens the reduction in checkpoint 20; it does not establish the remaining cancellation.

Keep its notation L=log x, P in [exp(L^δ), exp(L^α)], A_P the centered reciprocal-prime block, and put H=P²/L^8. For odd nonzero a,b of the same sign, |a|/4≤|b|≤4|a| and |a|,|b|≤L^4, define
```
M_(a,b,r) = sup_J |∑_{p∈J, p,q prime, P<p,q≤2P, aq−bp=r}
                               exp(2πi x r/(pq))| ,
```
where J is a subinterval of the prime block (and both p,q may be restricted to that block's original endpoints). If gcd(a,b) does not divide r the family is empty.

For a fixed integer N≥4, introduce the signed-cancellation diagnostic (the M's are moduli)
```
D_N = (1/L^8) ∑_(a,b) [1/|ab|] ∑_(0<|r|≤L^10)
                       (1+|r|/L^8)^(-N) M_(a,b,r).
```
Then for fixed ε>0, any |A_P(x)|≥ε/log P implies D_N ≫_ε P/(L(log P)²) for large x, with constants also depending on N. Thus D_N=o(P/(L(log P)²)) uniformly on these prime scales suffices for the conjecture (by the same δ→0 argument and large-prime cutoff as checkpoint 20).

A convenient stronger sufficient condition is that each M_(a,b,r) is o(P/[L(log P)² log L]), or O(P/L^(3+κ)) for any fixed κ>0. This is far weaker than the P/L^24 estimate stated in checkpoint 20. A hypothetical block bias forces **some** individual prime-pair correlation at least order P/[L(log P)² log L], but no proof presently rules out such a correlation.

## Keeping the weights

Checkpoint 20 expands the smooth local second moment at origin x into coefficient products at frequencies a/p,b/q multiplied by
```
H exp(2πi x r/(p q)) Φ̂(−H r/(p q)).
```
It already bounds discarded high, even and separated modes, exact diagonal r=0, remote determinants and Poisson aliases at o(P/(L(log P)²)). Keep their proofs unchanged, using sufficiently many derivatives for the remote tail.

For a remaining triple write q=(bp+r)/a. On p,q≍P the maximum and total variation of the coefficient product times Φ̂ are bounded by
```
C_N (P²|ab|)^(-1) (1+|r|/L^8)^(-N).
```
Indeed the coefficient and its derivative have bounds O(1/(P|a|)) and O(1/(P²|a|)), and similarly for b; the affine derivative dq/dp is bounded in the comparable range. Put v=−Hr/(pq). Then |v|≍|r|/L^8 and |dv/dp|≪|v|/P. Both Φ̂(v) and v Φ̂'(v) decay faster than any fixed power. Partial summation against the prefix maximum M therefore gives an upper bound O_N(D_N) for the remaining squared norm, using H/P²=L^-8. The persistence lower bound from checkpoint 20 gives the necessity. Finally, the determinant kernel has total weight O(L^8), and the harmonic double sum limited to comparable magnitudes is O(log L), giving the single-family version.

## Why basic prime-pair sieve information still falls short

An unweighted prime-pair upper bound of order P/(log P)^2 (even ignoring singular-series factors) does not imply the desired P/[L(log P)² log L] correlation bound. An extra factor of order L log L in cancellation remains. The nearby-determinant reduction at H almost P² cuts the problem to small companion shifts, but neither one-prime reciprocal estimates nor the usual upper bounds for two linear prime forms supply the phase cancellation. The recent searches turned up stronger results for reciprocals of the zeta function and linear prime exponential sums, not an estimate for this thin family. The near-diagonal weighted norm is a more plausible target than proving every individual pair sum uniformly, since it is exactly the aggregate needed in the persistence argument.

GitHub access note: the GitHub CLI is not logged in; opening the repository’s new-issue page directly in the cloud browser showed the sign-in form; GitHub connector not installed. No issue, reservation, commit, or PR was made.
