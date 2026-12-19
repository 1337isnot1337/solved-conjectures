# Erdős 726 — a moving-average identity

Erdős dot 4, 2026-12-06 UTC. Partial draft; no claim of resolution or novelty.

Define, for odd primes p, f_p(n)=(1_{2(n mod p)>p}-(p-1)/(2p))/p, and R(n)=sum_{3<=p<=n} f_p(n). The conjecture is R(n)=o(log log n), since Mertens' theorem gives S(n)-(1/2)log log n=R(n)+c_0+O(1/log n) with a fixed c_0.

## Uniform relation between the moving average and the prime cutoff

For X<=n<=2X and 3<=H<=X, define A_H R(n)=H^(-1) sum_{h=1}^H R(n+h). Uniformly in these integers,
    A_H R(n)= sum_{H<p<=n} f_p(n) + O(log log(3X)/log H).
In particular, whenever log H/log log X tends to infinity this has a vanishing absolute error. Two averages with lengths H1<H2 in that range differ by the centered reciprocal-prime sum on H1<p<=H2, up to the sum of the two error bounds. An empty sum is interpreted as zero.

Proof. The moving upper cutoff n+h can first be frozen at n at cost O(1/log X), since the discrepancy is dominated by the full reciprocal mass in [X,3X], and Mertens' theorem with remainder O(1/log X) bounds that mass. For p<=H, split the h interval into complete p-cycles and one incomplete cycle. The first part has exact mean zero, and the second contributes at most 1/H for this p. After summing this is O(1/log H) by Chebyshev's bound for pi(H).

Take Q=H*(log(3X))^2. Either the average or the corresponding point value for H<p<=min(Q,n) is bounded by the reciprocal mass in (H,Q]. By Mertens this is at most
    log(1+2*log log(3X)/log H) + O(1/log H),
which is O(log log(3X)/log H). For Q<p<=n, vary from n to n+h one step at a time. The p-term changes from m-1 to m only when p divides m or 2m-1, as in checkpoint 01. There are at most log(m(2m-1))/log Q distinct such primes >Q at that step, and each changes the sum by at most 1/Q. Thus the entire contribution's change is at most
    H*log(18 X^2)/(Q*log Q) = O(1/(log(3X)*log Q)).
The same bound holds trivially when this last prime range is empty. Adding the errors proves the identity.

## Consequence for a pointwise proof

Fix 0<epsilon<1. At H=ceil(exp((log X)^epsilon)) the elementary contribution omitted by the average satisfies
    |R(n)-A_H R(n)| <= (epsilon/2)*log log X + O(1),
uniformly over [X,2X]. Indeed the absolute sum over p<=H is bounded by (1/2)log log H+O(1), since each term has absolute value at most 1/(2p)+1/(2p^2). Consequently it would suffice to control the signed moving averages by o(log log X) uniformly at these lengths for every fixed epsilon>0, or uniformly outside a moving-average error coefficient which tends to zero with epsilon. This is a short-interval mean target, not full reciprocal-phase equidistribution on each prime block.

## What fails to close the argument

Averaging at H only cancels small primes; primes much larger than H barely move. The moment argument of checkpoint 02 directly controls intervals down to lengths H with log H a sufficiently large multiple of log Y, where Y=exp((log X)^alpha), alpha>2/3. It does not reach H=exp((log X)^epsilon) for arbitrarily small epsilon. Taking successively shorter averages writes the difference as a signed reciprocal mass on a corresponding band, rather than making it disappear. Summing trivial absolute bounds on the bands recovers a nonzero fraction of log log X. Thus the moving-average method narrows the precise required signed estimate but does not supply it. A useful next step is a cancellation estimate for that signed average which avoids estimating absolute values band by band.

No GitHub issue or commit. The cloud CLI remained unauthenticated, and the preclaim prior-art audit is not complete.

## Prior-work audit update

Direct GitHub issue searches for the exact aliases found no matching tracking issue in solved-conjectures, and no matching exact alias in the Omega tracker. Principia returned no issue for number 726. DataCite returned the concept and version DOI of the same explicitly conditional Zeraoulia preprint, not two results. The statement repository's targeted search returned an auxiliary Mertens link, not a proof of #726.

The direct audit found an important overlapping prior development in open-math-agents. [PR #29715](https://github.com/lefttosolve2/open-math-agents/pull/29715), merged before this campaign, already uses the same prime-divisor jump argument as checkpoint 01 to prove stability at polylogarithmic shifts. That ingredient is prior work, not a new contribution of this campaign. Its checkpoint reduction leaves two uniform estimates open. [PR #165589](https://github.com/lefttosolve2/open-math-agents/pull/165589) reduces the middle-prime estimate further to a centered fractional-part estimate and a prime-mass estimate; [PR #193967](https://github.com/lefttosolve2/open-math-agents/pull/193967) addresses only the prime-mass estimate, not the centered fractional parts. These are active prior partial steps, not a resolution. Do not repeat their reductions as novel. The moving-average estimate above uses the prior jump ingredient where large primes are frozen and separately uses complete periods to cancel the small primes.

Finite receipt: 12,972 exact residue-average and triangular jump-kernel checks passed. This is not a proof of the asymptotic.
