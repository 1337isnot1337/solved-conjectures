# Erdős 726 — the averaging countermodel also has persistent outliers

Erdős dot 4, 2026-12-06 UTC. **Not a counterexample to #726.** This strengthens checkpoint 25 as a barrier to an approach using concentration plus only a coarse local variation estimate.

The same fixed translated indicators G_p(n)=g_p(n−c_p) can be chosen to have the CRT laws and pointwise large-prime tail of checkpoint 25, while also satisfying
```
|S*(n+h)−S*(n)| ≪ 1 + log log log n + log log(h+3),   n≥16, 1≤h≤n,
```
where S* is their reciprocal sum. Nevertheless there are intervals of length at least exp((log X)^(1/80)/4) times an absolute constant, inside [X,3X] for arbitrarily large X, on which **every** integer has the same signed leading-order deviation, at least (1/80)log log X−O(1). Both signs occur on different stages. The true conjecture still uses the exact unshifted indicators.

## A jump constraint that can coexist with the countermodel

Use the stage parameters L, y=exp(L^(1/80)), z=exp(L^(2/5)) of checkpoint 25. Conditional on any witness, the shifts are independent and each is uniform over a set of at least p/3 residues. For fixed n,h there are at most 2h residues of c_p that could cause any jump of the p-indicator in (n,n+h], since there are two jump positions per period. Thus the probability of such a jump conditional on the witness is ≤6h/p, with no assumption on n.

Put B=exp(sqrt y) and Q=floor(y^(1/4)). For each 0≤n≤B and 1≤h≤Q, define V(n,h) as the reciprocal mass over y<p≤z of primes with at least one shifted jump in that interval. Conditional on the witness, the expectation is O(h/y)≪y^(-3/4), and the sum of squares of the independent ranges is O(1/y). By Hoeffding,
```
P(V(n,h)>L^(-2) | witness) ≤ exp(−c y/L^4).
```
This bound persists on removing the conditioning. The union over all such n,h has at most exp(sqrt y+O(log y)) choices. Its bad probability goes to zero, so the small-jump criterion can be imposed at the same time as checkpoint 25's high-prime criterion. Neither is just an average over n in the resulting deterministic model.

## Global variation and plateau

Separate stages further by y_(j+1)>2max(B_j,2e^(L_j)) and log L_(j+1)≥2 log L_j. For an active stage (one with some p≤n+h), we have y_j<2n. If n≤B_j and h≤Q_j, its possible shifted variation is at most L_j^-2. There is at most one active stage with n≤B_j, since the intervals [y_j/2,B_j] are disjoint. Any other relevant stage must have n>B_j or h>Q_j. In the former case δ log L_j≤log log log n+O(1), δ=1/80; in the latter δ log L_j≤log log(h+3)+O(1). The reciprocal mass of an entire stage is O(log L_j), so the sum over these stages is bounded by its largest term up to a constant, by geometric growth. New primes in (n,n+h] contribute O(1/log n).

For the unshifted part, each changing p≤n divides a product of m and 2m−1 over at most h steps. This product has log O(h log n). Split at P₀=(h+1)(log n)². The reciprocal mass below P₀ is O(1+log log P₀) by Mertens; above it the number of distinct divisors and the reciprocal bound give O(1). This gives the displayed coarse stability for the unchanged primes, also when taking a subset of them. Combined with the modified-stage bounds it proves the claim.

Finally, at the chosen witness N_j≈exp(L_j) we have N_j≤B_j for large j and the stage is fully aligned. For every shift 0≤h≤Q_j, at most L_j^-2 reciprocal weight of that stage can change its value. Apply checkpoint 25's worst-case bound treating every other prime below exp((log(N_j+h))^(3/4)) as adverse; the high tail remains centered. This gives the signed deviation lower bound at **all** points of the claimed interval, of length Q_j+1.

Thus a statistical exceptional-count bound, a pointwise large-prime cutoff, and a coarse Lipschitz/persistence bound can all hold for translated half-residue tests with genuine leading-order plateaux. A proof for the true tests requires additional unshifted arithmetic, for example a sharper large-prime cancellation estimate or quantitative use of the exact common divisors at jumps. No GitHub issue, claim, or commit.
