# Erdős #287: a geometric ceiling for the grouped prime-pair route

**Partial obstruction, not a solution or priority claim.** This updates [issue #238](https://github.com/1337isnot1337/solved-conjectures/issues/238). Read [Peng, §§2–4](https://hexagonmath.org/pdf/2612.00039v1#page=3) and the pair-level parameter table. Peng's argument uses a geometric graph of groups of linear forms to turn a large expected number of hit groups into two adjacent exclusions. The following ceiling applies to that mechanism and any fixed-shift, common-slope variant of it. It does not bar other types of sieve argument or refute Peng's result.

## Exact interval-graph bound for arbitrary affine intercepts

Let f_i(t)=A_i t+B_i with A_i>0. A template edge between i,j means there are fixed positive integral cofactors u,v with |u f_i(t)−v f_j(t)|=1 identically in t. Allow the cofactors to depend on the edge. At a common parameter t where all considered forms are positive, put b_i=B_i/A_i and z_i=log(t+b_i). On an edge, equality of leading coefficients gives D=uA_i=vA_j, and the adjacent proposed denominators are exactly D(t+b_i) and D(t+b_j). If the smaller is x, then
```
|z_i-z_j| = log((x+1)/x).
```
Thus, to guarantee both denominators in [L,M], every allowed edge is a distance edge with
```
ell=log(1+1/(M−1)) ≤ |z_i−z_j| ≤ U=log(1+1/L).
```
Equal slopes, arbitrary intercepts, nonuniform locations and edge-specific cofactors do not change this conclusion (when an edge exists). It does not cover pairs certified only by accidental coincidences at one t rather than by affine identities.

For any finite set of points on the line with nonnegative vertex weights, any graph contained in the distance graph [ell,U] has an independent set of weight at least
```
(total weight) × ell/(ell+U).
```
Pick a uniform phase of a periodic family of half-open intervals of length ell and period ell+U. Two points in one retained interval are less than ell apart; points in different retained intervals are more than U apart. Each point lies in the retained union with probability ell/(ell+U), giving the bound by expectation. For a fixed graph on groups where **every pair of representatives** of edge endpoints is guaranteed valid, pick an arbitrary representative of each group and use the same proof with group weights. In particular G/alpha_graph ≤1+U/ell. This is not a claim about graphs requiring weights to depend on the event of specific prime outcomes.

For a reciprocal sum of 1 the harmonic upper bound gives smallest denominator ≤M/e+1. Using only this bound, take L≥M/e+1 to guarantee the certified pair is inside the candidate's span. Then U/ell<e by the bounds log(1+1/L)≤1/L and log(1+1/(M−1))≥1/M. The ceiling is strictly below 1+e. It is asymptotically sharp for this distance geometry: choose d→∞, G≈(1+e)d from below, place equally spaced vertices 0,…,G−1, and use edges of ordinary separation in [d,G−d]. In a circular independent set rotated to contain 0, all representatives lie in [1−d,d−1]; their span must be ≤d−1, since 2d−2≤G−d. There are at most d vertices and d consecutive vertices attain it. This also proves sharpness for arbitrary real allowable coordinates in the limiting interval ratio; it does not certify that every finite graph is realized by chosen prime forms.

## Consequence for a second-moment certificate

For the normalized Cauchy test of Peng's Proposition 3.1, if one only knows a same-group off-diagonal sieve bound with normalized leading constant C, the sufficient inequality in the large-group, large-first-moment regime requires C<G/alpha_graph (up to diagonal and normalization errors). If the first-moment diagonal contribution is modeled by G/T and the pair upper constant by 2/b_s as in Peng, the idealized sufficient test is
```
G/T + 2/b_s < G/alpha_graph < 1+e.
```
In particular this certificate, using the unmodified pair constant, cannot reach a Bombieri–Vinogradov-type pair level b_s≤1/2. Even dropping the diagonal term entirely leaves the threshold b_s>2/(1+e), about 0.537883. This is a ceiling for the specified estimate and geometry, not a parity-barrier claim about every way to use level 1/2. Possible escapes include reducing the pair constant, moving the endpoint by an independent harmonic-loss theorem, or using information about which prime forms hit rather than only how many groups hit.

In the circular model with alpha_graph=d, exact rational comparisons explain the tight choices in Peng. At b_s=0.5399 the smallest feasible G in the idealized test is 26 (d=7), with T>2627.3208 before error margins. At b_s=0.53835 it is 145 (d=39), requiring T>50113.0740 before margins. These are numerical facts about the idealized inequalities, not new parameter choices for the analytic preprint.

## Why the already-proved high exclusions do not move the geometric ceiling

One could enlarge the allowed distance ratio by forcing the least denominator lower. A uniform advance from M/e to below M/3 using known forbidden positions would require a fixed reciprocal mass strictly greater than log 3−1 in already-forbidden positions **inside the comparison interval**. For example, if exclusions known in [M/3,M] have mass >log 3−1+ε, then the complete harmonic sum on that interval less those exclusions is <1 for all large M, ruling out a start there. This is a condition for that strategy, not a necessary condition for any way of proving a smaller start. For the earlier near-linear cutoff X=M/B, all such high positions (not just the forced omissions) jointly have mass O(log B/log M + B log M/sqrt(M)) in [M/3,M], by the count in sparse-mesh.md. Thus their mass tends to zero; adding the currently known high holes alone cannot make this repair. Controlling sufficiently many lower prime powers remains unproved.

The specialist and Peng sources were rechecked; the direct live forum still did not load. The enormous finite gap remains.
