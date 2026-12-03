# Erdős #287: exact moment obstruction for the grouped sieve

**Partial result, not a solution or reservation.** This follows grouped-sieve-geometry.md for [issue #238](https://github.com/1337isnot1337/solved-conjectures/issues/238). [Peng, §3](https://hexagonmath.org/pdf/2612.00039v1#page=5) uses the expectation and within-group second moments of prime hits. The next question was whether stronger bookkeeping of the same type, including *all* uniform prime-pair upper bounds, could beat the geometric ceiling. The results below answer this in a precise abstract model. They do not claim that artificial hits are prime values.

## Arbitrary graph: all-pair upper bounds still admit a no-edge model

Give each vertex (group) of a finite graph a finite set of trials (forms) with prescribed positive target expectations π_i. Let C≥χ_f, the fractional chromatic number of the graph, and assume Cπ_i≤1. Then there is a probability model with these trial marginals, no simultaneously occupied adjacent groups, and, for every set of r distinct trials,
```
Pr(all r trials hit) ≤ C^(r−1) product_i π_i.
```
In particular this permits uniform upper bounds on every pair, not just the pairs in a common group.

To prove it, normalize a fractional coloring to a distribution on independent sets with every vertex included with probability at least 1/C (include an empty-set weight if needed). Independently thin any overrepresented vertex to make its inclusion probability exactly 1/C; a subset is still independent. Conditional on the chosen vertices, hit trial i there independently with probability Cπ_i. The joint event requires every involved vertex to be chosen, which has probability at most 1/C, and the conditionally independent trial probabilities supply the remaining product. The coloring-distribution correspondence is standard; see [Alon–Moran–Scheffler–Yehudayoff](https://web.math.princeton.edu/~nalon/PDFS/privategt2.pdf#page=8).

There is also an exact converse in the simplified per-group *raw second-moment* model. If each nonnegative group count X_g has positive mean, no adjacent groups are occupied, and E X_g² ≤ C(E X_g)² for each g, then C≥χ_f: Cauchy gives occupancy ≥1/C at every vertex. Conversely, given the independent-set distribution with exact marginals 1/C, set X_g=C E X_g on its occupied outcome and zero otherwise. The converse concerns real-valued counts; for integer form counts the next calculation retains the diagonal and capacity.

Combining the model with the periodic phase construction in grouped-sieve-geometry.md gives χ_f≤1+U/ell<1+e for that affine geometry. Thus a uniform pair constant of 4, even when supplied for all distinct forms, is consistent with no edge hit in this abstract model. This is an obstruction to a proof from those moments *alone*. Geometry-specific nonuniform bounds, pair lower bounds, or further number-theoretic constraints on prime patterns could escape it.

## Circular model: exact finite-capacity optimum

Take G cyclic groups, edges at cyclic distances at least d, with G≥3d−2 and d≥2. The independent number is d. Each group has K≥2 forms, each form has the same marginal T/(GK), and 0<T≤dK. Set t=T/d, m=floor(t), θ=t−m, and
```
h(t)=m(m−1)+2mθ = t²−t+θ(1−θ).
C_in = (K/(K−1)) × (Gd/T²) h(T/d).
C_cross = G(d−1)/d².
```
Here h is the convex piecewise-linear interpolation of j(j−1) on nonnegative integers. Any model never hitting an edge must have some same-group ordered pair with joint probability at least C_in times the square of the individual marginal. On each outcome, there are at most d active groups. Pad their counts with zeros to d slots. Jensen applied to h gives sum_g X_g(X_g−1)≥d h(sum_g X_g/d). Jensen again across outcomes gives expectation ≥d h(T/d). Divide by G K(K−1) ordered pairs and then by the squared common marginal to obtain the claim.

This bound is attained: choose a uniformly random cyclic block of d consecutive groups and, independently in each selected group, choose m or m+1 with probabilities 1−θ and θ, then choose a uniform subset of that size of the K forms. This reproduces the marginals and exactly attains C_in for within-group pairs. For two different groups, no pair on an edge hits, and any other pair has normalized joint probability at most C_cross: at most d−1 of the G cyclic blocks contain both groups. Thus, whenever T≥d² within the permitted range, C_in≥C_cross and C_in is the exact minimax normalized upper bound **even when all pairs are measured**. Indeed h(t)≥t²−t gives C_in≥G/d−G/T≥G/d−G/d². No optimality for all pairs is asserted when T<d².

In the large-K limit the exact threshold is G/d−G/T+dGθ(1−θ)/T². The last term is at most dG/(4T²); the old diagonal inequality differs by only this rounding term at the aggregate level. This explains why higher precision in the within-group second moment alone does not qualitatively change the threshold. It does not imply a lower bound on actual prime correlations.

## Exact finite checks

The included script exhaustively verified the independent-set bound for the circular examples (G,d)=(7,3),(11,3),(15,4) and used integer dynamic programming to check the minimum allocation identity at all 86 integer totals in those small instances. It verified the block-intersection bound explicitly for G=26,d=7 and G=145,d=39 as well. The small examples test the algebra; they are not claims that all those G/d arise from the affine geometry of #287.

The live forum again failed direct retrieval. This checkpoint identifies an arithmetic input the grouped route still needs, rather than treating all-pair bookkeeping as a way to close the finite gap in Peng's reduction.
