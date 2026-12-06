# A narrower cofactor band extends the draft moment range to 3.9545

**Unreviewed partial checkpoint for Erdős #145.** The earlier uniform power-four coverage stopped at $`h=0.1625`$, giving the [candidate range](moment-transfer-409-over-104.md) $`0\le\alpha<409/104`$. At a lower moment order the difficult Case 2 cofactor band is narrower. Replaying the $`(5,3,0)`$ pole proof in that band gives the candidate range $`0\le\alpha<3.9545`$. This is not the fourth moment or the full conjecture.

## The smaller parameter band

Fix $`\beta=3.9545=7909/2000`$, $`\kappa=10^{-6}`$, and consider
```math
 0.16097 \le h \le 0.1625,\qquad
 1-4.909h-\kappa \le p \le 1.303h+\kappa =: p_\beta .
```
These are the Case 2 transition inequalities from [Chan (13)–(14)](https://arxiv.org/pdf/2310.08448) at $`\beta`$, with polynomial slack outside. The smaller $`p`$ ceiling matters: in this band the masked-support proof already gives $`(\deg A,\deg B,\deg D)\le(5,3,0)`$, even though this cap is not established here at power four.

Indeed choose the support avoiding each of $`(7,0),(4,1),(2,2),(0,3),(1,2),(6,0)`$ at $`h=0.16097,p=p_\beta`$. The [exact support checker](check_moment_39545_support.js) finds all six positive margins, the smallest exceeding $`0.00204`$. For the fixed support its normalizer slope in $`p`$ is nonnegative. The chart gain is nonincreasing in $`p`$, just as in [the earlier support proof](lower-fourth-slope-localization.md), so the worst point is on the upper boundary. Along the boundary $`t'<0.44`$, $`v/t>5`$, where $`t=p(1-2p)/v+10^{-4}`$, $`v=1-h`$. For example $`t'\le0.125/0.8375^2+1.303(1-4p_\beta(0.16097))/0.8375<0.44`$. For any minimizing set of Taylor monomials the sum of horizontal indices is at most $`A=\binom m2`$, and the sum of vertical indices at most $`A/5`$, by comparison with the pure horizontal powers. Thus the chart gain increases at slope at least $`0.36A`$; the checker verifies this exceeds $`1.303`$ times the support cost slope. The six masks give the degree caps by the same leading-monomial argument as in the original lower note. The rational graph bounds also apply: $`p>0.202`$, $`h-\mu>(1-2p)/4`$, $`h+3p<1`$, and $`8p-1-3h>0`$.

## Replay of the pole proof

Keep the same $`(5,3,0)`$ proof and raw terminal exponent, substituting $`p_\beta`$ for $`p_*`$ in all bounding exponents. The [support checker](check_moment_39545_support.js) also verifies the terminal, four-root and zero-free triple margins at the new endpoints. For at most two nearby roots, the earlier fast-root bound in $`0.1602\le h\le0.1625`$ already works even with the looser cap $`(6,3,0)`$ and gives $`s\ge0.09235`$, which is enough for the prior isolated and paired pole proofs. All their uniform bands included these $`h`$'s with $`p\le(4/3)h+\kappa`$, so their inequalities and descendant reclassification are still valid here.

For triples in the non-zero-free side use exactly [the completed $`(5,3,0)`$ pole cover](cap-530-complete.md), with the smaller $`h`$ interval and $`p_\beta`$ substituted in the base plane, stopping exponent and nearest-root threshold. There is no change to the pole conditions or integer determinant formulas. The [exact replay](check_moment_39545_pole_cover.js) visits 251 boxes, verifies all vertices of 126 leaves using BigInt, and leaves none uncovered (maximum depth 12). Thus the point bound for the narrower cofactor band holds throughout.

## Transfer

The [previous transfer](moment-transfer-409-over-104.md) applies unchanged except for the width cutoff. Below $`h=0.16097`$, the two bounds (13) and (14) overlap at order $`\beta`$ by the strict inequality $`0.16097(8\beta-13)<3`$. In the new width interval, use the cofactor band above and (13) or (14) outside it. From $`h=0.1625`$ on, the earlier power-four Case 2 comparisons, or the whole-point bound where used, are already stronger. The raw Case 1 comparison still has room at $`\beta`$ for $`h<0.1817`$ since $`0.1817(\beta-9/5)<2/5`$; above that width use the existing point or sextuple bounds. Case 3 and the dyadic and endpoint arguments are the same as before. For each $`\alpha<\beta`$, apply Chan's Lemma 1 and use an intermediate moment exponent if changing the endpoint convention.

This claims only a draft real-order range below $`\beta`$. The wider power-four transition at these widths does not yet have the required cap or pole count, and the subpower maximum-gap problem is unchanged.
