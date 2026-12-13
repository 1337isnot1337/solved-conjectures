# Bollobás–Eldridge–Catlin: undersized grids for bounded-error pieces

**Status:** Proved exact-product packing for every bounded-error partition in this undersized-count regime, without sign-profile, common deletion capacity, or swap-margin assumptions supplied as input. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Fix constants $`w,E\ge0`$ and a comparability ratio $`J\ge1`$. Let A and B be sufficiently large comparable cap-plus-one parameters (within factor J); both graphs have order AB−1. The source H admits P parts of sizes $`A+s_i`$ and the target F admits Q parts of sizes $`B+t_j`$, where $`|s_i|,|t_j|\le w`$ and exterior degrees are at most E. Assume $`P\le B`$ and $`Q\le A`$. Then the graphs pack.

In particular, in the [bounded-error recognition setting](BOUNDED-ERROR-RECOGNITION.md), there is no need to supply the parts: the strong components have these uniform bounds. If their two counts are both on the low side, this theorem applies; if both are on the high side, the previous oversized recognition theorem applies. Opposite count offsets are not covered by that combined conclusion.

## The deficits are routed in two disjoint rectangles

Set $`p=B-P`$ and $`q=A-Q`$. These integers are O(wJ), because the order and the upper bound A+w on source part sizes give $`P\ge(AB-1)/(A+w)`$, and similarly for Q. Also P and Q are comparable and grow. If $`p=q=0`$ apply the [joint routing theorem](JOINT-ROUTING-LINEAR-PROFILES.md); its deviation and exterior tests are automatic for bounded w,E. Otherwise swap the roles if needed so $`q\ge1`$.

Start from the P-by-Q all-ones grid. A source row is below the grid if $`q+s_i<0`$; a target column is below the grid if $`p+t_j<0`$. Let $`R_H=\sum_i(q+s_i)^-`$ and $`R_F=\sum_j(p+t_j)^-`$. Each kind of deficit is bounded per piece by w. There are linearly many nondeficient rows and columns. For example, if d rows are below the grid then $`\sum_i s_i\le-d+w(P-d)`$, whereas the true sum is $`Ap-1\ge-1`$. Hence the nondeficient rows number at least $`(P-1)/(w+1)`$. The same holds in the other direction.

For each deficient H row assign its required deletions in nondeficient F columns, using consecutive blocks of a cyclic list of those columns. No row repeats a column; the extra deletion loads on nondeficient columns are at most the ceiling of $`R_H`$ divided by the palette size and hence bounded. Transpose for deficient F columns, using nondeficient H rows. The two rectangles are disjoint. The resulting deletion layer has mass $`R=R_H+R_F`$, all row/column deletion degrees are bounded, and the reduced baseline never exceeds the required part order in any row or column.

## Choose the two orientation quotas

Write $`r_i,c_j`$ for the deletion degrees just created, $`a_i=q+s_i+r_i`$ and $`b_j=p+t_j+c_j`$. Put $`D_H=\sum_i s_i^-`$ and $`D_F=\sum_j t_j^-`$. Choose integers $`0\le z_i\le s_i^+`$ of total $`pq-1+D_H+D_F-R`$. This total is nonnegative when $`p\ge1`$ because $`R_H\le D_H`$ and $`R_F\le D_F`$. If $`p=0`$ then $`\sum_i s_i=-1`$, so there is a negative s_i; since $`q\ge1`$, its nominal deficit exceeds its below-grid deficit by at least one. Thus $`D_H-R_H\ge1`$ and the total is still nonnegative. The upper capacity follows because the difference from $`\sum_i s_i^+`$ is $`pQ-D_F+R=\sum_j(b_j-t_j^+)\ge0`$.

Set H-oriented row and column quotas $`h_i=s_i^+-z_i`$ and $`h'_j=b_j-t_j^+`$. Set F-oriented row and column quotas $`f_i=a_i-s_i^++z_i`$ and $`f'_j=t_j^+`$. These are nonnegative, uniformly bounded, and restore the exact piece orders when used for doubles. Their totals are $`M_H=pQ-D_F+R`$ and $`M_F=Bq-1+D_F`$. The first follows from the construction of z, and the second from the target cap identity. The nominal positive pieces provide their chosen pairs by the same minimum-complement-degree argument as before.

## Place the doubles and pack

Use the [prescribed-size swap lemma](UNDERSIZED-CAPACITATED-PAIRS.md), including the deletion-layer exclusions described in the [common grid capacity theorem](MIXED-AXIS-GRID-CAPACITY.md). All demands, conflict degrees, forbidden colors per object and objects forbidden at a color are bounded in terms of w,E,J. Thus each swap margin holds once its orientation total exceeds a sufficiently large fixed constant. This always applies to F, since $`q\ge1`$ implies $`M_F\ge B-1`$. When $`p\ge1`$ it applies to H as well: $`\sum_j t_j=Bq-1`$ and bounded piece deviations imply linearly many positive target pieces, and each such column has H quota at least p.

It remains to handle $`p=0`$ and bounded $`M_H`$. Here $`R_F=D_F`$, so $`M_H=R_H`$. The H column quotas are exactly the loads of the cyclic deletions from deficient H rows into nondeficient F columns. If $`R_H=0`$ no H objects are needed. Otherwise these occupied columns are all distinct for large Q, because the cyclic palette grows and $`R_H`$ is bounded. No H object can meet a deleted cell in any of these columns: its row has positive s and is nondeficient, but deletions in a nondeficient column originate in deficient rows. Thus place one H object in each such column, in its own row. They are carrier-independent. Then apply the large-total F swap step, including these H doubles among its forbidden cells.

Both orientations now have independent pins inside each carrier and bounded carrier loads, and no position pins both sides. The free pools are comparable to A and B. The [two-sided injection audit](TWO-SIDED-FORCED-CARRIERS.md) applies because the exterior maximum degrees are bounded while the caps grow. This completes the packing.

**Attribution.** Original conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The lopsided injection input is due to [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for general asymptotic and exact bounded-cap results. No priority claim is made. With opposite count offsets, the simultaneous undersized argument above is not a substitute for checking the mixed-axis capacity margins.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/c5ca7a173b7c04407b010d4818eabd4b03fe0442/research/bec-bounded-error-undersized.md). [Audit](AUDIT.md#low-degree-and-bounded-error-recognition).
