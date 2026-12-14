# Joint out-degree and total-degree profiles for digon packings

**Status:** exact characterization of obstructions to an all-digon packing, not the unrestricted Bermond–Thomassen conjecture. Direct written self-audit; no independent review, formalization, or priority claim.

Fix integers $`n\ge2k\ge2`$, $`0\le d\le n-1`$ and $`0\le\tau\le2(n-1)`$. Consider finite simple loopless digraphs on $`n`$ vertices with minimum out-degree at least $`d`$ and minimum total degree at least $`\tau`$. Opposite pairs are allowed. Let a digon be a directed cycle on two vertices.

**Exact obstruction.** Some such digraph fails to pack $`k`$ digons if and only if there are $`0\le s\le k-1`$ and $`q=n-2k+2+s`$ positive odd integers $`a_1,\ldots,a_q`$ summing to $`m=n-s`$ such that:
1. Every $`a_i\ge \tau-n-s+2`$.
2. Put $`g_i=\max(0,d-s-a_i+1)`$. Every subset $`I`$ of the parts satisfies
```math
\sum_{i\in I}a_i g_i
\le
\sum_{i\in I}a_i(m-a_i)-\sum_{\substack{i,j\in I\\i\lt j}}a_i a_j.
```
It suffices to test one concentrated profile per separator size: let the smaller parts all have the least positive odd size obeying condition 1, and place all excess in one remaining part. The cross-orientation condition then reduces to a single inequality. This gives a test with at most $`k`$ profiles.

## Saturating a Tutte barrier

If an input has no $`k`$ disjoint digons, its undirected mutual graph has a [Tutte–Berge](https://homepages.cwi.nl/~lex/files/tutteb.pdf) set $`S`$ of size $`s`$ leaving at least $`q=n-2k+2+s`$ odd components. Since $`q\le n-s`$ this bounds $`s\le k-1`$. The number of odd components has the parity of $`n-s`$, hence it differs from $`q`$ by an even number. Make $`S`$ bidirectionally universal and each remaining component a bidirected clique. Merge every even component with an odd component. If more than $`q`$ odd components remain, merge three odd components into one odd component, repeating to get exactly $`q`$. Each merger adds arcs only within the resulting component. Between distinct remaining parts at most one direction across any pair existed before; add one direction on every missing cross pair. The changes only raise both degree measures. The new mutual graph minus $`S`$ has exactly the $`q`$ odd components, so the same deficiency still forbids $`k`$ digons.

In a saturated obstruction of this form, every vertex of part $`i`$ has total degree $`2s+2(a_i-1)+(m-a_i)=n+s+a_i-2`$. Its in-part and hub outgoing arcs contribute $`s+a_i-1`$, so it needs at least $`g_i`$ oriented cross arcs out. This gives condition 1 and the cross-orientation subproblem.

## Exact cross orientation by Hall

In the complete multipartite undirected graph of cross edges, regard each vertex in part $`i`$ as making $`g_i`$ identical demands for distinct incident edges. A matching of all demands to distinct edges lets each matched edge point away from the vertex receiving it, with unmatched directions arbitrary. Conversely any feasible orientation provides such a matching. By [Hall](https://doi.org/10.1112/jlms/s1-10.37.26) one must check every group of vertices with all their demands: taking only some demand copies does not enlarge the incident set and only reduces demand.

If the vertex group has $`x_i`$ vertices of part $`i`$, the incident edge count is $`\sum_i x_i(m-a_i)-\sum_{i\lt j}x_ix_j`$, since an edge with two selected endpoints was counted twice. Subtract $`\sum_i x_i g_i`$ to get the slack. For fixed other coordinates the slack is affine in $`x_i`$, so a minimum over $`0\le x_i\le a_i`$ occurs at a corner: round one coordinate at a time to an endpoint without increasing slack. Thus it suffices to check groups consisting of entire parts, exactly condition 2. This proves necessity and sufficiency of the stated obstruction.

For a profile test, either build the incidence matching network or use the following size-indexed dynamic program. If $`T=\sum_{i\in I}a_i`$, twice the slack is
```math
2mT-T^2-\sum_{i\in I}(a_i^2+2a_i g_i).
```
At each reachable $`T`$ compute the maximum weight of a subset of parts of total size $`T`$ with part weights $`a_i^2+2a_i g_i`$ by the usual include/exclude recurrence; the number of states is at most $`m+1`$ per step. This yields an $`O(qm)`$ arithmetic test for all group inequalities once the profile is fixed.

## One active-part sum and one profile per separator size

For a fixed $`s`$, put $`\theta=d-s+1`$ and $`B=m-\theta=n-d-1`$. Call a part active if $`a_i\lt\theta`$, so its quota is positive. Zero-quota vertices need not be included in a Hall test: deleting them from a tested set leaves the demand unchanged and cannot increase its incident-edge count. For a nonempty subset of active whole parts with total $`T`$, the displayed inequality is precisely
```math
F(a_i:i\in I):=\frac{\sum_{i\lt j,\ i,j\in I}a_i a_j}{T}\le B.
```
Take $`F=0`$ for the empty list. Adding a nonnegative coordinate or increasing an existing coordinate cannot decrease $`F`$: with all other coordinates fixed, it has the form $`(xT_0+C_0)/(x+T_0)`$, where $`T_0`$ is their sum and $`C_0`$ their pair-product sum, and $`T_0^2\ge C_0`$. Thus the strongest test is the single sum over all active parts.

Let $`L`$ be the least positive odd integer at least $`\tau-n-s+2`$. If $`qL\gt m`$ there is no admissible size profile. Otherwise the concentrated profile is $`q-1`$ parts of size $`L`$ and one of size $`P=m-(q-1)L`$. The latter is odd because $`m`$ and $`q`$ have equal parity. This profile minimizes the active-part ratio among all allowed profiles, as follows.

If $`m\ge2\theta`$, every ratio is at most $`T/2\le m/2\le B`$ and every profile is feasible, including the concentrated one. Otherwise $`m\lt2\theta`$, so at most one part can be inactive. In any starting profile, transfer units in pairs from any nonlargest part above $`L`$ into a largest part. Odd sizes and all lower bounds are preserved. As long as all current parts stay active, $`T`$ is fixed and the sum of squares increases (or stays equal), so $`F=(T^2-\sum a_i^2)/(2T)`$ cannot increase. If an enlarged largest part becomes inactive, first compute the ratio hypothetically including it after the transfer, then drop it: dropping a coordinate cannot increase the ratio. From then on only the largest part is inactive, and each later transfer just decreases an active coordinate, again not increasing $`F`$. The same argument starting from an already inactive largest part skips the first stage. Continuing until all other parts have size $`L`$ gives the concentrated profile with no larger active ratio. This proves the exact reduction. Per separator size, the sum, the sum of squares and their ratio for the concentrated profile use only the two distinct sizes $`L,P`$, so only a constant number of arithmetic operations is needed.

## Scope

This extends the [out-degree-only digon profile](DIGON-DEGREE-ORDER.md) and the [minimum-total-degree threshold](TWO-DEGREE-DIGON-SHELL.md) by imposing both hypotheses together. The concentrated-profile reduction is exact for the joint floors, but the saturated obstruction may still have many longer directed cycles. The named conjecture therefore remains open in this work. Classical Tutte–Berge, Hall, and prescribed orientation methods are credited; no priority claim is made for the joint profile. Audit checked parity during mergers, the sharp degree counts after saturation, demand copies, and the corner test for cross edges.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/957d1e42bb295b55883f2a5fee2ce7cb3913179f/research/bermond-thomassen-joint-degree-digon-profile.md), blob `462a1eaf3fdf3539ba83808655798858ffabba67`.
