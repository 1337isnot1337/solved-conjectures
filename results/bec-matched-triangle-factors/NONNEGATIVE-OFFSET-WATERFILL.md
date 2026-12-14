# Exact BEC for two nonnegative part-count offsets

**Status.** Written exact packing result for a structured two-sided class. Direct self-audit only; no independent mathematical review, Lean verification, priority claim, or unrestricted resolution.

Fix positive constants $`c,J`$ and fixed bounds $`u,w,E`$. Let $`A,B`$ be sufficiently large and comparable within factor $`J`$. Let $`H,F`$ have order $`AB-1`$ and maximum degrees at most $`A-1,B-1`$. Suppose the source has $`P=B+p`$ parts of sizes $`m_i\in[cA,A+w]`$, the target has $`Q=A+q`$ parts of sizes $`n_j\in[cB,B+u]`$, and all vertices have at most $`E`$ exterior neighbors. If $`p,q\ge0`$, then the graphs pack. In contrast to the [bounded-error result](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/BOUNDED-ERROR-ALL-COUNTS.md), an individual underfill can here be a fixed fraction of its cap, not only a bounded additive amount. No neutral-part count, average deficit bound, or part-size balance is assumed. The result does not cover negative offsets or tiny special pools.

The same conclusion therefore applies to the comparable-cap original-pivot class with fixed linear neighborhood-defect envelopes and a fixed positive fractional minimum degree on both sides, whenever its two extracted part counts are at least nominal. The pivot parameters may be chosen with their stopping-plus-satellite fractions below the minimum-degree fraction; no vertices then remain residual at large caps. The bounded absolute exterior degree is given by the [absolute interface calculation](https://github.com/1337isnot1337/solved-conjectures/blob/9400eb2b908795e86d5228370dc22f75c46b2af1/research/bec-two-sided-average-deficit.md#extracted-pieces-also-have-bounded-absolute-exterior-degree).

## Reduce to bounded offsets and assign target quotas

If either offset is above a sufficiently large constant, orient that graph as the source. The [no-target-carrier-supply theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ab32f5c0693063a7ab7f9b75fdad92ee05a2225b/research/bec-no-carrier-supply.md) applies directly to these supplied partitions: its target pivot is used only for the ordinary order envelope, the bounded directional allowances and incidence estimates, and a possible special pool; the supplied bounded exterior degree gives all those interface estimates (with no special pool). Its required surplus $`K(1+B/A)`$ is bounded by a fixed constant under cap comparability. Thus it remains to consider $`p,q=O(1)`$. All fixed constants below may depend on that bound.

Write $`w_i=(m_i-A)_+`$, $`x_i=(A-m_i)_+`$, $`u_j=(n_j-B)_+`$, and $`v_j=(B-n_j)_+`$. Let $`W=\sum_i w_i`$ and $`V=\sum_j u_j`$. Choose $`w_i`$ source pairs and $`u_j`$ target pairs using the [minimum-complement-degree matching argument](https://github.com/1337isnot1337/solved-conjectures/blob/f52e727c57ef280aad19fb710d14456380355463/research/bec-prescribed-pin-quotas.md#prescribe-the-row-loads). We have
```math
\sum_i x_i=Ap+W+1,\qquad D_0:=\sum_j v_j=Bq+V+1 .
```
Write $`D_0=aB+v`$, $`0\le v<B`$. Use the clipped-source quota rule of the [capped-carrier proof](https://github.com/1337isnot1337/solved-conjectures/blob/cf5f831ca4acce87f33004836a25e91956314c59/research/bec-capped-carrier-overflow.md#layout-and-asymmetric-quotas): give floor $`a`$ to the $`B-v`$ largest clipped source rows and floor $`a+1`$ to the others. Their row deletion demands will be $`r_i=q+x_i+g_i`$, where $`g_i`$ is the target-object load. That rule showed the minimum target quotas sum to at most $`V`$: use $`D_0=Bq+V+1`$, source clipped cap $`A`$, and clipped total at most $`n`$.

Fix a large constant $`X`$ and call row $`i`$ active if $`x_i\le X`$. Choose $`X`$ larger than the bounded $`a+1-q`$, so that every nonactive row has zero minimum quota, and also large enough that at least $`3P/4`$ rows are active, using $`\sum x_i=O(A)`$ and comparability. Choose all $`g_i`$ on active rows, allow a fixed upper load $`G`$ there, and meet the exact sum $`V`$. More explicitly take $`G`$ to be the larger of the largest lower quota and $`\lceil V/\#\{\text{active rows}\}\rceil`$. If $`V<B/2`$ this is at most one, because $`a-q=\lfloor(V+1)/B\rfloor=0`$ at large caps. Otherwise $`G=O(1)`$ and the unequal-bin slot lemma has effective number of bins $`\Omega(B)`$. Only same-part or adjacent-pair conflicts need to be forbidden on that side, each with bounded degree. Thus target pins can be placed first, independently within each carrier row, with no target pairs in nonactive rows.

## Place source pairs by least current deficit load

Let $`d`$ be a large constant chosen below. Admit as source carriers only the ordinary columns with $`v_j\le d`$, whether underfilled, exact or overfilled. Write $`h_j`$ for the number of source pairs already placed in column $`j`$. For each incoming source object select a legal carrier minimizing $`v_j+h_j`$, breaking ties arbitrarily. A column is illegal for this object if it contains a source object from its row, contains a source pair adjacent to it in $`H`$, or contains a target double in the requested row. There are only a fixed number $`F_0`$ of these columns, by $`w,E,G`$. There is no full-carrier exclusion.

We obtain a universal upper bound $`T`$ on $`h_j`$ independent of the choice of large $`d`$. Indeed $`D_0=O(B)=O(Q)`$, so choose a fixed $`d_*`$ such that at least half of all columns have $`v_j\le d_*`$. Take $`d\ge d_*`$. At any placement, at least $`Q/2-F_0`$ of those columns are legal, and their mean current $`h_j`$ is at most $`W/(Q/2-F_0)=O(1)`$. The minimum legal load $`v_j+h_j`$ is thus at most $`d_*+O(1)`$ before each placement, which bounds every final $`h_j`$ by one more. Fix $`d`$ large only after this bound $`T`$ is fixed. The number of deep excluded columns (those with $`v_j>d`$) is at most $`D_0/d=O(A/d)`$.

We will use the following direct property of the greedy rule. If some placement occurred with previous load $`v_j+h_j\ge z_0`$, then after all placements every admitted column except at most $`F_0`$ has load at least $`z_0`$: at that step every legal one already had load at least $`z_0`$, and loads never decrease. If no placement occurred at previous load at least $`z_0`$, then every marked column has final load at most $`z_0`$ and every mark increases $`\min(z_0,v_j+h_j)`$ by one. This is a statement about legal carriers at the selected step, not an assumption of independent loads.

## Deletion cuts

Begin with one slot per cell and add the two orientations' pair slots. A doubled cell is unavailable for deletion; the two orientations never share a cell. Row deletion demand is $`r_i=q+x_i+g_i`$; column deletion demand is $`p+v_j+h_j`$. Total demand is $`D=pQ+D_0+W`$. Each row demand is nonnegative and at most $`Q`$ since $`m'_i\ge cA`$ and $`G`$ is fixed.

For $`k\le p`$ selected rows the capacity is at least $`kQ-\sum_{\text{selected}}(w_i+g_i)`$ and the demand fits since $`m'_i\ge w_i+2g_i`$. For $`k\ge p+d+u+2T`$, all marked columns supply their full deletion demands despite the excluded cells; a target-only doubled column likewise supplies its full demand $`p`$. With $`z=k-p`$ the cut shortfall from $`D`$ is then only $`\sum_j(v_j-z)_+\le a(B-z)+(v-z)_+`$. Omitted row floors cover it as in the [asymmetric deletion argument](https://github.com/1337isnot1337/solved-conjectures/blob/efdb666130a9e593f4b13de092360655b8bfd2a2/research/bec-underfilled-target-prescribed-quotas.md#deletion-cuts).

Consider the remaining cuts $`p<k<p+d+u+2T`$, and set $`z=k-p`$. This is a bounded cut size after all constants are fixed. Let $`t`$ be the number of selected active rows. All forbidden cells in this cut occur in those rows (source pair rows have $`x_i=0`$, target carriers were chosen active), and each row has at most $`w+G`$ forbidden cells. The unrestricted cut capacity is
```math
pQ+\sum_j\min(z,v_j+h_j).
```

### A cut selecting many active rows

Suppose $`p\ge1`$ and $`t\ge z`$. Since $`\sum_j\min(z,v_j)\ge zD_0/B\ge zq`$, the capacity after exclusions is at least $`pQ+zq-O(k)`$. The selected active rows have $`m'_i\ge A-X`$ and the other selected rows have $`m'_i\ge cA`$. The margin is at least
```math
(t-z)A+(k-t)cA-O(k).
```
This is positive: if $`t=z`$ then $`k-t=p\ge1`$, and if $`t>z`$ the first term supplies a linear margin. All constants are independent of cap growth.

When $`p=q=0`$ and $`t=z=k`$, demand is at most $`k(X+G)`$. At least $`W/T`$ columns are marked and each yields at least one unrestricted deletion position for a nonempty cut, so capacity is at least $`W/T-k(w+G)`$. A sufficiently large fixed $`W`$ suffices. If only one side has overflow above that fixed threshold, orient that side as the source when $`p=q=0`$ (choose symmetric constants). If both overflows are bounded by the threshold, the identities for the underfill totals give bounded additive deviations on both sides and the [bounded-error packing theorem](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/BOUNDED-ERROR-ALL-COUNTS.md) applies. If just one offset is zero, orient so $`p\ge1`$.

### A cut selecting fewer active rows than the excess over the offset

Now $`t<z`$. First suppose some source placement occurred at previous load at least $`z`$. All admitted columns except at most $`F_0`$ then have final load at least $`z`$. Each deep column has score at least $`\min(z,d+1)`$. Hence the cut capacity is at least
```math
kQ - F_0 z -(u+2T)\#\{j:v_j>d\}-k(w+G).
```
Indeed $`z<d+u+2T`$, and the last term pays all forbidden cells. Pick $`d`$ large enough that $`(u+2T)D_0/d\le cA/4`$ uniformly, using $`D_0=O(A)`$ and the earlier choice of $`T`$ independent of $`d`$. All other losses here are fixed constants. The row demand is at most $`k(Q+G-cA)`$, so the cut holds for large caps.

Next suppose no source placement occurred at previous load at least $`z`$. Then every source mark contributes its full increment to the unrestricted capacity. Let $`M`$ count the columns with $`v_j>0`$. Its capacity is at least $`pQ+W+M-k(w+G)`$, whereas demand is at most
```math
k(q+G)+\sum_i x_i=Ap+W+1+k(q+G).
```
Thus this case holds if $`M`$ is above a sufficiently large fixed constant depending on the middle-cut width and other bounds.

In the remaining case $`M=O(1)`$, use threshold $`z-t>0`$ in the least-load rule. If some placement occurred at previous load at least $`z-t`$, every admitted column except at most $`F_0`$ finishes at load at least $`z-t`$. All but $`O(1)`$ columns have $`v_j=0`$ and are admitted, so $`W\ge(z-t)(Q-O(1))`$. The capacity is at least $`pQ+W-k(w+G)`$ here (the earlier assumption ensures full unrestricted increments); the selected row demand is at most $`kQ-tA-(k-t)cA+O(k)`$. Since $`pQ+(z-t)Q=kQ-tQ`$ and $`Q-A=q=O(1)`$, the difference is at least $`(k-t)cA-O(1)>0`$.

Otherwise no placement occurred at previous load at least $`z-t`$. Every marked column therefore has final $`v_j+h_j\le z-t`$. At most $`t`$ cells in it can be unavailable in the selected rows, leaving at least $`k-t=p+z-t\ge p+v_j+h_j`$ positions. All marked columns supply their entire demand, including their extras. An unmarked overfull column has deletion demand $`p`$ and likewise at least $`k-t`$ eligible cells. An unmarked underfilled column contains no double at all. Consequently the true cut shortfall is only $`\sum_j(v_j-z)_+`$, again paid by the omitted row floors. This exhausts the middle cuts.

## Filling and audit

Integral deletion flow fixes the margins. Both sides' paired pins are independent in each opposite carrier, none has a position pinned from both graphs, and the oriented nonedge eliminates internal-internal conflicts. Every free pool has size at least a fixed positive fraction of its cap, carrier loads are bounded, and both exterior degrees are bounded. The [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/TWO-SIDED-FORCED-CARRIERS.md#two-sided-pin-charge) applies directly, with normalized charges tending to zero.

The key order of choices is to fix the upper load bound $`T`$ before taking a large underfill cutoff $`d`$, preventing a circular bound on the deep columns. The active row rule does not require those rows to be neutral. In the finite middle cuts the same least-load rule is used at two different thresholds and does not assume disjoint sets of carrier columns. The result is confined to nonnegative offsets and the stated exterior and size conditions. It is not unrestricted BEC.

Attribution: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin; canonical injection events follow [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). [Kim–Liu v1](https://arxiv.org/html/2612.10346v1) proves the unrestricted asymptotic result and exact bounded-smaller-cap result. Their discussion of the [Kun announcement](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012) does not supply a verified unrestricted proof. No priority claim is made.
