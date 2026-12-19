# Exact BEC with a balanced sparse-interface source and no moderate population

**Status.** Written structured theorem; direct self-audit only. No independent mathematical review, Lean verification, priority claim, or unrestricted BEC resolution.

Fix $`C\ge0`$. There is a fixed $`\varepsilon>0`$ such that for all sufficiently large $`A,B`$, the following holds. Let $`H,F`$ have the same order $`n\in\{AB-1,AB\}`$ and maximum degrees at most $`A-1,B-1`$, respectively. Suppose $`H`$ admits a partition into exactly $`B`$ parts, each of size at most $`A`$, and every vertex has at most $`\varepsilon A`$ neighbors outside its part. Suppose every open neighborhood in $`F`$ misses at most $`CB`$ unordered pairs. Then $`H,F`$ pack. There is no cap-ratio, minimum-degree, or moderate-population hypothesis. There is also no restriction on the number of recognized pieces in $`F`$.

The source partition has all orders $`A`$ except for one order $`A-1`$ when $`n=AB-1`$. The sparse-interface condition is necessary for the proof below, not claimed necessary for packing. When the source has no interpart edges, equitable $`B`$-coloring of $`F`$ by Hajnal–Szemerédi already gives the result with no neighborhood restriction.

## Recognize the target and place the pins

Use the original-pivot partition underlying [the cap-ratio-free moderate theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7ed67f8ef07f20f2c827d39a9d7a01fefca3480c/results/bec-matched-triangle-factors/HALF-CAP-UNBALANCED-MODERATE.md), with the core threshold fixed (for example, use the proof with $`\tau=1/2`$). Its partition and forward-cut estimates do not assume that moderate vertices exist. The stopping parameter is $`\mu`$, and the satellite fraction is $`\lambda`$. All extracted parts have size between $`\mu B/2`$ and $`B+u`$ with fixed $`u`$, every extracted vertex has at most $`b=O(1)`$ neighbors in later pieces, and every vertex has at most $`\lambda B+b'`$ neighbors in earlier extracted pieces for a constant $`b'`$. The total forward cut of each original extracted piece of size $`s_j`$ is at most $`L_0s_j`$. Divide the residual, whose internal degrees are at most $`\mu B`$, into parts of size $`\lfloor B/2\rfloor`$ and at most one smaller part. Call the terminal part special if it is nonempty and has size below $`B/8`$. Every ordinary residual pool has size at least $`B/8`$. We **do not** absorb the special part or use inverse-size counting.

For every oversized ordinary piece of order $`B+t_j`$, take $`t_j`$ disjoint complement pairs as in the cap-ratio-free theorem; let $`U`$ be their total. Also make each of the $`h`$ special labels into a singleton pin object, with $`h=0`$ if no special part exists. Order the objects with the special labels first, and divide into batches of $`B`$ objects plus at most one short batch. Inject each batch into the $`B`$ source rows. The special labels are in the same batch and hence occupy different rows.

The batch-injection local lemma in the linked proof still guarantees the three stated conditions for the **pair objects alone**, with the following changes and no new increase in its constants' dependence on the caps.
- Add a two-object conflict whenever a pair has an endpoint adjacent to a special label. A pair object meets at most $`2b`$ special objects, by the forward degree bound. A special object meets at most $`\lambda B+b'`$ pair objects, since they are extracted. Distinct special objects need no such events: they cannot share a row. Consequently the added weight at a fixed object is $`O(\lambda)+o(1)`$ (and $`o(1)`$ for pair objects). By symmetry the range-coordinate weight is bounded as before, including in a batch with both types of objects. The other forbidden subsets, probabilities, dyadic partition, and incidence thresholds concern only pair objects, so their estimates are unchanged with $`R_0=B`$.
- The at-most-one singleton pin in a row contributes at most $`\lambda B+b'`$ edge incidences into an extracted ordinary part and $`\mu B`$ into an ordinary residual part. Divide by the receiving part's size; these costs are at most $`O(\lambda/\mu+\mu)+o(1)`$. For the pin multiplicity at a fixed label in one row it adds at most one, so the bound $`2t+b`$ for pair pins becomes $`2t+b+1`$. All pins in a row are mutually nonadjacent, including the endpoints of each pair. No tiny free pool is needed for the special part.

The total pin-object loads $`g_i`$ of all rows differ by at most one, regardless of the successful injections. If there is a short source row, permute row names after the pin argument so it has a minimum $`g_i`$. This does not affect any pin property. The source rows all have order at least $`A-1`$, so none requires pinned source labels.

## Complete the grid for every ordinary part count

Let $`Q`$ be the number of ordinary target parts, and start with one position in every ordinary cell. Add a position where a pair is booked, and make a singleton cell in the special column exactly at the rows assigned special labels. This special column undergoes no deletions. Let $`m_i`$ be source row orders.

To restore the margins, delete $`r_i=Q+g_i-m_i`$ ordinary positions from row $`i`$. The required deletions in ordinary column $`j`$ are $`d_j=(B-s_j)_+`$, where $`s_j`$ is its target size. This is zero in every column with a double. The total row demand is equal to total column demand:

~~~math
D=\sum_j d_j=BQ+U+h-n=\sum_i r_i.
~~~

The $`r_i`$ differ by at most one, since the one possible $`+1`$ adjustment for a short row is at a minimum load. This uses placement of the short row at a minimum, not a second random balancing experiment. Since $`D\ge0`$, every integer $`r_i`$ is nonnegative, even when $`Q`$ is below $`A`$.

All deletion columns of positive demand are fully available to every row. For $`1\le k\le B`$, if $`D=aB+v`$, $`0\le v<B`$, the demand of the $`k`$ heaviest rows is $`ak+\min(k,v)`$. The column capacity facing any $`k`$ rows is $`\sum_j\min(k,d_j)`$, which is at least $`ak+\min(k,v)`$. Indeed, among vectors with this sum and coordinates in $`[0,B]`$, concavity of $`x\mapsto\min(k,x)`$ lets us transfer mass between any two nonboundary coordinates until one reaches a boundary, without increasing the sum. An extremal vector has $`a`$ coordinates equal to B and one equal to $`v`$ if $`v>0`$. This verifies the ordinary bipartite degree-sequence cuts. Integral flow deletes only singles and realizes all row and column orders. This argument also works when $`U=0`$, $`h=0`$, or $`D=0`$; no separate positive surplus or cap comparison is hidden in the cuts.

## Fill the grid

Pin the booked pairs and the special labels. Independently permute free labels in each ordinary target part and all source rows. Use the canonical-injection conflict estimates in the linked cap-ratio-free proof and the [weighted packing audit](https://github.com/1337isnot1337/solved-conjectures/blob/caa9d7b43d7717d48bffa07f3bdd24237e1c261d/research/bec-half-cap-with-subcap-target-population.md#weighted-packing). Specifically: every row is source-free; its weighted exterior exposure is at most $`\varepsilon A/(A-1)`$. The regular target free pools have size $`s_j-O(1)`$, or their full size for residual parts. Into the free pools the target exterior weight is $`O(\lambda/\mu+\mu)+o(1)`$ uniformly, including from special pins. A free target label's exterior degree divided by its own pool is bounded on the same scale. In an ordinary target part, the unary charge at a position is bounded by the incoming normalized pair load plus the incoming singleton-pin bound above. A special position has no free target assignments. For both-exterior collisions with another pinned target endpoint, use the bound $`2t+b+1`$ on the number of its eligible neighbors in each row, and sum over source exterior neighbors with inverse source pool sizes. The same reasoning applies with two pinned target endpoints: fixing one endpoint's position leaves only its neighboring pins in the opposite row to count. For the case of two free target endpoints the original exterior weights apply. Same-row pins are independent, and a double contains a target nonedge, covering the internal cases exactly as in the linked audit. Thus the local-lemma coordinate charges can be made uniformly small. Choose the target tolerances first, then $`\varepsilon`$ after fixing $`t,b`$, and finally the lower cap thresholds. The complement-pair and weighted-conflict arguments do not need equal-sized source rows; all use the uniform lower bound $`A-1`$.

## Scope and direct audit

The new step is a balanced-deletion criterion, including the small terminal pool: when there are exactly $`B`$ capped source rows, all oversized target columns demand zero deletions. The cut calculation no longer needs part-count surplus, permitting F to have all degrees near cap, widely spread, or both. This does not cover an arbitrary source; source recognition may yield more than $`B`$ parts, in which case oversized columns generally demand deletions and can block this argument. The exact $`AB-1`$ short-row correction and the single-batch placement of the special pins are necessary pieces of the proof as written.

Attribution: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin for the conjecture; [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) for the injection lemma. [Kim–Liu v1, §§1 and 14.3](https://arxiv.org/html/2612.10346v1) prove the asymptotic theorem and the exact bounded-smaller-degree regime, and distinguish the growing-degree exact problem. The prior-art check did not establish priority. The full conjecture remains open here.

## Extension: a bounded multiple of B balanced source rows

The theorem holds with the following relaxed source and order conditions. Fix $`L\ge1`$; assume $`n\ge AB-1`$ and the supplied source partition has $`P\le LB`$ rows whose sizes differ by at most one and are all at most $`A`$. Keep the same target neighborhood assumption and source exterior hypothesis, with $`\varepsilon`$ now allowed to depend on $`L`$. There is still no target part-count or degree-population requirement. In particular $`P=B+p`$ for $`p\ge0`$, $`n\le LAB`$, and every source row has size at least $`A/(2L)`$ for sufficiently large caps.

Use the same target extraction and pin assignments, but with batches of $`P`$ and injections into all $`P`$ source rows. The one batch of special labels fits since its size is below $`B/8`$. The local-lemma estimates still apply with $`R_0=P\ge B`$. Row pin-object counts $`g_i`$ differ by at most one and are bounded by $`S=\lceil(U+h)/P\rceil=O(1+A/B)=o(A)`$. Relabel the rows to put $`g_i`$ and source orders $`m_i`$ in the same nondecreasing order. The two sets of large values are nested, so $`g_i-m_i`$ differ by at most one.

As before start with one position in every ordinary cell, add a position for every pair, and insert the special column only at its assigned rows. With $`D_0=\sum_j(B-s_j)_+`$ over the ordinary part orders, row demand is $`r_i=Q+g_i-m_i`$ and ordinary column demand is $`d_j=p+(B-s_j)_+`$. The total is

~~~math
D=\sum_i r_i=\sum_j d_j=pQ+D_0=PQ+U+h-n.
~~~

The integer row demands differ by at most one and have nonnegative total, so each is nonnegative. Since $`m_i\ge A/(2L)`$ and $`S=o(A)`$, they are at most Q. Only columns of demand p can forbid cells, and at most u cells each; the cut-capacity loss is at most kS for any k selected rows.

1. If $`k\ge p+u`$, each positive-size-error column still offers p deletions to the cut, so forbidding doubles has no effect. The concavity proof above, now with P in place of B, applies to the balanced row demands and arbitrary column demands in $`[0,P]`$. The same proof covers **all** k if p is zero.
2. If $`1\le k\le p`$, the unrestricted capacity is $`kQ`$, hence at least $`kQ-kS`$ after exclusions. The demand is at most $`k(Q+S-A/(2L))`$, which fits because $`2S=o(A)`$.
3. If $`p<k<p+u`$ and $`p\ge1`$, put $`q=k-p`$. The unrestricted capacity is at least $`pQ+qD_0/B`$, since the underfills are at most B. The demand is at most $`kD/P+k`$ by balance. Before rounding and exclusions the difference is

~~~math
pQ+\frac{qD_0}{B}-\frac{k(pQ+D_0)}{P}
=\frac{p(P-k)(BQ-D_0)}{BP}
=\frac{p(P-k)(n-U-h)}{BP}.
~~~

Here $`P-k=B-q\ge B-u`$, $`P\le LB`$, and $`n-U-h\ge AB/2`$ for sufficiently large caps. The margin is at least $`pA/(4L)`$, while the possible loss $`k(S+1)`$ for rounding and exclusions is $`o(pA)`$ because $`k\le(1+u)p`$. This verifies the final range.

Integral flow restores both margins. The random filling changes only in the source exposure bound, now at most $`2L\varepsilon`$, so reduce $`\varepsilon`$ after fixing $`L`$ and the target parameters. The result still requires balanced source parts with a sparse interface; it does not prove unrestricted BEC. The new cut identity was checked symbolically and the local lemma uses the same coordinate charges; there is no independent review.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/fdd83ab0a76e4f47e28e999cb764274795a048ed/research/bec-balanced-source-rows-no-moderate-population.md). [Audit](AUDIT.md#balanced-source-rows).
