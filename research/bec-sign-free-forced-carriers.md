# Bollobás–Eldridge–Catlin: sign-free two-sided forced-pair packing

**Status:** Proved exact-product packing for the partition class below without neutral-part, cap-ratio or extra complement matching assumptions. Exterior allowances are load-sensitive. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted BEC resolution.

Let A and B be the degree caps plus one, and let both graphs have order AB−1. The source H has B parts of sizes $`A+x_i`$, and target F has A parts of sizes $`B+y_j`$. Assume $`|x_i|,|y_j|\le D`$ for some positive integer D and

~~~math
L=\min(A,B)\ge32(D+1)^2.
~~~

Put $`U_H=\sum_i(x_i)_+`$, $`U_F=\sum_j(y_j)_+`$, and

~~~math
K=\max\{1,\lceil4U_H/A\rceil,\lceil4U_F/B\rceil\}.
~~~

If exterior maximum degrees are at most $`cA/K`$ in H and $`cB/K`$ in F for sufficiently small absolute positive c, then the graphs pack. The local complement in a positive part is used for exactly its mandatory number of pairs, not for a larger reservoir. The theorem allows every part to be nonneutral and the degree caps to have arbitrary ratio.

## Large-surplus route without neutral parts

Let $`R=U_H+U_F+1`$. In each positive part choose the mandatory disjoint nonedges using the complement minimum-degree argument in the [two-sided neutral theorem](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md).

Set $`k_H=\max(1,\lceil2U_H/A\rceil)`$ and $`k_F=\max(1,\lceil2U_F/B\rceil)`$. First assign the H pairs to A carrier columns by greedy coloring. Avoid saturated carriers (load $`k_H`$), any carrier containing a pair in the same source row, and carriers with pins adjacent in H to an endpoint of the incoming pair. At most A/2 carriers are saturated, and the same-row and exterior conflicts forbid at most $`D-1+2cA/K`$ more. Because $`D\le A/16`$, a carrier is available. Double and pin these cells.

Second, assign the F pairs to B carrier rows with load at most $`k_F`$, forbidding same-part or adjacent pairs as before. Also forbid rows that would place the F-oriented double in a cell already occupied by an H-oriented double. For a fixed F pair its forbidden extra rows are at most $`k_H`$, the number of previously booked cells in its column. Since $`U_H\le BD`$ and $`D\le A/16`$, one has $`k_H\le B/8+1\le3B/16`$. Thus the total number of unavailable rows is at most $`B/2+D-1+2cB/K+3B/16<B`$ for small c, using $`D\le B/16`$. Each column's H pins are independent in H, and each row's F pins are independent in F. No cell receives both orientations.

For a row, set its deletion demand to $`x_i^-`$ plus the number of F pairs arriving there. For a column, use $`y_j^-`$ plus the number of H pairs arriving there. Both sums are R. The maximum deletion demands are at most $`X=D+k_F`$ on rows and $`Y=D+k_H`$ on columns. The union of forbidden double cells has those same degree bounds. The [forbidden-cell cut lemma](https://github.com/1337isnot1337/solved-conjectures/blob/b6a9e264aba3b8dd0e8f7e22c9bf24d14eb352f4/research/bec-mixed-grids-without-neutral-parts.md) realizes the deletion graph whenever $`R\ge4XY`$.

For that inequality, put $`q=U_F/B`$ and $`t=U_H/A`$. Then $`q+t\le(R-1)/L`$, and $`qt\le D(R-1)/L`$, using $`U_F\le AD`$. Since $`k_F\le1+2q`$ and $`k_H\le1+2t`$,

~~~math
4XY\le4(D+1)^2+(24D+8)(R-1)/L.
~~~

If $`R\ge8(D+1)^2`$ the first term is at most R/2. The second is at most (R−1)/2 since $`L\ge32(D+1)^2\ge48D+16`$. Thus all needed cuts hold. The signed position counts follow directly from the deletion demands. No position pins both sides. Each carrier's pins are independent in its graph and number at most 2K. The two-sided conflict audit from the neutral theorem depends only on these pin conditions, the lower free-pool sizes, and the exterior cap divided by K, not on which rectangles produced the arrangement. It applies here.

## Small-surplus route

If $`R<8(D+1)^2`$, then in each graph the number of nonneutral parts is at most the sum of absolute deviations $`2U+1\le2R-1<16(D+1)^2`$. Each graph therefore has at least half its parts neutral, and the neutral counts are at least 8 and at least 4D. The load ceilings formed with neutral counts in the [two-sided neutral theorem](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) are at most K. Its exterior hypotheses follow by taking c at most half of its absolute constant. This proves the remaining case.

For bounded K the exterior tolerance is a fixed fraction of the respective caps; when K grows, the theorem has a $`1/K`$ loss. The square-root deviation scale is a structural assumption. It does not follow from the degree-product condition for arbitrary graphs.

**Attribution.** The packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The proof uses integral bipartite flow and the lopsided dependencies for canonical injections of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the unrestricted asymptotic threshold and a bounded-cap exact regime. A limited primary-source check did not establish priority.
