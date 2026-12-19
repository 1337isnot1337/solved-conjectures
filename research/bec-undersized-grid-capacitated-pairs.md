# Bollobás–Eldridge–Catlin: undersized grids by capacitated pair coloring

**Status:** Proved exact-product packing for structured undersized grids under the stated capacity conditions. This uses only the mandatory complement matching sizes and allows unequal counts and arbitrary cap ratio. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted BEC resolution.

Let $`A,B\ge64`$ be the degree caps plus one. Both graphs have order AB−1. Source H has $`P=B-p`$ parts of size $`A+s_i`$; target F has $`Q=A-q`$ parts of size $`B+t_j`$. Assume

~~~math
1\le p\le B/32,\qquad 1\le q\le A/32,\qquad
0\le s_i\le S\le A/16,\qquad 0\le t_j\le T\le B/64,
\qquad ST\le Bq/8 .
~~~

In particular the parts may attain the nominal cap size, and their surpluses need not be comparable. If the exterior degrees are at most $`\delta A/K`$ and $`\delta B/K`$ respectively, with $`K=\max(p,3q)`$ and a sufficiently small absolute δ, then they pack.

## A prescribed-size coloring lemma

Let a conflict graph on M objects have maximum degree Δ. Each object forbids at most b colors, each color is forbidden by at most F objects, and the desired color-class sizes sum to M and are at most k. If

~~~math
(b+2\Delta+1)k+F\lt M,
~~~

then there is a proper coloring with these sizes and no forbidden assignments.

Take a size-respecting assignment minimizing the sum of forbidden assignments and monochromatic conflict edges. If u violates either requirement in color a, look for a swap with v. Exclude v in color a, colors forbidden to u, and colors containing a conflict neighbor of u: at most $`(b+\Delta+1)k`$ objects. Exclude v for which a is forbidden, at most F, and v with a neighbor in a's old class, at most $`k\Delta`$. A candidate remains. Moving u and v creates no new violation and removes at least the violation involving u. This contradicts minimality. No existence theorem for equitable list coloring is needed.

## Fill the two orientations

The total part surpluses are $`\sum_i s_i=Ap-1`$ and $`\sum_j t_j=Bq-1`$. Choose integers $`0\le z_i\le s_i`$ with sum pq−1 and $`z_i\le 1+qs_i/A`$. For example round the numbers $`(pq-1)s_i/(Ap-1)`$ up or down to achieve their integer total. Their common multiplier is at most q/A and strictly less than one, so rounding never exceeds $`s_i`$, even when $`s_i=0`$.

For H, choose $`s_i-z_i`$ internal nonedge pairs in row i and put exactly p in every target column. Their total is $`Ap-1-(pq-1)=Qp`$. The matching capacity is available since the internal complement has minimum degree at least $`s_i`$ on $`A+s_i`$ vertices; the short augmenting-path argument of the [two-sided carrier proof](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) gives a matching of size $`s_i`$. Make a conflict graph on the chosen pairs by joining objects from the same part or with adjacent H endpoints. Its maximum degree is at most $`S+2\delta A/K`$. Apply the coloring lemma with all sizes p and no forbidden colors, since $`2(S+2\delta A/K)+1<Q`$. This assigns a distinct cell to each object within a row and independent pinned endpoint sets in each H carrier column.

For F, choose $`t_j`$ nonedge pairs in each column j, and prescribe color-class size $`q+z_i`$ in row i. These sum to $`Pq+pq-1=Bq-1`$. The maximum size satisfies $`q+z_i\le q+1+qS/A\le3q`$. Conflicts have maximum degree $`T+2\delta B/K`$, defined as on the first side. An object in column j may not use a row whose cell in j already contains an H double. This forbids exactly p rows for each object. A row i is forbidden by at most $`\sum_{j:\,H\text{ chose }(i,j)}t_j\le ST`$ objects. The coloring lemma applies because

~~~math
\bigl(p+2(T+2\delta B/K)+1\bigr)(3q)+ST < Bq-1
~~~

for small δ. Indeed $`p+2T\le B/16`$, $`1\le B/64`$, and $`ST\le Bq/8`$. This places the F double cells disjointly from the H doubles, with independent pinned endpoint sets in each F carrier row.

Every other cell is occupied once. Row i has $`Q+(s_i-z_i)+(q+z_i)=A+s_i`$ positions, and column j has $`P+p+t_j=B+t_j`$. No position pins both sides. The carrier load is at most K. The unpinned pools have sizes at least A−S and B−T on their respective sides, so the weighted permutation argument for two-sided forced pins applies under the stated exterior caps.

This is distinct from the [earlier flow-based asymmetric double grids](https://github.com/1337isnot1337/solved-conjectures/blob/9549672c9c66b6835d7908049b04ff4f8c0076f1/research/bec-asymmetric-double-slot-grids.md): the prescribed quotas here are maintained by swaps despite pair-adjacency conflicts, the profiles may include zeros, and bounded values of p and q allow fixed exterior fractions when the product test holds. The hypothesis that all parts are at least their nominal cap plus one remains essential to the proof.

**Attribution.** The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The independent color classes are related to equitable coloring; see [Kierstead–Kostochka](https://doi.org/10.1017/S0963548307008619). The permutation step uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the unrestricted asymptotic and bounded-cap exact cases. A targeted source check did not establish priority or verify an unrestricted exact resolution.
