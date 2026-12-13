# Bollobás–Eldridge–Catlin: joint routing for arbitrary linear deviation profiles

**Status:** Proved exact-product packing for the two-sided partition class below. No assumption on sign pattern, neutral parts, total surplus, cap ratio, or complement matching capacity beyond the mandatory pairs. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let $`A,B\ge32`$ be the degree caps plus one. Both graphs have order AB−1. Source H has B parts of sizes $`A+x_i`$, and target F has A parts of sizes $`B+y_j`$. Assume

~~~math
|x_i|\le A/32,\qquad |y_j|\le B/32.
~~~

Write $`U_H=\sum_i(x_i)_+`$, $`U_F=\sum_j(y_j)_+`$, and

~~~math
K_H=\max(1,\lceil2U_H/(A-1)\rceil),\qquad
K_F=\max(1,\lceil2U_F/(B-1)\rceil),\qquad K=\max(K_H,K_F).
~~~

The graphs pack if exterior maximum degrees satisfy $`e_H\le\delta A/K`$ and $`e_F\le\delta B/K`$ for sufficiently small absolute positive δ. Alternatively one can use the stronger [bounded per-part exposure test](https://github.com/1337isnot1337/solved-conjectures/blob/bc5562381acd9742039da7af82f68e32a415451b/research/bec-linear-exterior-forced-carriers.md): if exterior neighbors in any one other part number at most $`\ell_H,\ell_F`$, the same conclusion holds when

~~~math
\max\left\{\frac{e_H}{A},\frac{e_F}{B},
\frac{\ell_H e_F}{A},\frac{\ell_F e_H}{B},
\frac{K_H\ell_H}{A},\frac{K_F\ell_F}{B}\right\}\le\delta.
~~~

With equal or comparable growing caps and fixed per-part bounds, this allows arbitrary profiles with both positive and negative deviations up to a fixed small linear fraction of their cap, and exterior degrees up to another fixed small linear fraction. The fraction may depend on the per-part bounds and on the cap-comparability constant.

## Assign each pair and its deficit together

Start with one position per cell. Because both deviation sums equal −1, choose a negative source row i* and a negative target column j*, delete their intersection, and diminish each corresponding deficit by one. This makes the adjusted deficit totals exactly $`U_H,U_F`$. Never use j* as an H carrier or i* as an F carrier. The common deletion then cannot be touched by any later operation.

In every positive source part choose its mandatory number d of disjoint nonedges. The internal complement has minimum degree at least d, so these pairs exist by the short augmenting-path argument of the [two-sided forced-carrier theorem](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md). Do the same for the target. On the H side biject its pair objects to one token per unit of adjusted deficit, labeled by the negative source row that needs it. For each object and its token, choose **one** carrier column. Add a slot in the object's positive row there, and delete a slot in the token's negative row there. The two row signs differ, and add/delete balance holds per column automatically.

Choose these carrier columns greedily among the A−1 allowed ones, with at most $`K_H`$ objects per column. Forbid carriers already full, those with an earlier object from the same positive row, those with an H edge between earlier pinned endpoints and the incoming endpoints, and those already serving a token from the incoming negative row. The full colors number less than (A−1)/2. The other forbidden colors number at most $`A/16+2e_H`$: the source and deficit rows each have demand at most A/32, and conflicts between objects in different rows use exterior H edges incident to the two incoming endpoints. The sum is less than A−1 for sufficiently small δ. Thus each H row gets exactly its desired changes, no H cell is edited twice, and all H pins within a target carrier are independent.

Transpose the same paired allocation for the F side, using the B−1 allowed carrier rows. In addition, forbid a row whose intended F addition would land on an existing H addition, or whose intended F deletion would land on an existing H deletion. These extra forbidden rows number at most $`2K_H`$: H has at most $`K_H`$ additions in the requested addition column and at most $`K_H`$ deletions in the requested deletion column. Since $`U_H\le BA/32`$ and $`A,B\ge32`$,

~~~math
2K_H\le2+\frac{BA}{8(A-1)}\le B/4.
~~~

The unavailable colors are therefore fewer than $`(B-1)/2+B/16+2e_F+B/4<B-1`$ for small δ. The F edits balance per row and give the desired changes in each column.

## Cancel opposite edits and pack

All cells edited by both operations have opposite signs, since the F selection explicitly forbids same-sign overlaps. Cancel both changes there. A cancellation returns that cell to one ordinary position and releases the pair assigned to the canceled addition, on whichever side added it. This does not change any row or column sum. No surviving cell has more than two positions. Each surviving double has its designated nonedge and no position pins both sides. The pins in each opposite part are still independent: canceled pairs only remove vertices from the carrier sets.

The free pools have at least half the nominal part orders, since in a positive part of order A+d at most 2d labels are pinned, and negative parts lose no labels to pins. The carrier loads used in the two conflict audits remain at most $`K_H,K_F`$. Apply the [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) for the first exterior hypothesis, or the pinned-endpoint-first calculation in the [bounded exposure proof](https://github.com/1337isnot1337/solved-conjectures/blob/bc5562381acd9742039da7af82f68e32a415451b/research/bec-linear-exterior-forced-carriers.md) for the second. These arguments depend on the final pin conditions, not on a choice of routing rectangles or a separate deficit flow. This proves packing.

The joint allocation links every oriented addition to its balancing deletion before choosing the carrier. It extends the [opposite-sign corridor construction](https://github.com/1337isnot1337/solved-conjectures/blob/8f9e1652f909a236e789f082e0f9ea3e1bc0efe3/research/bec-opposite-sign-carriers.md), in which admissible overlaps were guaranteed by prescribed sign classes. The cap-relative partition and exterior conditions still have no proof for arbitrary pairs of graphs.

**Attribution.** The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The permutation local lemma is due to [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the unrestricted asymptotic and bounded-cap exact cases. The checked sources do not establish priority for this argument or verify an unrestricted resolution.
