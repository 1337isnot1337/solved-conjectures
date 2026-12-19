# Bollobás–Eldridge–Catlin: opposite-sign carrier corridors

**Status:** Proved exact-product packing for the structured profiles below. The two carrier operations can overlap because their overlap cancels rather than creating a double demand. This allows deviations linear in the caps, with no neutral parts required. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Both input graphs have order AB−1, with degree caps $`A-1`$ and $`B-1`$. The source H has B parts of sizes $`A+x_i`$ and the target F has A parts of sizes $`B+y_j`$. Let $`L_H`$ be the number of negative F parts, $`L_F`$ the number of positive H parts. Assume $`L_H,L_F\ge8`$ and

~~~math
\max_i|x_i|\le L_H/4,\qquad \max_j|y_j|\le L_F/4.
~~~

Write $`U_H,U_F`$ for the positive-deviation totals and let $`K_H=\max(1,\lceil2U_H/L_H\rceil)`$, $`K_F=\max(1,\lceil2U_F/L_F\rceil)`$, $`K=\max(K_H,K_F)`$. For sufficiently small absolute positive δ, exterior maximum degrees at most $`\delta L_H/K`$ in H and $`\delta L_F/K`$ in F imply packing. The statement is symmetric after interchanging the names of the two graphs. No larger internal complement matching than the mandatory deficit is required.

## Source edits and the unit deficit

Start with one position per cell. Choose any negative H row i*. Temporarily reduce its required deficit by one. Both the adjusted H deficit and the H surplus now equal $`U_H`$. Choose the mandatory number d of complement pairs in each positive source part. They exist by the short augmenting-path argument of the [two-sided forced-carrier proof](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md), since $`d\le L_H/4\le A/4`$.

Route these H pairs to negative F columns, and add one position to each chosen cell, with H orientation. If $`U_H<L_H/2`$, use distinct negative columns. Otherwise use the bounded-load greedy coloring from the two-sided proof, now with palette size $`L_H`$: avoid a full carrier, an object from the same source row, and any object joined to the incoming pair by an exterior H edge. Fewer than $`L_H/2`$ colors are full, and at most $`L_H/4-1+2\delta L_H/K`$ others are forbidden. The chosen objects in a column are independent in H.

Balance these additions by deletions in negative H rows with the adjusted deficit degrees. With distinct carriers assign one deletion per carrier. Otherwise the column demands are at most $`K_H`$ and row demands at most $`L_H/4`$, and

~~~math
K_H L_H/4\le U_H/2+L_H/4\le U_H.
~~~

The usual bipartite flow degree criterion (or Gale–Ryser) supplies the deletions, by bounding $`\sum_j\min(k,c_j)\ge kU_H/K_H`$ for $`k\le K_H`$ and using the full total for $`k>K_H`$. These deletions cannot meet H additions because their rows have opposite signs.

The chosen negative row i* has at most $`L_H/4-1`$ deletions. Therefore some negative F column j* has not been deleted in row i*. Delete their cell now. This restores the original H row requirement and uses one unit of the original F deficit at j*. All remaining F deficits now sum to $`U_F`$.

## Target edits and cancellation

Route the F pairs to **positive H rows** using the transposed construction and palette size $`L_F`$. These additions occur at positive H rows and positive F columns. The F deletion operation uses positive H rows and negative F columns. This operation restores the needed row counts on the F side, and with the first unit deletion the final column counts are also exact. Its color constraints and degree realization use only F adjacencies and the adjusted F deficits, so they are valid independently of the H assignment.

The only places where the two sides may edit the same cell are positive H rows and negative F columns. There the H operation adds one and the F operation subtracts one. Keep one ordinary position in that cell and cancel the H double designation. No pair is required in this canceled cell: its two candidate labels are simply returned to the free pool of their H part. Neither two additions nor two deletions can overlap. The common unit deletion remains untouched by the F operations because it occurs in a negative H row.

Thus all occupancies are zero, one or two. Each surviving double receives its designated pair; pairs are disjoint inside their own part and independent inside their carrier, even after some H pairs are dropped. At most 2K pins occur in any opposite part, and no position is pinned on both sides. There are always at least $`A-|x_i|\ge A/2`$ free positions in an H part and $`B-|y_j|\ge B/2`$ in an F part; canceling a pair only increases the available pool. The [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) now applies. Its actual exterior requirement is at most $`\delta A/K`$ and $`\delta B/K`$, which the stated palette-based caps imply. None of its local-lemma calculations uses neutral routing rectangles.

For equal large caps plus one N, take half the parts positive and half negative up to rounding, for example the no-neutral family with deviations of order cN and balanced positive and negative magnitudes except for one unit of net deficit. With sufficiently small fixed c the corridor inequalities hold. The theorem also covers profiles with some deviations of order N and only linear total surplus, in which K stays bounded and the exterior allowance remains a fixed positive fraction.

**Sources and limits.** The special cancellation is a signed-matrix routing argument; the classical inputs are integral bipartite flow and the canonical-injection local lemma of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for unrestricted asymptotic and bounded-cap exact cases. No earlier appearance of this corridor argument or unrestricted resolution was verified in this targeted source check; no priority claim is made.
