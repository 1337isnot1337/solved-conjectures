# Bollobás–Eldridge–Catlin: nonnegative carriers and linear deficits

**Status:** Proved exact-product packing for a structured partition class. Complement pairs are needed only in their mandatory counts. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let A and B be the degree caps plus one. Both graphs have order AB−1. The source H has B parts of sizes $`A+x_i`$ and the target F has A parts of sizes $`B+y_j`$. This time let $`L_H`$ be the number of **nonnegative** F columns, and $`L_F`$ the number of **nonnegative** H rows. Put $`U_H=\sum_i(x_i)_+`$, $`U_F=\sum_j(y_j)_+`$, $`K_H=\max(1,\lceil2U_H/L_H\rceil)`$, $`K_F=\max(1,\lceil2U_F/L_F\rceil)`$, and $`K=\max(K_H,K_F)`$. Assume

~~~math
L_H,L_F\ge8,\qquad
\max_i|x_i|\le L_H/4,\qquad
\max_j|y_j|\le L_F/4,\qquad K_H\le L_F/8 .
~~~

If exterior maximum degrees are at most $`\delta L_H/K`$ in H and $`\delta L_F/K`$ in F for a sufficiently small absolute positive δ, they pack. One may swap H and F before applying the test.

## Route in two weak-sign palettes

Begin with one position per cell. Delete the cell at the intersection of one negative row and one negative column. This uses the unit net deficit and leaves adjusted deletion demands of totals $`U_H,U_F`$. Keep this cell separate.

In the positive H parts choose exactly the mandatory complement nonedges as in the [two-sided carrier proof](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md). Assign these objects to the nonnegative F columns by greedy coloring, with at most $`K_H`$ objects per carrier and avoiding the colors of other objects from the same row or with adjacent H endpoints. The saturation count is less than $`L_H/2`$, the same-row count at most $`L_H/4-1`$, and the exterior conflict count at most $`2\delta L_H/K`$. Double the chosen cells and pin the endpoints. Restore neutrality of the column totals for this H operation by deletions in negative rows only. If $`U_H\le L_H/2`$, then $`K_H=1`$ and deletion columns are all distinct. Otherwise $`K_H L_H/4\le U_H/2+L_H/4\le U_H`$ and the bipartite degree criterion gives the deletions: for k up to $`K_H`$ the column capacity sum is at least $`kU_H/K_H`$, and beyond it is the full total. Deletions and doubles have opposite row signs and are disjoint.

Now choose the mandatory F pairs in positive F parts. Color them into the nonnegative H rows. The same saturation, same-part and exterior-conflict counts apply with F parameters. Also avoid any rows in which an H-oriented double is already present in the current F column. These block at most $`K_H\le L_F/8`$ colors. The total unavailable count is less than $`L_F`$ for small δ. The F deletions occur in negative F columns only, to balance the row loads, with the transposed degree realization.

The H deletions have negative H rows and nonnegative F columns, whereas the F deletions have nonnegative H rows and negative F columns. They cannot overlap each other, either set of doubles, or the common deletion. The only possible interference was a double–double conflict between positive rows and columns; the second coloring excluded it. This is why two nonnegative palettes work even though their rectangles are not disjoint. Occupancies are now exact and every designated pair is pinned. Carrier pins are independent in their graph, at most 2K pins occur in any opposite part, and no individual position pins both sides. Apply the [two-sided pin conflict calculation](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md). Its exterior condition and free-pool sizes follow from the assumptions here.

## Corollary: bounded surpluses, arbitrary linear deficits

Let the caps be equal to N−1, with both partitions into N parts, and suppose every positive deviation is at most an integer $`s\ge1`$. Assume $`N\ge64(s+1)^3`$ and all negative deviations have magnitude at most $`N/[16(s+1)]`$. Then exterior maximum degrees at most $`cN/(s+1)^3`$ on both sides suffice, for sufficiently small absolute c. No abundance of neutral parts is imposed.

Indeed in a partition with M nonnegative parts the deficit total is at least N−M while the positive total is at most sM. Their difference is one, so $`M\ge(N-1)/(s+1)\ge N/[2(s+1)]`$. This lower bound gives both deviation inequalities, including $`s\le L_H/4,L_F/4`$. The total surplus on either side is at most Ns, yielding $`K_H,K_F\le4(s+1)^2`$. Since $`L_F/8\ge N/[16(s+1)]\ge4(s+1)^2`$, the carrier-interference bound holds. The exterior cap follows from the same lower bound on palette size and upper bound on load. Thus for fixed s both permitted negative deviations and exterior degrees can be linear in N, regardless of the sizes of the sign classes.

**Attribution.** The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. Classical inputs are the bipartite degree criterion and the canonical-injection local lemma of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). [Kim–Liu](https://arxiv.org/abs/2612.10346) prove the unrestricted asymptotic result and an exact bounded-cap regime. A targeted check did not establish priority or verify an unrestricted resolution. Compare the complementary [small-deficit, linear-surplus theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d30e314470a36419e2fd57268680d71985c9ae95/research/bec-linear-surplus-small-deficits.md), whose flow split addresses the other sign imbalance.
