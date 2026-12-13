# Bollobás–Eldridge–Catlin: mixed grids without neutral parts

**Status:** Proved structured case at the exact degree product. Direct written self-audit only; no independent mathematical review, Lean, or priority claim. Unrestricted BEC remains open.

Use the notation and weighted exterior test of the [neutral-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md). Thus graphs with degree caps a and b have order AB−1, with A=a+1 and B=b+1. There are B source parts of sizes # Bollobás–Eldridge–Catlin: mixed grids without neutral parts

**Status:** Proved structured case at the exact degree product. Direct written self-audit only; no independent mathematical review, Lean, or priority claim. Unrestricted BEC remains open.

Use the notation and weighted exterior test of the [neutral-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md). Thus graphs with degree caps a and b have order AB−1, with A=a+1 and B=b+1. There are B source parts A+x_i`$ and A target parts of sizes # Bollobás–Eldridge–Catlin: mixed grids without neutral parts

**Status:** Proved structured case at the exact degree product. Direct written self-audit only; no independent mathematical review, Lean, or priority claim. Unrestricted BEC remains open.

Use the notation and weighted exterior test of the [neutral-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md). Thus graphs with degree caps a and b have order AB−1, with A=a+1 and B=b+1. There are B source parts B+y_j`$. The absolute deviations are bounded by $`D_H`$ and $`D_F`$, respectively, with $`D_H`$≤A/2 and $`D_F`$≤B/2. Write $`U_H`$ and $`U_F`$ for the sums of positive deviations. Their deficit sums are $`U_H`$+1 and $`U_F`$+1. No part has to be neutral.

Define h=ceil($`U_H`$/A), f=ceil($`U_F`$/B), X=$`D_H`$+f and Y=$`D_F`$+h. If
~~~math
U_H+U_F+1\ge 4XY,
~~~
then the weighted exterior test implies packing. For equal caps and both deviation bounds D, the simpler sufficient condition is $`U_H`$+$`U_F`$+1≥16D².

## A forbidden-cell lemma

For a desired bipartite graph of mass R, let M and N be the maximum left and right degrees, and P and Q the maximum forbidden degrees on left and right. The sufficient condition is
~~~math
R\ge M(Q+N)+N(P+M).
~~~

Indeed an integral unit-capacity bipartite flow exists exactly when every rectangle S×T has at least r(S)+c(T)−R allowed cells, where r and c are the two demand sequences. This is the cut criterion, with S the left vertices on the source side and T the right vertices on the sink side. If |T|≥P+M, the rectangle contains at least |S|M allowed cells, sufficient because c(T)≤R. If |S|≥Q+N, symmetry applies. Otherwise r(S)+c(T)≤M(Q+N)+N(P+M)≤R and there is no positive demand on the rectangle. The same argument allows zero demands or zero forbidden degrees.

## Construct the weighted grid

Use three pairwise disjoint cell sets. The H-double set has row demands $`x_i^+`$ and balanced column demands totaling $`U_H`$. Its column maximum is h. The F-double set has balanced row demands totaling $`U_F`$ and column demands $`y_j^+`$. Its row maximum is f. Here positive parts mean max with zero. Realize the smaller of the two masses first, by running cyclically over the opposite side in a fixed order and slicing consecutive blocks according to the required degrees on the unbalanced side. A block cannot repeat a cell because its length is at most the number of opposite vertices. This also fixes the balanced marginal on that side, with any remainder assigned to an initial segment of the order.

For the larger orientation, prescribe the balanced marginal using the same floor/ceiling rule, now arbitrarily assigning which entries get the extra one. Both desired degree maxima are at most X and Y, as are both forbidden degree maxima from the first placement. More precisely, for the F orientation, the forbidden maxima are $`D_H`$,h and its desired maxima are f,$`D_F`$. The lemma requires at most
~~~math
f(h+D_F)+D_F(D_H+f)\le 2XY.
~~~
For the H orientation, the roles reverse and the same bound follows. Since $`U_H`$+$`U_F`$≥4XY−1, its larger summand is at least 2XY, by integrality. The two placements are therefore disjoint.

For each row prescribe deletion degree $`x_i^-`$ plus its degree in the F-double set, where $`x_i^-`$=max(−$`x_i`$,0). For each column use $`y_j^-`$ plus its degree in the H-double set. Both totals are $`U_H`$+$`U_F`$+1. The maxima are at most X and Y. The union of both double supports has forbidden maxima at most X and Y. The forbidden-cell lemma therefore supplies disjoint deletions by the displayed hypothesis. The resulting number of slots in each row and column is its part size: e.g. the row changes by $`x_i^+`$ plus the number of F doubles, minus $`x_i^-`$ and that same number of F doubles.

Only H-positive parts supply H nonedge pairs; only F-positive parts supply F nonedge pairs. The required matching sizes remain exactly the positive deviations. The [neutral-part proof](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md) proves their existence from the degree caps and proves the weighted injection-local-lemma step, independently of how the three supports were constructed. In particular a double oriented away from its own side contributes two singleton positions on that side. Neither a deviation-zero part nor a prescribed routing certificate is used.

## Check of scope

For an odd growing equal cap-plus-one A=B, take on both sides (A−1)/2 parts of deviation d, the same number of deviation −d, and one part of deviation −1. Choose an integer 1≤d≤A/32. There are no neutral parts. Here $`U_H`$+$`U_F`$=(A−1)d, whereas 16d²≤Ad/2, so the simpler criterion holds. The singleton pools have size at least A−d and pair pools have size d, making exterior maximum degree at most δd a sufficient condition. The cap can be attained by taking an (A−1)-regular circulant on an overfull part, since A−1 is even and smaller than its order. This is an infinite structural class, with no search over numerical conjecture instances. The large-surplus condition and small weighted exterior hypothesis are still restrictions.

**Attribution.** The graph packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. See [Kim–Liu](https://arxiv.org/abs/2612.10346) for the general asymptotic theorem and an exact bounded-cap regime, and [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) for the canonical-injection local lemma. The forbidden-cell calculation is an elementary max-flow/min-cut application, used in the earlier asymmetric grids. A targeted primary-source check did not identify this structural statement or verify an unrestricted resolution; novelty is not claimed.
