# Bollobás–Eldridge–Catlin: two-sided forced-pair routing through neutral parts

**Scope:** Exact-product packing for the structured partitions below, allowing both inputs to have near-minimal complement matching capacity in their overfull pieces. Direct written self-audit; no independent mathematical review, Lean or priority claim. Unrestricted BEC remains open.

Let A and B be the degree caps plus one; both graphs have order AB−1. Source H has B parts of sizes $`A+x_i`$, and target F has A parts of sizes $`B+y_j`$. Let $`L_H`$ be the number of neutral target columns and $`L_F`$ the number of neutral source rows. Suppose

~~~math
L_H,L_F\ge8,\qquad
|x_i|\le L_H/4,\qquad |y_j|\le L_F/4.
~~~

Write $`U_H=\sum_i(x_i)_+`$ and $`U_F=\sum_j(y_j)_+`$. Set $`K_H=\max(1,\lceil2U_H/L_H\rceil)`$, $`K_F=\max(1,\lceil2U_F/L_F\rceil)`$, and $`K=\max(K_H,K_F)`$. Assume exterior maximum degrees at most $`\delta L_H/K`$ in H and $`\delta L_F/K`$ in F, for sufficiently small absolute positive δ. Then the graphs pack. If the neutral fractions are bounded below and the carrier loads are bounded, the permitted exterior degrees are fixed positive fractions of the original caps.

## Two independent routing rectangles

Start with all cells occupied once. Both deviation sums are −1. Delete one cell at the intersection of a negative row and a negative column. This leaves total remaining row deficit $`U_H`$ and total remaining column deficit $`U_F`$.

In an H-positive part of size A+d choose d disjoint nonedges; the internal complement has minimum degree at least d, and the augmenting-path argument from the [distinct-carrier theorem](https://github.com/1337isnot1337/solved-conjectures/blob/30d586f1132a59f8bc56b49d76173632b72dbf3e/research/bec-distinct-forced-pair-carriers.md) applies. The same holds in F. These choices require no matching capacity beyond the forced counts.

Allocate the H-pair objects to the neutral columns. If $`U_H<L_H/2`$, use distinct columns. Otherwise greedily assign a color from $`L_H`$ neutral columns, avoiding colors already containing $`K_H`$ pairs, any pair from the same H part, or any pair meeting an H edge to the current object's endpoints. At most $`(U_H-1)/K_H<L_H/2`$ colors are full. The remaining forbidden colors number at most $`L_H/4-1+2\delta L_H/K`$, because the conflicts with other parts are exterior edges. These combined counts are less than $`L_H`$ for small δ. Thus each carrier has at most $`K_H`$ H-pairs, and all the H pins it contains are independent in H. Double and pin the chosen cells.

Restore the neutral-column sizes using deletions from negative H rows, totaling $`U_H`$. If the carrier columns are distinct, assign their individual deletions to deficit rows arbitrarily according to their adjusted row demands. Otherwise the largest column deletion degree is at most $`K_H`$ and the row demands are at most $`L_H/4`$. Since $`U_H\ge L_H/2`$, one has

~~~math
K_H(L_H/4)\le U_H/2+L_H/4\le U_H.
~~~

The same Gale–Ryser estimate as in the [bounded-load carrier proof](https://github.com/1337isnot1337/solved-conjectures/blob/ddccb7ff488b0111caf97d84b65f237dcff2c179/research/bec-bounded-load-forced-carriers.md) realizes the deletions. They are disjoint from doubles because negative rows are distinct from positive rows.

Transpose the construction for the F-pairs, using neutral source rows. The H rectangle has nonneutral rows and neutral columns; the F rectangle has neutral rows and nonneutral columns. The rectangles are disjoint and avoid the first deleted cell. Each cell has exact occupancy, no position has two pinned labels (the double orientation pins only one side), and each F part has at most $`2K_H`$ H pins, independent in H. Symmetrically each H part has at most $`2K_F`$ F pins, independent in F.

## Two-sided pin charge

The free labels on each side are independently permuted within their own parts. A free H label has weight at most 2/A and a free F label at most 2/B, because the free pool in an overfull part of size A+d is A−d, and analogously for F. Thus the sum of exterior *free* weights in either graph is at most $`2\delta/K`$. A pinned label contributes weight one only at its fixed position. Available label weight at any one position is one on each side.

Forbid a free H vertex from a column containing any adjacent exterior H pin, and do the transposed prohibition for F. A given H label has at most $`\delta L_H/K`$ such columns and at most two slots in any one column. The probability sum for a fixed label is at most $`4\delta/K`$ because $`L_H\le A`$. At a fixed free position, the at most $`2K`$ pins in its column have at most $`2K\delta L_H/K`$ exterior neighbors in its own source part in total, giving probability mass at most 4δ. The F calculation is symmetric.

An internal–internal conflict cannot occur by the oriented-double rule. For an exterior H edge and internal F edge, both H endpoints can be assumed free: two pins in a single target column are independent, and the one-pin cases were excluded by the source-only prohibition. At an anchored occupied position, first sum over the other H vertex, of exterior free weight at most $`2\delta/K`$. Its possible positions within the anchored F column number at most two. Each has available F label weight one. This charges at most $`4\delta/K`$ before constant probability factors. The internal H, exterior F case is transposed.

For two exterior edges, the other occupied position has either a free H label or a free F label, because no position bears two pins. In the former case, sum first over the free H neighbor. Its exterior free weight sum is at most $`2\delta/K`$. In its H row, there are at most $`2K`$ F pins anywhere, and the exterior free F labels have total weight at most $`2\delta/K`$. A given free H label and a given free F label have at most two common possible positions (one cell); a pinned F label has one. The product bound is therefore O(δ). The other case is symmetric. No square in K enters.

At a fixed label coordinate the number of its possible positions cancels its reciprocal pool weight; at a fixed position each side has available weight one. The preceding anchored bounds thus apply to every free dependency coordinate, up to the constant number of endpoint choices. Conflict atoms have probability at most four times the product of label weights, by the falling-factorial rule when two positions in a pool are prescribed. Fixed pins prescribe no permutation coordinates. The resulting O(δ) neighbor mass over at most eight coordinates gives the canonical-injection lopsided local lemma, using weights twice the atomic probabilities. Every atom has a free coordinate, so its own probability is also bounded by that coordinate's O(δ) mass. Avoiding these atoms packs the graphs.

**Attribution.** This combines [neutral routing](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md), integral flow and the injection-local-lemma theorem of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. [Kim–Liu](https://arxiv.org/abs/2612.10346) prove the general asymptotic result and an exact bounded-cap regime. A targeted check did not establish priority. The neutral routing corridors and load-sensitive exterior bounds are genuine extra hypotheses.
