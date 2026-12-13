# Bollobás–Eldridge–Catlin: linear exterior bounds with bounded per-part exposure

**Status:** Proved improvement to sign-free forced-carrier packing. At comparable caps and bounded exposure to each *other* part it permits a fixed positive exterior degree fraction even when the number of pairs per carrier grows. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Use the [sign-free partition setting](SIGN-FREE-FORCED-CARRIERS.md): caps plus one A,B, order AB−1, B source parts of orders $`A+x_i`$, A target parts of orders $`B+y_j`$, common absolute deviation bound D, and $`\min(A,B)\ge32(D+1)^2`$. Let $`U_H,U_F`$ be the positive-deviation sums and set $`K_H=\max(1,\lceil4U_H/A\rceil)`$ and $`K_F=\max(1,\lceil4U_F/B\rceil)`$. Suppose each H vertex has at most $`\ell_H`$ neighbors in any one other H part, and each F vertex at most $`\ell_F`$ in any one other F part, where $`\ell_H,\ell_F\ge1`$. Write $`e_H,e_F`$ for maximum exterior degrees. Packing holds if

~~~math
\max\left\{
\frac{e_H}{A},\frac{e_F}{B},
\frac{\ell_H e_F}{A},\frac{\ell_F e_H}{B},
\frac{K_H\ell_H}{A},\frac{K_F\ell_F}{B}
\right\}\le\eta
~~~

for sufficiently small absolute positive η. There is no extra complement matching assumption. In particular, for comparable growing A and B and fixed $`\ell_H,\ell_F`$, the last two terms tend to zero because D is on the square-root scale. Thus exterior maximum degrees up to a fixed sufficiently small fraction of the caps suffice, with no $`1/K`$ factor.

## Routing under the weaker exterior cap

Repeat the two cases of the sign-free proof. The large-surplus greedy coloring uses $`k_H\le K_H`$ and $`k_F\le K_F`$. Its exterior contribution to the forbidden colors is at most $`2e_H\le2\eta A`$ and $`2e_F\le2\eta B`$. The same-row conflicts, saturation count and opposing double-cell occupancy are unchanged, so the color choices survive. The deletion flow uses no exterior degree assumption.

In the small-surplus case the neutral columns and rows number at least A/2 and B/2, respectively. Their load ceilings are at most $`K_H,K_F`$. In a neutral palette of size L the same-row charge is at most L/4, saturation less than L/2, and exterior conflicts at most $`2\eta A\le4\eta L`$ on the H side (and similarly on F). For small η the neutral coloring still works. The two deficit routings remain disjoint. In both cases every carrier's pins are independent in its graph, with at most $`2K_H`$ H pins per target column and $`2K_F`$ F pins per source row. No position pins both sides, and the free label weights are at most 2/A and 2/B.

## Revised conflict calculation

Use the canonical bad events of the [two-sided forced-carrier proof](TWO-SIDED-FORCED-CARRIERS.md). For a source-only unary event, a fixed free H label can be forbidden from at most $`e_H`$ columns and at most two positions per column, charging $`4e_H/A`$. At a fixed free position in H row i, each of the at most $`2K_H`$ H pins in its target column contributes at most $`\ell_H`$ exterior neighbors in row i. The total charge is at most $`4K_H\ell_H/A`$. The F bounds are transposed. Thus conflicts between internal F edges and exterior H edges involving H pins, or their transpose, are eliminated as before.

After the unary events, for an exterior H edge and internal F edge there are two free H endpoints. The exterior H neighbor sum is at most $`2e_H/A`$. For each such neighbor there are at most two possible positions in the fixed F column, and at every position the available F label weight sums to one. This is O(η); the transposed case is identical.

When both edges are exterior, anchor the first position with H label u and F label x. The second position is not pinned on both sides. If both second labels are free, their weight sum is at most $`8(e_H/A)(e_F/B)`$, allowing at most two positions for a pair of labels. If the F neighbor y of x is pinned, consider y **before** summing over free H neighbors. It has a unique fixed position, hence a fixed H row. At most $`\ell_H`$ exterior neighbors of u lie in that row, for a total weight at most $`2\ell_H/A`$. There are at most $`e_F`$ choices of y. The charge is at most $`2\ell_H e_F/A`$. The case with pinned H neighbor is at most $`2\ell_F e_H/B`$. This order of summation replaces the earlier total carrier-load factor.

All anchored sums are O(η). Summing possible positions of a fixed free label cancels its reciprocal pool weight; for fixed positions available weights total one. At most four times the product of endpoint weights bounds each atom, and it has at most eight dependency coordinates. Fixed pins use no permutation coordinate. Thus the same canonical-injection lopsided local lemma applies for small η, establishing packing.

This gives a structural way to remove the load loss. If many exterior neighbors can lie in one opposite part, the reviewed proof does not remove that loss. The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin; the canonical-injection lemma is due to [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). [Kim–Liu](https://arxiv.org/abs/2612.10346) prove the general asymptotic threshold. The searched primary sources do not verify an earlier appearance of this criterion or an unrestricted resolution; no priority claim is made.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/bc5562381acd9742039da7af82f68e32a415451b/research/bec-linear-exterior-forced-carriers.md). [Audit](AUDIT.md#linear-exterior-and-opposite-sign-corridors).
