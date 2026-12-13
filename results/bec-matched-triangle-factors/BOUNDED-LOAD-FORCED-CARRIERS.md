# Bollobás–Eldridge–Catlin: bounded-load carriers for forced nonedges

**Status:** Proved exact-product structured packing theorem. Allows many required nonedge pairs per target part, without surplus complement matching capacity. No independent mathematical review, Lean, priority claim or unrestricted resolution.

Let $`A\ge8,B\ge4`$ be the degree caps plus one, and let both graphs have order AB−1. The source H has B parts of sizes $`A+x_i`$ with $`|x_i|\le A/4`$. The target F has A parts of size B except for one of size B−1. Write $`U=\sum_i(x_i)_+`$ and $`K=\max(1,\lceil 2U/A\rceil)`$. Assume that the exterior maximum degrees are at most $`\delta A/K`$ in H and $`\delta B/K`$ in F, for a sufficiently small absolute positive δ. Then H and F pack. There is no upper bound on U in terms of A. In particular, when U is at most a fixed multiple of A, both exterior caps still allow a fixed positive fraction of the original degree.

If $`U<A`$, apply the [distinct-carrier theorem](DISTINCT-FORCED-CARRIERS.md). Its exterior condition is weaker than the one here. Suppose below that $`U\ge A`$.

## Allocate pair objects and deletions

In each positive part of order A+d the internal complement has minimum degree at least d, hence a matching of size d. The short augmenting-path argument in the distinct-carrier proof applies because $`d\le A/4`$. Choose these U disjoint nonedges as pair objects.

Join two objects in a conflict graph if they occur in the same source row or any H edge joins their endpoints. Each object has at most $`A/4-1+2\delta A/K`$ neighbors: all objects in the same row are counted at once; any other neighbor uses an exterior H edge at one of its two endpoints. Color the objects greedily by the A−1 unshortened target columns. Never put more than K objects in any column. When assigning an object, the already-full columns number at most $`(U-1)/K<A/2`$, and its previously colored neighbors forbid at most $`A/4-1+2\delta A/K`$ colors. For small δ their sum is less than A−1, so the greedy assignment succeeds. Every column receives at most one object from each positive row. The union of pinned endpoints in any one column is an independent set in H.

Double each corresponding cell and pin the chosen nonedge at its two positions. Write $`c_j`$ for the number of routed objects in full column j, and set $`c_j=1`$ in the short column. To restore the column totals, delete $`c_j`$ cells there, all in negative source rows. The row deletion demands are $`r_i=(-x_i)_+`$. Both totals are $`R=U+1`$, all $`c_j\le K`$, and $`r_i\le A/4`$. Also

~~~math
K(A/4) \le U/2+A/4\le U.
~~~

There is a simple bipartite degree realization: for any k rows with $`k\le K`$, one has $`\sum_j\min(k,c_j)\ge kR/K\ge kA/4`$, sufficient for their demands. For $`k>K`$ the sum is R, sufficient for any collection of rows. These are the integral flow cuts (or Gale–Ryser inequalities). The deletion cells cannot coincide with doubles, since the former use negative rows and the latter positive rows. The signed grid now has the exact part orders.

## Audit the conflict charges at the new load

Use the independent row and column permutations of the distinct-carrier proof. Free H labels have weight at most 2/A, target labels at most 2/B; each pinned location has one fixed label. No internal–internal conflict is possible. No H edge between pins can meet an internal F edge because the pins in each column are independent. A vertex assigned to a free source slot in a carrier column is forbidden to collide with an exterior pinned H neighbor there; this is a one-placement bad event. The probability charge for a fixed free label is at most $`2\delta/K`$, and for a fixed free position is at most

~~~math
(2K)(\delta A/K)(2/A)=4\delta.
~~~

For a conflict involving an exterior H edge with both endpoints free, the other H endpoint has total weight at most $`2\delta/K`$ and the F neighbor sum is at most $`1+2\delta/K`$. For a conflict involving any exterior F edge, first sum over its exterior endpoint y, of total weight at most $`2\delta/K`$. In y's fixed target column the possible other H neighbors then have total weight at most $`1+2\delta/K+2K`$: at most one from the anchor's own free row pool, at most $`2\delta/K`$ from exterior free neighbors, and at most 2K pinned labels in the whole column. The ordinary label has at most one position in that column. The product is O(δ) uniformly in K, not O(Kδ). The fixed-label and fixed-slot sums and the falling-factorial factors are unchanged from the distinct-carrier proof. A conflict atom prescribes at most eight dependency coordinates, and the canonical-injection lopsided local lemma applies for small δ. Source-only bad events rule out the remaining H exterior conflicts involving a free vertex and a pin inside a target column.

At $`U\gg A`$ the exterior allowance in this theorem shrinks by $`1/K`$. The proof does not show a fixed exterior fraction at unbounded load. It also does not cover two-sided mandatory pins, because the target permutations are unrestricted in this charge calculation.

**Attribution.** The original BEC conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The degree realization is the classical integral-flow criterion, and the conflict step uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the unrestricted asymptotic threshold, not the exact unbounded-cap case here. A targeted check did not establish priority.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/ddccb7ff488b0111caf97d84b65f237dcff2c179/research/bec-bounded-load-forced-carriers.md). [Audit](AUDIT.md#forced-nonedge-carriers).
