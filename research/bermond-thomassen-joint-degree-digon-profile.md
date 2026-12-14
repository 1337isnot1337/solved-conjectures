# Joint out-degree and total-degree profiles for digon packings

**Status:** exact characterization of obstructions to an all-digon packing, not the unrestricted Bermond–Thomassen conjecture. Direct written self-audit; no independent review, formalization, or priority claim.

Fix integers $`n\ge2k\ge2`$, $`0\le d\le n-1`$ and $`0\le\tau\le2(n-1)`$. Consider finite simple loopless digraphs on $`n`$ vertices with minimum out-degree at least $`d`$ and minimum total degree at least $`\tau`$. Opposite pairs are allowed. Let a digon be a directed cycle on two vertices.

**Exact obstruction.** Some such digraph fails to pack $`k`$ digons if and only if there are $`0\le s\le k-1`$ and $`q=n-2k+2+s`$ positive odd integers $`a_1,\ldots,a_q`$ summing to $`m=n-s`$ such that:
1. Every $`a_i\ge \tau-n-s+2`$.
2. Put $`g_i=\max(0,d-s-a_i+1)`$. Every subset $`I`$ of the parts satisfies
```math
\sum_{i\in I}a_i g_i
\le
\sum_{i\in I}a_i(m-a_i)-\sum_{\substack{i,j\in I\\i<j}}a_i a_j.
```
This is a certificate over profiles of all orders, not a claimed polynomial-time search over all partitions. A proposed size profile can be tested in polynomial time by flow or a size-indexed dynamic program.

## Saturating a Tutte barrier

If an input has no $`k`$ disjoint digons, its undirected mutual graph has a [Tutte–Berge](https://homepages.cwi.nl/~lex/files/tutteb.pdf) set $`S`$ of size $`s`$ leaving at least $`q=n-2k+2+s`$ odd components. Since $`q\le n-s`$ this bounds $`s\le k-1`$. The number of odd components has the parity of $`n-s`$, hence it differs from $`q`$ by an even number. Make $`S`$ bidirectionally universal and each remaining component a bidirected clique. Merge every even component with an odd component. If more than $`q`$ odd components remain, merge three odd components into one odd component, repeating to get exactly $`q`$. Each merger adds arcs only within the resulting component. Between distinct remaining parts at most one direction across any pair existed before; add one direction on every missing cross pair. The changes only raise both degree measures. The new mutual graph minus $`S`$ has exactly the $`q`$ odd components, so the same deficiency still forbids $`k`$ digons.

In a saturated obstruction of this form, every vertex of part $`i`$ has total degree $`2s+2(a_i-1)+(m-a_i)=n+s+a_i-2`$. Its in-part and hub outgoing arcs contribute $`s+a_i-1`$, so it needs at least $`g_i`$ oriented cross arcs out. This gives condition 1 and the cross-orientation subproblem.

## Exact cross orientation by Hall

In the complete multipartite undirected graph of cross edges, regard each vertex in part $`i`$ as making $`g_i`$ identical demands for distinct incident edges. A matching of all demands to distinct edges lets each matched edge point away from the vertex receiving it, with unmatched directions arbitrary. Conversely any feasible orientation provides such a matching. By [Hall](https://doi.org/10.1112/jlms/s1-10.37.26) one must check every group of vertices with all their demands: taking only some demand copies does not enlarge the incident set and only reduces demand.

If the vertex group has $`x_i`$ vertices of part $`i`$, the incident edge count is $`\sum_i x_i(m-a_i)-\sum_{i<j}x_ix_j`$, since an edge with two selected endpoints was counted twice. Subtract $`\sum_i x_i g_i`$ to get the slack. For fixed other coordinates the slack is affine in $`x_i`$, so a minimum over $`0\le x_i\le a_i`$ occurs at a corner: round one coordinate at a time to an endpoint without increasing slack. Thus it suffices to check groups consisting of entire parts, exactly condition 2. This proves necessity and sufficiency of the stated obstruction.

For a profile test, either build the incidence matching network or use the following size-indexed dynamic program. If $`T=\sum_{i\in I}a_i`$, twice the slack is
```math
2mT-T^2-\sum_{i\in I}(a_i^2+2a_i g_i).
```
At each reachable $`T`$ compute the maximum weight of a subset of parts of total size $`T`$ with part weights $`a_i^2+2a_i g_i`$ by the usual include/exclude recurrence; the number of states is at most $`m+1`$ per step. This yields an $`O(qm)`$ arithmetic test for all group inequalities once the profile is fixed.

## Scope

This extends the [out-degree-only digon profile](bermond-thomassen-digon-degree-order.md) and the [minimum-total-degree threshold](bermond-thomassen-two-degree-digon-shell.md) by imposing both hypotheses together. It does not show how to choose an optimal profile without a search, and the saturated obstruction may still have many longer directed cycles. The named conjecture therefore remains open in this work. Classical Tutte–Berge, Hall, and prescribed orientation methods are credited; no priority claim is made for the joint profile. Audit checked parity during mergers, the sharp degree counts after saturation, demand copies, and the corner test for cross edges.
