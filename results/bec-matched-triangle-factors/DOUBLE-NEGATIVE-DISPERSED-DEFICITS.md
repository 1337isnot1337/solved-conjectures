# Exact BEC below both nominal part counts with dispersed deficits

**Status.** Completed written exact-threshold partial proof, directly self-audited. No independent mathematical review, Lean verification, or priority claim. Not unrestricted BEC.

Fix a lower part fraction c>0, a cap comparability factor J, an upper overshoot constant w and an exterior degree bound E. For sufficiently large comparable caps A,B, let H,F on AB−1 vertices have maximum degrees at most A−1,B−1. Suppose each graph has a partition into parts between c times its cap and its cap plus w, every vertex has at most E neighbors outside its part, and both part counts are below nominal (B for H and A for F). There is a constant L depending only on c,J,w,E such that the graphs pack if at least one partition has at least L strictly underfilled parts. Individual underfills are not required to be bounded. Combined with the [mixed-offset proof](https://github.com/1337isnot1337/solved-conjectures/blob/040206b7b6c9b6d3cd9cd7524af7c242573f751e/research/bec-mixed-offset-waterfill.md), the only remaining part-count regime of this supplied-partition class is two below-nominal counts and bounded underfilled-part support on both sides (not necessarily bounded total underfill).

## Symmetric quota floors

Orient H as the side with at least L underfilled parts. Let P=B−b and Q=A−d, with b,d≥1. Write x_i,w_i for positive underfill and positive overflow of row i, and v_j,u_j for the corresponding quantities in column j. Put X=sum_i x_i, Y=sum_j v_j, W=sum_i w_i and V=sum_j u_j. Then
```math
W=X+Ab-1,\qquad V=Y+Bd-1.
```
As W≤wP and V≤wQ and caps are comparable, both b and d are bounded. Also X,Y are at most linear in either cap, and W,V both grow at least linearly. Book w_i disjoint nonedge pairs in each overfull row and u_j in each overfull column using the [nonedge matching argument](https://github.com/1337isnot1337/solved-conjectures/blob/f52e727c57ef280aad19fb710d14456380355463/research/bec-prescribed-pin-quotas.md#prescribe-the-row-loads).

Write Y=aB+y with 0≤y<B. Give row floor a to the min(P,B−y) largest clipped row sizes and floor a+1 to the other rows. Call this floor f_i. We need a target-pair quota g_i such that the row deletion demand r_i=x_i−d+g_i is at least f_i. The minimum is max(0,f_i+d−x_i). Their sum is at most the sum before subtracting underfills, which is
```math
P(a+d)+(y-b)_+\le B(a+d)+y-1=V,
```
since b≥1 and a+d≥1. Similarly write X=eA+s with 0≤s<A. Give floor e to the min(Q,A−s) largest clipped columns and floor e+1 to the others, writing the floors as e_j. Choose source-pair quotas h_j such that column deletion demands C_j=v_j−b+h_j are at least e_j; the minima sum to at most W by the transposed calculation.

Both sets of lower quotas are bounded and are zero on deep underfills. More precisely choose a constant cut-off T above a+d+1 and e+b+1 and large enough that at least half the rows have x_i≤T and half the columns have v_j≤T, by the bounds on X,Y and cap comparability. Put all discretionary quota on these shallow rows and columns, choose total row quota V and total column quota W, and keep both maximum quotas bounded by a fixed G (the lower maxima and twice their respective total-to-bin ratios suffice after rounding). No pair is assigned to a deep carrier. Since each clipped part is at least its original lower fraction of cap, the bounded quotas imply r_i≤Q and C_j≤P at large caps.

Assign target objects first to the row quotas using the [unequal-bin proper assignment](https://github.com/1337isnot1337/solved-conjectures/blob/8e579ffe2aecab3baae79788ca77f7de221f82de/research/bec-nonnegative-offset-waterfill.md#reduce-to-bounded-offsets-and-assign-target-quotas). The conflict graph joins objects from the same part or having adjacent endpoints; its degree is bounded, quota sizes are bounded, and V grows. Assign source objects to h_j by the same lemma and repair any cross-orientation double by swaps. A source object from row i forbids only columns that received target pairs in row i, at most G. Each column is forbidden for at most w times its target-object count in source objects, hence for at most w². If a source object sits in a forbidden column, exchange it with an object in a permissible column that is allowed in its old column. Only a bounded number of candidates are excluded by either forbidden list, the objects in its old column, conflict neighbors of the first object, or conflict neighbors of occupants of its old column. The available number W tends to infinity. This removes a violation without adding another and keeps independence in every bin. Thus no doubly oriented cell occurs.

## Bipartite deletion cuts

Put one slot per cell and an extra slot for each oriented pair. A doubled cell is ineligible for deletion. The margins r_i,C_j are nonnegative and their common total is the grid's initial excess, namely D=X+Y+bd−1. For k selected rows, the cut holds if the sum of their demands is at most the sum over columns of min(C_j, number of eligible cells among those rows).

First take k above a sufficiently large fixed cutoff K, for example K>T+w+2G+1. In a shallow column C_j≤T+G and at most G+w cells are ineligible, so it supplies its whole demand. A deep column has v_j>T, h_j=0 and u_j=0, so there are no ineligible cells in it. Thus the only shortfall from D is at most
```math
\sum_j(v_j-(k+b))_+\le a(B-k-b)+(y-k-b)_+ .
```
The inequality follows by maximizing the convex sum with fixed total Y and 0≤v_j≤B, putting a entries at B and a remainder y (pad with zero entries if needed). The displayed bound is exactly the sum of the smallest P−k floors f_i, by the prescribed rounding. It is paid by the omitted rows, as required.

Take a nonempty cut with k≤K. At most k(w+G) cells are ineligible within the selected rows. If X≥kA, every e_j≥k, so the cut offers at least kQ−k(w+G) positions. The demand is at most k(Q−cA+G), and the cut holds for large A. If X<kA, every e_j≤k. The columns offer at least
```math
\sum_j e_j-k(w+G)\ \ge\ X-d(e+1)-k(w+G).
```
For the last inequality, start with the A nominal floors of total X and drop the d largest floors. The selected rows demand at most X−(L−k)+kG: at least L−k underfilled rows are omitted and each contributes at least one to X. Choose L>K+d_max(e_max+1)+K(w+2G), using parameter bounds for d and e independent of L. The margin is positive. The zero cut is automatic, so integral deletion flow supplies both grid margins.

Finally apply the [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/TWO-SIDED-FORCED-CARRIERS.md#two-sided-pin-charge): both free pools have sizes linear in their respective caps, loads and exterior degrees are bounded, and the objects sharing each carrier meet the pair-independence conditions. This produces the packing at AB−1.

## Scope and attribution

The opposite margins use floor profiles from the exact underfill totals, not from the overflow totals. The small-cut certificate spends at least one unit per omitted underfilled part; it does not settle concentrated underfill on both sides. All size, degree, and comparability restrictions are explicit. No algorithmic search or finite-instance evidence is used to establish the theorem.

Credit the conjecture to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin; credit [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) for the canonical-injection event framework used by the pin audit. The current [Kim–Liu preprint](https://arxiv.org/abs/2612.10346v1), checked 13 December 2026, settles the asymptotic bound and gives the exact bound for bounded smaller maximum degree at large order. The earlier [Kun announcement](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012) does not provide a verified full written proof here. No earlier result covering the stated structural scope was located in the bounded review; no priority or unrestricted resolution is asserted.
