# Depth- and rank-independent toughness bound with a leaf at every cut

Written partial theorem toward [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390), following the [branching-rank theorem](INCOMPLETE-INTERFACES-BRANCHING-RANK.md). There is no claim of an absolute threshold for arbitrary graphs, independent review, or priority.

**Theorem.** Use the same finite rooted clique-separator decomposition, missing-port bound d per shore vertex, and chordal or induced-2K2-free leaves as in the branching-rank theorem. Suppose each internal node has at least one leaf child and at most k nonleaf children, for a fixed nonnegative integer k. Then every such graph of order at least three and toughness at least
```text
T = d+2+k(2d+1)
```
is Hamiltonian. Incomplete attachments are allowed at every level; the branching rank can be arbitrarily large already at k=2 (attach a leaf to each internal vertex of a full binary tree of arbitrarily large height). No assertion that arbitrary tough graphs admit this structure.

**Induction.** Induct on the number of decomposition nodes, for all representations obeying the hypotheses. Universal clique additions preserve the node count, leaf-child property, nonleaf child counts, and missing-port bound, by enlarging the root separator (or preserving the leaf class). At a leaf of order at least three, use [Chen–Tang](https://arxiv.org/html/2612.16583v1) or [Chen–Fan–Liu](https://arxiv.org/html/2612.05315v2), as cited, not independently reverified.

At an internal node distinguish leaf and nonleaf shores. For each leaf shore take the p_i-path cover and witness U_i from the [mixed-shore charge](MIXED-CLIQUE-SEPARATOR-SHORES.md), so p_i+1≤2c_i−|U_i| for c_i=c(H_i−U_i)≥1. For a nonleaf shore set a_i=max(1,max_{U:c(H_i−U)≥2}(T c(H_i−U)−|U|)). Joining a_i new universal vertices gives a T-tough graph with its same smaller number of decomposition nodes. A Hamilton cycle therefore exists by induction. Deleting the universal vertices leaves a spanning cover of p_i≤a_i paths. Choose a witness U_i attaining the cut maximum if a_i>1, and use U_i empty if a_i=1. Then p_i≤T c_i−|U_i|.

**Port accounting.** Order the cover paths in each shore. Make p_i+1 physical port slots, allowing the actual common neighbors of the two incident endpoints for an internal slot, and the real neighbors of its one incident endpoint for an exterior slot. Let ell_i upper-bound the maximum loss from B_i over those slots. Always ell_i≤2d. For a leaf with c_i=1 the charge forces p_i=1, so ell_i≤d; in particular for every leaf ell_i≤dc_i. Thus a leaf's surplus is
```text
(T c_i−|U_i|) − (p_i+1+ell_i)
    ≥ (T−2−d)c_i ≥ k(2d+1).
```
A nonleaf shore's shortfall from its own budget is at most 1+ell_i≤2d+1, and their total shortfall over any family is at most k(2d+1).

For any nonempty slot subset let I denote represented shores. Delete the union of their B_i and all their U_i. Every chosen surviving shore piece is a separate component. A proper I leaves an additional component because an unselected shore survives; the full I already has at least two pieces. Toughness shows the boundary union has size at least the sum of T c_i−|U_i| over I and at least T more if I is proper. If I is proper, those extra T ports pay all shortfalls; if I is full, at least one leaf shore is represented and its surplus pays all shortfalls. Hence in every case the union has size at least the sum of p_i+1+ell_i over I.

Choose one slot representative in each represented shore. The union of their eligibility sets loses at most the sum of ell_i from the boundary union, even if boundaries overlap, so the original subset has at least as many available ports as slots. Apply Hall, then stitch the disjoint shore chains and unused clique vertices cyclically. Every assigned port is a distinct real vertex and both required edges at an interior slot really exist. This completes the induction.

**Audit and boundaries.** The parameter is a local structural hypothesis, not an order cutoff. The upper bound pays for multiple simultaneous nonleaf deficits, which the rank proof handles only through its monotone threshold. At k=0 this gives the previous incomplete-root threshold 2+d. At k=2 it gives 5d+4 independently of branching rank, not an improvement for all decompositions. A full family without a leaf has no extra surviving component and the proof does not pay its recursive shortfalls. The primary state of the unrestricted conjecture is as in [Chen–Tang, §1](https://arxiv.org/html/2612.16583v1) and [Draganić et al.](https://doi.org/10.1017/fmp.2026.10039). The novelty of this particular charging combination has not been independently established.
