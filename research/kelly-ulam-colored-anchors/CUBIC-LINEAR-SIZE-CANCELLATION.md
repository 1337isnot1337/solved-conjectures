# Kelly–Ulam: linear-size cancellation on connected cubic bases

**2026-12-15.** Improves the size and degree of the [connected product construction](CONNECTED-CYCLE-CANCELLATION.md). Restricted obstruction and sharp proper-induced threshold; no general reconstruction result, independent review, formal verification or priority claim.

## Statement

For every 4≤g<k there is a connected cubic base X on 2k+4g vertices and a pair of signings for the paired two-lift construction such that the shortest relative-odd cycle has length g but the two parents agree on all ordinary induced counts through k. The wheel cone(C_k) distinguishes them at order k+1, with count difference four. The parents have 8k+16g+1 vertices, share a regular card, and retain equality of degree histograms, adjacency and complement spectra, clique counts, tree homomorphism counts, and every one-point walk tensor. Thus the separation order can be delayed beyond the shortest relative twist on a connected cubic base of size linear in k+g, rather than on the 6-regular product base of size g²k.

## Cubic splice and signings

Take a core k-prism C_k □ K_2 with columns 0,…,k−1 and two rails. Delete its rung in column zero, leaving deficient core vertices l and r. Make two copies D_1,D_2 of the g-prism with their column-zero rung removed; write u_i,v_i for the corresponding two deficient vertices in D_i. Add edges

    l—u_1,     v_1—v_2,     u_2—r.

This restores cubic degree, with no parallel edges or loops, and the connected base has the claimed order. Define a projection to the long cycle: core vertices keep their long columns, and both attached prisms project entirely to column zero. Let σ be the involution swapping the core rails and exchanging the two attached prisms by corresponding labels. It preserves the splice and the long projection.

Let a be one on the two short rail seams in D_1 and zero elsewhere. Define c to be one on the two long rail seams of the core, zero elsewhere, and put b=σ^*a+c. The relative signing h=a+b consists of both short seams on each attached prism, and the long seams on the core. The shortest h-odd cycle has length g. Indeed the short seam signing on D_i is pulled back from C_g by mapping all vertices outside D_i to its short column zero, and the long seam signing is pulled back by the long projection. These maps take edges to cycle steps or collapses. A closed walk with odd seam parity on one projection has an odd winding number on that cycle, so it uses at least its cycle length in noncollapsed steps. Hence any h-odd cycle has length at least g. Each short rail is still a g-cycle with h-parity one. Equality in the length bound forces all g edges to be on a short rail of one attached prism (a step cannot be a rung or leave the prism). The two such cycles in D_1 have a-parity one and the two in D_2 have a-parity zero, so the shortest-cycle sum in the [earlier formula](SIGNED-CYCLE-FIRST-DECK-CHANGE.md) is zero.

In the paired card C, form the two binary lifts of X with signings a,b, and join them by the matching between equal base vertices and equal fiber bits. Join the added root to one entire side or to the other. The card is 4-regular and each lift is connected: the base is connected, and each signing is odd on a short rail cycle. Both parents are therefore connected. They are also co-connected, since the root has complement degree 4k+8g and other parent vertices have degree at most five, giving minimum complement degree at least (n−1)/2. The remaining spectral, degree, tree and walk assertions follow from full-cell switching and the equitable quotient as in the earlier construction. Each base prism is triangle-free and the splice cannot introduce a triangle: a cycle using an edge between the three blocks must use all three splice edges, whose endpoints are distinct inside each block. Hence the card is triangle-free and both parents gain the same number of triangles, one for each edge on the chosen side, and no larger clique.

## Local cancellation up to order k

Every subset of at most k vertices containing the new root occupies a proper set T of long columns on its card part. Since T is a proper subset of the long cycle, the seam on C_k[T] is a coboundary: choose f_T:T→F2 changing across the seam if present and constant on all other retained cycle edges. Pull this potential back to all base vertices over T; in particular both attached prisms get the same constant if column zero is retained. The transformation on the paired card above T is

    (x, bit, side) ↦ (σ(x), bit+f_T(long-column(x)), 1−side).

Because σ^*b=a+c and σ^*a=b+c, its bit correction compensates the only change of voltage after the side exchange. It also fixes the form of the side matching. Keeping the root fixed thus gives an isomorphism of the corresponding parent regions; it bijects subsets whose occupied long columns are exactly T. Groups not containing the root are unchanged. Summing proves agreement of all ordinary induced counts through order k, including subsets with many vertices in either attached prism.

## Sharp wheel count

In an induced wheel cone(C_k) containing the root, it must be the center. If the root occupied a rim position, the wheel center and its two rim neighbors would lie on the selected side, and the next rim vertex outside that side would need two cross-side edges (one to the center, one to an inside rim neighbor), impossible with a matching. The root-containing wheel count is therefore the induced k-cycle count on the selected side.

Relabel side 1 by σ to compare the lifts of a and a+c. The same local long potential now acts **without** side exchange and shows that all induced k-cycle counts supported over proper subsets of long columns agree. A k-cycle occupying all k long columns has exactly one vertex in each; its edges must all change long position. In particular its column-zero point cannot be in an attached prism. Every edge changing long position stays on one core rail, so the cycle traverses precisely one full rail projection. On either core rail the first signing is untwisted and gives two k-cycles, whereas the second signing has one twist and gives a single 2k-cycle and zero such k-cycles. All those k-cycles are induced. With two rails this gives difference four, and wheel copies not containing the root cancel. The wheel has proper order, so it separates the ordinary full decks.

## Scope and audit

This uses standard two-lift switching potentials as in [Bilu and Linial](https://arxiv.org/abs/math/0312022) and the full-card instance of [Godsil–McKay switching](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf). Classical small-deck coincidences for long cycles are in [Spinoza and West](https://arxiv.org/abs/1609.00284). Here the cubic splice preserves both the symmetry exchanging short signs and the projection for a long local potential. The proof accounts for the possibility of taking vertices in inserted prisms, and uses one vertex per column only at the final wheel count, when it is forced by the pattern size. No claim that the linear constants are optimal. Next: determine which connected cubic voltage constructions admit such a projection and how small a base can support identical proper counts through a prescribed order with a fixed short relative twist.
