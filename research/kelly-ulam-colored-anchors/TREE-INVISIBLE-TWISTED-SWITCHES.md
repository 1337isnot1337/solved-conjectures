# Kelly–Ulam: all tree and walk-tensor tests can miss a fixed-card switch

**2026-12-15.** A restricted limitation of the [higher walk-tensor method](PROPER-STRAND-WALK-TENSORS.md). No full-deck counterexample, independent review, formal verification or priority claim.

## A family with a sharp induced-pattern threshold

For each L≥4 construct a regular card C on 4L vertices. Label its vertices (i,b,s) where i is a column in the cycle of length L, b is a bit, and s is a side bit. Join consecutive columns horizontally on each side, preserving b except across the seam L−1 to 0, where b is reversed on side 1 only. In each column join the two sides by the same-bit perfect matching. The side-0 induced graph is two disjoint L-cycles; side 1 is a single 2L-cycle. Every vertex of C has degree three.

Let G_0 and G_1 complete C with one new vertex v adjacent to all vertices of side 0 or side 1 respectively. The parents are connected: side 1 is connected, every side-0 vertex has a matching edge into it, and v has neighbors. They also have connected complements: parent minimum complement degree is at least 2L on 4L+1 vertices, which is impossible for a disconnected graph of that order. The parents have the same labeled card deleting v and the same degree histogram (v has degree 2L, the selected side has degree four, the other side degree three).

They have the same adjacency and complement spectra. Entire C is a standard Godsil–McKay cell of even size: it is regular and the only exterior vertex has half the cell as neighbors. The regular orthogonal reflection J/(2L)−I on C commutes with its adjacency, fixes the all-ones vector, and sends the first side indicator to the second. Extended by the identity on v, it conjugates the parent adjacency and complement adjacency matrices.

The parents agree on induced counts through order L, and their induced counts of the cone over the L-cycle differ by two at order L+1.

### All smaller induced counts agree

Subsets not containing v induce exactly the same subgraphs, since they are in the same card. For a subset containing v of size at most L, the occupied columns T of its remaining vertices form a proper subset of the base cycle. The induced base graph on T is a forest. Choose a function g_T:T→F2 which changes by one across the seam edge if present and is constant across all other retained base edges. It exists because the components are paths or isolated vertices. On all card vertices over T apply the permutation

    (i,b,s) ↦ (i,b+g_T(i),1−s).

This preserves the vertical matching because both sides in a column change b equally. Horizontally, exchanging the sides changes the twist precisely across the seam, which is compensated by g_T. Nonedges are preserved as well, since the mapping is an involution and the edge check applies both ways. Thus it is an isomorphism on the full preimage of T, and it exchanges the selected side. Keeping v fixed extends it to an isomorphism from the induced parent region in G_0 to its counterpart in G_1. For each T this gives a bijection of subsets with occupied columns exactly T, preserving all induced graph types. No consistency across different choices of T is required.

### A proper wheel separates at the next order

Compare copies of the cone over C_L. Copies not containing v agree. In any induced copy containing v, the new vertex cannot occupy a rim position. If it did, the center and its two rim neighbors would lie in the selected side, whereas the other L−3 rim vertices would lie in the opposite side. Traverse the rim from one of those two neighbors into the other side, away from v: the first outside rim vertex must be adjacent both to the center and to that inside rim neighbor. This contradicts the cross-side perfect matching. The argument applies also to L=4.

Therefore v must be the center, and the remaining vertices give an induced L-cycle entirely within the selected side. There are two in side 0 and none in side 1. The first separating order is exactly L+1. It is proper, so summing these motif counts over the full deck and dividing by (4L+1)−(L+1)=3L gives the parent count. Their full decks differ.

## Why all tree and one-point profile measurements fail

The card with its two sides has equitable quotient

    [2  1]
    [1  2].

For any nonnegative integer j, the values of A^j 1_side0 are constant on each side, and the values for 1_side1 are exactly swapped between the sides. Since the sides have equal cardinalities, the complete multiset of walk profiles of vertices (the sequence of all these values at once) is identical for the two rows. Hence every unweighted one-point tensor, including the whole family in the [regular-card extraction theorem](PROPER-STRAND-WALK-TENSORS.md), agrees at every order; this is not just truncation. Rooted linear and quadratic spectral tests also agree by the regular orthogonal conjugation.

The parent partition into {v}, the selected side and the other side has the same equitable quotient and same cell sizes in both graphs. This implies equal homomorphism counts for every tree, even with vertex colors by parent degree. For a rooted pattern tree, count maps inductively from its leaves: the number given a root image depends only on the image's cell, since each child branch is summed over the fixed numbers of neighbors in every cell. A prescribed degree color for any pattern vertex merely selects its permitted cells, identically in the two graphs. Finally sum over root images using equal cell sizes. This is homomorphism equality, not a claim that all induced trees or all injective tree counts agree at arbitrary order. All clique counts do match separately: C has no triangles, any clique containing v of size three is an edge in the selected side, both selected sides have 2L edges, and larger cliques are impossible.

## Attribution and audit

The switch uses [Godsil and McKay (1982), §2](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf). The local bit relabeling is the usual sign switching of a two-lift (see [Bilu and Linial, Constructing expander graphs by 2-lifts and discrepancy vs. spectral gap](https://arxiv.org/abs/math/0312022)); the proof above supplies it directly for this card. For the general link between equitable partitions and tree homomorphisms, see [Dell, Grohe and Rattan](https://arxiv.org/abs/1802.08876). For classical coincidences of small decks involving long cycles, see [Spinoza and West](https://arxiv.org/abs/1609.00284). The combination here is a common regular card, full tree and one-point tensor equivalence, and a sharp finite ordinary-induced threshold; no claim of priority after this focused check. The lower bound compares arbitrary vertex subsets by their occupied-column set, not only connected motifs. The upper bound checks both possible roles of v in the wheel and so is an ordinary, uncolored certificate. Next: look for a proper multi-point or cycle measurement that detects the seam in every analogous switch, and test how far the agreement can be pushed when the base has multiple independent cycles.
