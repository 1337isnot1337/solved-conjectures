# Kelly–Ulam: all-orders overlap and the sharp rate within the selector template

**2026-12-15. Restricted result.** Extends the [sequence of cospectral pairs](NEAR-FULL-COSPECTRAL-OVERLAP.md) to every sufficiently large order. The optimization is only within the explicit selector family, not an upper bound on graph-deck overlap in general. Direct proof and audit; no independent review, formal verification, or priority claim.

## Statement

Write L=log₂ n. At every sufficiently large n there are connected nonisomorphic n-vertex graphs whose ordinary decks have exactly n−D common cards, where

    D = n/L + 2n log₂(L)/L² + O(n/L²).

Their adjacency, degree diagonal, and all-ones matrices are simultaneously orthogonally conjugate. They therefore have equal adjacency, complement adjacency, and (signless) Laplacian spectra. They also agree on induced counts through order binom(t,2)+3t−4 with t=floor(L−2log₂ L). Within this same oriented-subset selector with distinct leaf loads and optional identical padding at the top, the first two terms of the optimal unmatched count are as displayed. No claim is made about the best leading constant among other families.

## Exact overlaps for general loads

Take the [oriented-subset core](ORIENTED-SUBSET-PORT-CORES.md) of order b(t)=2^(t+3)+16t−12. Use t≥4. Attach a sorted list of distinct nonnegative leaf counts a_1<…<a_t at the designated ports, and put q≥0 additional leaves at one chosen clone of the intrinsically recognizable top clique. Compare with an odd permutation of the port list, keeping top padding fixed. Any even port action lifts fixing this chosen top clone. The odd permutation still prevents parent isomorphism.

The two low-degree counts distinguish core deletions from leaf deletions. From any core card, the almost-even clique sizes identify the missing clone and its core edges; restore all orphaned leaves to that clone. Thus there cannot be any common core card. A deletion of a padding leaf cannot match a deletion of a port leaf, since the top load differs. Nor can two top leaf-deletion cards match, because the unchanged distinct port loads would still require an odd permutation.

For two port leaf-deletion cards with equal sorted port loads after deletion, the original value decremented must be the same on both sides. Indeed the change to the load histogram on decrementing a positive value x is +1 at x−1 and −1 at x, and these changes have distinct signed supports for different x. Then the cards match exactly when two child loads coincide, which allows the odd permutation matching the placements to be composed with a swap of the equal loads. Equality occurs exactly when x−1 is already an original load. Let S be the sum of the least loads in each maximal run of consecutive integers (a run starting at zero contributes zero). The exact number of unmatched cards is

    D = b(t) + q + S.

All counts refer to occurrences, not distinct isomorphism types. In particular for consecutive loads m,…,m+t−1 the value of S is m.

## Spectra and small induced counts with extra padding

Fix the chosen top clone with unit vector e_*. In the [simultaneous-conjugacy proof](NEAR-FULL-COSPECTRAL-OVERLAP.md#a-simultaneous-spectral-match), augment the span of word vectors W e_i by all W e_* and fix every new generator. The cross Gram products e_*ᵀ WᵀU e_i are independent of i by transitivity of the lifted even action fixing the clone. The Gram argument therefore still gives a well-defined orthogonal map commuting with core adjacency and core degree diagonal, fixing both 1 and e_*, while sending each port basis vector to its odd permuted position. Extend it by matching port leaves and fixing top leaves. This proves the simultaneous spectral assertion including the new degree increment at e_*.

For induced counts, fix separately the numbers of port leaves and padding leaves selected. Only the port multiplicities are variables, so the alternating-polynomial argument still forces at least binom(t,2) port leaves and t−1 participating port representatives for a discrepancy. A selected padding leaf without its host is isolated and has the same weight in both graphs. When the entire top clique is absent from the selected core, use the odd action on the truncated core and fix the padding vertices, which are isolated in the selected subgraph. Otherwise, for any connected distinguishing pattern the selected core must still connect the participating ports to the top, with at least 3t−3 core vertices as in the original proof. The product-of-connected-counts argument then supplies all disconnected counts in the same size range.

## Uniform choice and optimization

For large n choose t=floor(L−2log₂ L), k=binom(t,2), and take Euclidean division

    n−b(t)−k = tm+q,   0≤q<t.

Here m≥1 for all sufficiently large n, because b(t)=O(n/L²), k=O(L²), and t grows. Consecutive loads give D=b(t)+m+q=n/t+O(n/L²). Since t=L−2log₂ L+O(1), the reciprocal expansion yields the stated upper bound at *every* sufficiently large order.

Conversely, for any distinct load list, a consecutive run of length l starting at x contributes lx+binom(l,2) to the total port load. Summing and using l≤t and the inequality ∑binom(l,2)≤binom(t,2) gives

    n−b(t)−q ≤ tS+k.

Thus, for every member of this template,

    D ≥ n/t + (1−1/t)(b(t)+q)−(t−1)/2.

Here 4≤t≤L since n≥b(t)≥8·2^t. Put s=L−t≥0. We have n/t≥n/L+ns/L², and (1−1/t)b(t)≥4n·2^(−s). It follows that

    D ≥ n/L + (n/L²)(s+4L²·2^(−s))−O(L).

Writing x=s−2log₂ L gives the bracket as 2log₂ L+x+4·2^(−x). The continuous function x+4·2^(−x) tends to positive infinity at both ends, so it has a finite lower bound. This proves optimality of the displayed first two terms within the template.

## Sources and scope

[Ivanov, arXiv:2608.11930v1](https://arxiv.org/abs/2608.11930v1), especially Theorem 3.3 and Corollary 3.4, is prior art for the even-port duplicate-size mechanism and the existence of connected pairs with near-unity overlap. The earlier [Bowler–Brown–Fenner benchmark](https://doi.org/10.1002/jgt.20415) is not an open target after Ivanov's counterexamples. The current note gives a uniform quantitative bound and exact optimization for this selector family, with its extra spectral guarantees. It does not claim that every prior construction fails to extend to all orders. In general, the full-deck Kelly–Ulam question is unchanged.

Audit: the residue stays below t and is stored at the top rather than at a port, preserving even symmetry and the duplicate-load characterization; the top set survives low-degree stripping; its last-clone deletion is impossible in one card since it starts at size four. The graph remains connected. Nonconsecutive lists are included in the template lower bound but the estimate does not address changing the selector, using several types of decorations, or permitting core cards in the overlap.
