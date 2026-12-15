# Kelly–Ulam: exponential size bound for named root-deletion agreement

**2026-12-15.** Addresses whether the [k-shared-card parity family](MULTIROOT-PARITY-EXACT-OVERLAP.md) can be made much smaller without changing its mechanism. This is a restricted obstruction to a *named* root-deletion agreement, not a bound on arbitrary collections of common uncolored cards. Direct written proof and audit; no general resolution, independent review, formal verification or priority claim.

## Setting and bound

Let G and H each have k≥3 marked, individually named root vertices and m unmarked core vertices. Assume that after deleting any one named root i, there is a graph isomorphism that fixes the identities of the other named roots and takes core to core. Isomorphisms for different i need not be compatible on the core. Suppose both induced cores have maximum degree at most Δ≥1.

If any ordinary induced count distinguishes G and H on at most k+q vertices, where q≥1, then

    m Δ^(q−1) ≥ 2^(k−1).

In particular a constant-size overhead q above k requires exponentially many core vertices when the core degree is bounded or at most polynomial in k. For q=3 and Δ=k one obtains m≥2^(k−1)/k². This rules out compressing the previous 2^k-vertex core to polynomial order while preserving the named matching hypothesis and first discrepancy at k+3. It does not rule out families with root permutations in their deletion isomorphisms or with later separators.

## Profile trades

Fix a connected simple labeled graph F on l core positions. For each ordered injective induced copy of F in a core, record one profile column per root: its vector of l adjacency bits to those positions. Let P_G and P_H be the integer arrays counting these profiles, each with k coordinates whose alphabet is the set of binary l-vectors. For any i, sum over coordinate i. The resulting marginal only refers to the surviving roots, so the assumed deletion isomorphism makes the two marginals equal. Thus P=P_G−P_H has zero sum on each coordinate line with every other coordinate fixed.

For any nonzero integer array of this kind on a product of k finite alphabets, the support has size at least 2^k and its positive and negative volumes are each at least 2^(k−1). Proof by induction: slice on one coordinate. Every nonzero slice has the same zero-line-sum property in the remaining coordinates, and at least two slices are nonzero since their pointwise sum is zero. The base case k=1 is the elementary zero-sum vector bound (or start with a nonzero scalar in dimension zero for support). At equality in support the nonzero slices are exactly two and opposite, so induction shows the support is a product of pairs and the entries alternate with a common magnitude. At equality in volume the magnitudes must all be one. This is the familiar minimal alternating box argument for trades; it does not require the arrays themselves to be 0/1.

If some connected F has a nonzero trade, P_G has at least 2^(k−1) copies in total, and so does P_H. But the number of ordered injective induced copies of a connected F is at most m Δ^(l−1): fix a spanning tree of F, choose the image of its root, and extend one tree edge at a time. Allowing repeated images and ignoring all extra adjacency/nonadjacency restrictions only increases this upper bound.

## Why a connected core test suffices

Any parent subset omitting a named root gives the same multiset of uncolored induced types in G and H when grouped by its exact root subset: choose one omitted root and use its isomorphism. Thus a distinguishing count on ≤k+q vertices requires a difference among subsets containing all k roots and at most q core vertices. The induced graph on the roots already agrees, since each root pair survives at least one deletion for k≥3. Color each core vertex by its complete binary adjacency mask to the k roots. If all colored induced core counts of order at most q agree, then the full-root subsets agree as well, since one can recover each parent pattern by appending the identical root graph to the colored core pattern.

If the colored induced counts of *connected* graphs through q agree, then all colored induced counts through q agree. Here is a proof that does not assume the patterns have unique colorings. For any connected colored pattern on at most q vertices, its color-preserving homomorphisms have connected induced image, so their count is recovered by summing over connected colored induced image types of size at most q, weighted by the number of onto maps. Homomorphism counts for arbitrary patterns of this size follow by multiplying the counts for their connected components (overlap of component images is allowed). The usual partition of a map by equal-image blocks gives injective homomorphism counts by induction on order; only monochromatic blocks may be identified, and loops contribute zero. Finally inclusion–exclusion over extra edges recovers induced injective counts, and hence unlabeled induced counts. Therefore a parent distinction forces some connected colored core count to differ with l≤q. Label its l positions; this gives a nonzero profile trade for its underlying F. Combining with the spanning-tree upper bound proves the result.

## Corollary for cores with bounded components

If every core component in either parent has at most b vertices and

    m Δ^(b−1) < 2^(k−1),

then the parents are isomorphic by an isomorphism fixing all named roots. Indeed the trade bound rules out differences in all connected colored induced counts through b. These determine the multiset of colored components: descend in order, subtracting contributions from already determined larger components, since any connected motif is contained in a single component. Match the colored cores and append the fixed root graph. This corollary uses the full mask colors conceptually; it does not claim an ordinary deck labels roots or supplies those colors.

## Attribution and checks

See [Potapov, Multidimensional Latin bitrades](https://old.math.nsc.ru/~potapov/SMJ13.pdf) for the related minimal 2^k support result in the Hamming-graph setting. The proof here is the elementary integer-array version and uses it on ordered core motif profiles; it does not assume the profile arrays are Latin bitrades. For the hom-count framework and connected-pattern context see [Dell, Grohe and Rattan](https://arxiv.org/abs/1802.08876). The spanning-tree bound is explicitly for labeled copies, avoiding a hidden automorphism factor. The crucial marginal hypothesis fixes the names of the surviving roots, a condition substantially stronger than uncolored multiset overlap. Next: quantify how much the exponential obstruction survives when the deleted cards allow consistent permutations of root names instead of fixing them.
