# Kelly–Ulam: first separating motif in the single-sign family

**2026-12-15.** Exact colored threshold, with an ordinary threshold within logarithmic additive error. A restricted result about the [orientation family](PAIR-ORIENTATION-CODES.md), not a reconstruction-conjecture resolution. Written proof and self-audit only; no independent review, formal verification, or priority claim.

## 1. Model and threshold

Use the single-selector case with m>=2 paired edge slots and the all-ones syndrome. In slot i the two endpoints p_i^0,p_i^1 are adjacent and have the same old color, unique to the slot. Each p_i^b is joined to marker w_i^b, and the three markers w_i^0,w_i^1,w_i^2 share a slot-specific marker color. The distinguished vertex a meets exactly p_i^(x_i) in each slot. For every tuple s in S_3^m there is a center q_s. Connector c_(s,i,j), of old color (i,j), joins q_s to marker w_i^(s_i(j)). The one selector v meets exactly the centers for which the permutation signs have even product. No other edges outside the fixed anchor A are used. All types (endpoint colors, marker colors, connector colors, center, selector, A) are disjoint.

**Claim.** The smallest colored induced motif whose count differs between an even and an odd orientation has order exactly 6m+3. In an ordinary realization using logarithmically many anchor vertices, the smallest separating ordinary induced motif has order between 6m+3 and 6m+3 ceil(log2(3m+1))+5.

## 2. Lower bound by local changes of variables

Partition induced vertex subsets by their roles: whether a and v appear, how many centers appear, and, for every slot, how many endpoints and markers occur and which connector input colors occur. These categories are invariant under the bijections below. Fix a slot i and compare orientations differing only in x_i. Except when a,v and a center are present, all counts are invariant:

- If a is absent, the changed edges do not occur.
- If v or all centers are absent, swap the slot endpoints and the markers 0 and 1. Relabel the center/connector tuple s by left-composition in coordinate i with that marker swap. This preserves every incidence in the selected subset; the only relation it could change is between the selector and a center, and that relation is not present.

When a,v and a center are present, counts in the stratum are still invariant on flipping x_i in any of these three situations:

1. **At most one endpoint in i.** With no endpoint, no change is needed. Otherwise send the displayed endpoint b to the other, and choose an even marker permutation sending b to 1-b. Rename all centers and connectors by left-composition with it. This preserves the selector's parity condition. For the inverse use the inverse permutation chosen at the other endpoint, which gives a bijection of the subsets.
2. **At most one marker in i.** Swap the two endpoints. If the displayed marker is 0 or 1, send it to the other by an even permutation, with the inverse chosen on the other marker. If the displayed marker is 2, or none is displayed, take the identity on markers. Rename centers and connectors by the resulting left-composition. The selected endpoint-to-marker adjacencies and nonadjacencies are preserved.
3. **Fewer than two distinct connector input colors in i.** Swap the endpoints and swap marker outputs 0 and 1. Let rho be a transposition of the three input positions that fixes the displayed connector input, if present. Relabel every selected center s in slot i by s_i -> (0 1) s_i rho, and send each selected connector to the connector with the same (i,j) at the transformed tuple. The left and right transpositions preserve the sign product, so the selector relation is preserved. Since rho fixes every displayed input j, a selected connector's marker neighbor is sent to precisely the swapped marker. The involution preserves every displayed center-to-connector incidence and nonincidence, even if several centers are selected.

The graph isomorphisms in these arguments are between the selected induced subgraphs; they need not extend to a full graph. If any slot lacks the necessary two endpoints, two markers, or two connector input colors, its stratum count for any motif is invariant under that slot's flip. On the other hand, the full colored graph isomorphisms implement every *even* vector of slot flips, by independently swapping 0 and 1 in the specified slots, and preserve every stratum under consideration. A function invariant under the even flips and under at least one individual flip is constant on all orientations. Thus each stratum of size below 6m+3 is constant: it is missing a, v or a center, or it cannot afford at least six vertices in every slot. Summing proves the colored lower bound. This also proves the ordinary lower bound by forgetting colors and summing the colored motif counts.

## 3. A colored witness attaining the threshold

Take a, v, one center q, and in each slot both endpoints, both markers 0 and 1, and the connectors with input colors 0 and 1 belonging to q. Require the edge v-q. In the motif, input connector 0 joins the marker attached to the endpoint adjacent to a, and input connector 1 joins the marker attached to the other endpoint. Include every other induced adjacency and nonadjacency of this pattern.

There is exactly one candidate vertex subset in an orientation: the endpoint adjacencies force the two chosen markers; the connector requirements force the center's permutation to send input 0 to x_i and input 1 to 1-x_i for every i. Each slot permutation is then fixed, as are its chosen connectors. The selected center is adjacent to v if and only if the orientation has even sign. The count, by induced subsets, is therefore one in the even orientation and zero in the odd orientation. No multiplication by automorphism counts is involved.

## 4. Logarithmic ordinary encoding and upper bound

Put t=ceil(log2(3m+1)). Use three disjoint anchor pools of t vertices each for endpoint, marker, and connector colors, plus two singleton anchors for the center and selector colors, and reserve a separately. Encode every old color in its pool by a distinct nonempty subset, joining each vertex of that color to the chosen subset of A. There are at most 3m colors in any pool. The variable a-edges are kept apart from all tags. Take A to be the complement of the three-armed tree on 3t+3 vertices with arms of lengths 1,2,3t-1 and a at the longest tip. This A is rigid.

Every non-A vertex appears in at most binom(t+1,2)+t triangles. Indeed the underlying outside graph is triangle-free, and each vertex sees at most t+1 A neighbors. Adjacent outside vertices have disjoint tags except for the endpoint pair within a slot, whose tag overlap is at most t; the variable edge to a never creates a shared tag on adjacent outside vertices. Meanwhile every surviving A vertex even in an A-deletion card has at least 3t-2 neighbors in A. Among any 3t-2 of these neighbors the nonedges form a forest, so at least (3t-3)(3t-4)/2 pairs are adjacent. This exceeds the outside bound for t>=3. Thus the high-triangle vertices separate A from the outside using the ordinary graph alone.

For the ordinary witness include all of A with the vertices of the colored witness. The extra tags cause no problem for the lower bound: every subset bijection used above fixes selected A vertices and preserves the old roles of the outside vertices, hence also preserves their anchor incidences. For the upper bound, an occurrence of this ordinary witness has all |A| high-triangle vertices of the witness mapped within A, because no outside vertex reaches the threshold even in the parent. Therefore it includes all of A and the rigid A determines its named anchors and a. The role tags then recover the colored witness pattern on the remaining vertices. Its count is again one versus zero. The witness order is (6m+3)+(3t+3)-1 = 6m+3t+5.

## Audit and source context

- A right multiplication changes the connector's output only by the intended left output swap whenever the input label is fixed. The relabeling in that case is a bijection on full tuple indices, so it preserves incidences and nonincidences for every simultaneously selected center and connector. The two transpositions are needed to preserve selector parity.
- In the sparse-endpoint and sparse-marker cases the even permutation can be chosen with the inverse rule on the image subset; this is what compares counts rather than only existence. Each bijection preserves all chosen role counts and color tags.
- The constructed ordinary upper bound is not claimed exact. The result concerns an explicit family, while [Cai–Fürer–Immerman](https://doi.org/10.1007/BF01305232), [Dell–Grohe–Rattan](https://arxiv.org/abs/1802.08876), and [Dufresne et al.](https://arxiv.org/html/2604.16567v1) give distinct prior contexts for sign symmetries, counting equivalences and graph invariants. No priority claim is made.
- The displayed witness is a proper induced graph of the host. Accordingly these examples do not give equal full decks, by ordinary double counting. They quantify the limit of a particular motif test and preserve the unrestricted conjecture's open status.

**Next question.** Can the local cancellation proof be transferred to a reconstruction criterion when the role colors themselves must be derived from low-order counts rather than built into a sign family?
