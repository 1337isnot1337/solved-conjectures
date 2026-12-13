# Connector-bank prepacking for saturated BEC hubs

**Scope:** Exact-product packing for hosts satisfying the attached-island transfer, with arbitrary capped source. Direct written self-audit only. No independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Reserve the connectors before the large pieces

Let H and F both have order n and maximum degree at most a and b, with (a+1)(b+1)≤n+1. In an exceptional target set I, distinguish a connector set S. Suppose S can be partitioned into q nonempty banks S₁,…,S_q, each of order at most b+1 and with no target edges between different banks. Target edges within a bank are arbitrary. Partition I minus S into pieces V₁,…,Vₚ of order at most b+1, with no target edges between different pieces, but arbitrary target edges inside pieces. There is no maximum-degree restriction on the connector–piece interface beyond the original cap b. Let mᵢ be the number of distinct connector vertices adjacent to some vertex of Vᵢ. Assume p+q≤a, and that in some order of the pieces
~~~math
 |V_i|+\left\lfloor\frac{a m_i}{a-q-i+1}\right\rfloor\le b+1
 \qquad (1\le i\le p).
~~~
Then I has a legal prepacking for arbitrary H. The sufficient cost is based on the number of connector vertices a piece meets, not on their degrees into it.

By equitable coloring, reserve a disjoint independent source subsets of size b+1, truncating any full classes as needed. Use q distinct subsets for the q banks and map the vertices in each bank to arbitrary distinct labels of its subset. The images of each bank are independent in H, and there are no target edges between banks, so this prepack is legal. Fix it.

For Vᵢ let Xᵢ be the mᵢ source labels assigned to connector vertices adjacent to at least one vertex of Vᵢ. Across all remaining source subsets there are at most a mᵢ H-edges from Xᵢ, by the source degree bound. There are a−q−i+1 unused subsets. Choose one with at most the displayed floor of that many edges divided by their number, then delete all its vertices adjacent to Xᵢ. At most that many labels are deleted, so fill Vᵢ from the survivors. There is no edge conflict within Vᵢ or with the connector bank, and none with other pieces because those target edges do not exist. Iteration proves the lemma, without probability or a reverse-degree cap.

If mᵢ(q+i−1)<a−q−i+1, the floor is exactly mᵢ: the product condition leaves enough entire source classes that the cost of avoiding the interface is just one slot per incident hub. This integer refinement matters for near-full pieces.

Retaining the cut, core, and interface assumptions in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md), this legal prepack replaces the transfer's original prepacking step and proves full packing at the exact product. Apply the lemma after maximal source augmentation within its cap.

## Balanced equality with fully saturated connector hubs

Take even a=b, n=b²+2b, and r=floor(b^(1/3)). For each i=1,…,r take an original island which is a disjoint union of a large clique Lᵢ of size b+2−r and a small clique Sᵢ of size r−1. Between every pair j<i, take a distinct vertex of Sᵢ as its hub for j, and join the hub to all of Lⱼ. Each Sᵢ has enough hubs. Every such hub has degree exactly (r−2)+(b+2−r)=b, and every vertex of L₁ has degree exactly (b+1−r)+(r−1)=b. Later Lⱼ have degree b+1−j.

Use all small cliques as one connector bank S. Its size r(r−1) is at most b+1, and arbitrary edges inside S are allowed. There are p=r large pieces, and each meets at most r−1 connectors. In any order mᵢ(q+i−1)≤r(r−1)<b−r≤a−q−i+1 for large b, so the integral dismissal cost is at most r−1. This is precisely the size slack (b+1)−|Lᵢ|. The lemma therefore packs the exceptional graph for every source within cap a.

In the earlier [vanishing reverse-deficit theorem](bec-near-saturated-reverse-stars.md), using the individual L and S cliques as pieces, reversing any nonempty interface places a forward weight of b+2−r on a piece with slack r−1. That order cannot satisfy its size condition. Orienting every interface the other way gives some Rᵢ≥b+2−r and requires ε≤(r−2)/b, but p=2r≤ε a/8 would then be impossible. Thus the new proof reaches this fully saturated family through a different prepacking mechanism. This comparison concerns the specified decomposition, not all possible decompositions of the target.

Use the same core regular circulant of degree b−2 as in the [earlier star witness](bec-oriented-star-links.md#equality-witness-with-linear-degree-stars-between-pieces). Attach each nonsaturated island vertex to one distinct core vertex and leave saturated ones unattached. The cut maximum degree is one, no cap is exceeded, and the core has the required degrees and sparse neighborhoods. The island union has order r(b+1)=O(b^(4/3)), so the same centered cut error bound applies: the noncore terms cost O(b|I|) and the core spectral error is O(sqrt(b log n)) in adjacency norm. Their normalized sum is o(log⁻² n) on all eligible cuts. A b-regular source exists to attain exact degree product n+1; the conclusion holds for all capped sources.

## Audit

The integer budget counts distinct connector labels, so a label with arbitrarily many target attachments to the current piece is charged only through its H-degree across the unused classes. The proof does not assume that the source labels in distinct banks are mutually independent; legality there is ensured by the absence of target edges between banks. Likewise, no illegal interaction between distinct nonconnector pieces is possible. This method depends on the connector-bank decomposition and does not cover arbitrary large-piece-to-large-piece edges in that decomposition. It makes no unrestricted or priority claim.
