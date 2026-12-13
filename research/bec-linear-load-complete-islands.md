# A linear weighted-load regime for complete BEC island quotients

**Scope:** A quantitative extension of the random-helper prepacking lemma and an exact-product host consequence, conditional on the same cut, core and interface assumptions. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Linear loads in the random-helper theorem

Use the notation of the [random-helper prepacking theorem](bec-randomized-local-helper-selection.md), including 4p≤a, the piece size bounds |Vᵢ|≤b+1−32Dᵢ, and the condition maxᵢ (Qᵢ/Dᵢ) log(2p)=o(b) over positive Dᵢ. Replace D=o(b) by the quantitative hypothesis D≤b/2048. Then the same conclusion holds. Here Dᵢ is the sum of the per-neighbor maximum cross-degrees over pieces earlier than i, and D is its maximum.

Only two uses of D=o(b) in the previous proof need modification.

1. **Eligible-set density.** The three losses from earlier conflict, the current helpers and their neighborhoods, and all earlier used helpers have sum at most aD+32(a+1)D+32pD. This is bounded by 41(a+1)D since 4p≤a. From n≥(a+1)(b+1)−1≥(a+1)b, the total new loss is at most (41/2048)n. Adding the other losses n/4+n/2+n/100 leaves more than n/5 eligible labels. Hence conditional mean increments are still at most 5wᵢⱼ, uniformly before an abort.
2. **First-overload tail and Hall.** The drift bound in the exponential estimate is at most 160(e−1)DDᵢ<bDᵢ/2 because 160(e−1)/2048<1/2. Thus the tail exp(−bDᵢ/(200Qᵢ)) and its union bound are unchanged. In the nongreedy Hall case the remaining square board has order M>Q−b/8≥b+1−64D−b/8>b/4, so the same defect criterion works. The argument still uses the 32Dᵢ bound for bad rows and columns and requires no independence of successive draws.

This proves the quantitative form. Under the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md), use the prepacking on the maximally augmented source and then apply the post-prepacking transfer.

## Equality with linear inter-island degree at every island vertex

Take even a=b, n=b²+2b, r=floor(b^(2/3)), and t=floor(b/20). Fix a positive constant α<min(1/4096,θ/128), where θ is a sufficiently small cut-interface constant from the transfer. Put k=floor(αb/(r−1)), δ=k(r−1), and s=64δ. For large b, k tends to infinity and δ=(α+o(1))b. Let each of the r original islands consist of two disjoint clique pieces of orders b+1−s and t+s. Between every pair of original islands join corresponding pieces by a k-regular simple bipartite graph; this exists by taking k distinct cyclic offsets between the two copies of each side. The two piece quotients are complete, with weight k on every edge. Every island vertex has exactly δ neighbors in other original islands.

In any order D=δ, and for each i with predecessors Qᵢ/Dᵢ≤r−1 since Dᵢ≥k and every predecessor has at most r−1 successors. Therefore the logarithmic condition holds. The larger pieces have slack s≥32Dᵢ, and the smaller ones satisfy the bound for large b. Conversely D=(α+o(1))b in every order, since the last piece in either quotient copy has all r−1 weighted neighbors earlier. Thus the preceding D=o(b) theorem cannot certify this family for any order.

For h=s−δ=63δ, attach each island vertex to h core vertices by shifted injections, and let the core be a circulant of degree d, the largest even integer at most b−h, as in the [balanced witness](bec-balanced-clique-piece-slack.md#transfer-and-an-exact-degree-witness). Both directions of the core–island cut have maximum degree at most h<θb, and every larger clique vertex has total degree b−s+δ+h=b. The smaller clique vertices obey b, as do the core vertices because d+h≤b. The core has d≥b/2 and nontrivial eigenvalues O(sqrt(b log n)) by the same sampling argument. Its neighborhoods are sparse by mixing, which only needs d of order b, not d/b→1. The island union has L=r(b+1+t)=O(b^(5/3))=o(n/log⁶ n), so the previous centered cut discrepancy estimate remains valid: the noncore terms cost O(bL), and the normalized discrepancy is O(log²n sqrt(log n/b)+L log⁴n/n)=o(log⁻² n). Hence the full host theorem applies.

An a-regular source attains the upper degree cap, so the actual degree product is n+1. The result packs every capped source against these targets. It handles a dense quotient with growing cross-degree per pair and positive linear total inter-island degree, rather than the bounded-per-pair and sublinear-total witness in the earlier note.

## Audit

The constant calculation reserves more than n/5 eligible labels, not just a positive density; this is necessary to retain the same conditional mean. Also checked the Hall square-size calculation, the independence from any particular order of the witness's linear backward maximum, simple regular cross-links, the exact target degrees, and the centered-cut normalization. The proof does not cover linear backward degree with arbitrary coefficient and does not remove the transfer's low-attachment or core hypotheses. No independent review or priority claim is made.
