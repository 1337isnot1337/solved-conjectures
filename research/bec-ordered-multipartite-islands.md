# Ordered multipartite islands at exact BEC product

**Scope:** Structured exact-product BEC theorem for arbitrary capped source. This replaces equitable-class assignments of exceptional pieces by a stochastic reserve for several independent parts. Direct written self-audit; no independent mathematical review, formal verification, or priority claim. Unrestricted BEC is open.

## Theorem

Keep the degree regime, full-target centered upper-cut condition, and final sparse-neighborhood core hypothesis of the [weighted transfer](bec-weighted-core-interface.md). Fix a positive integer k. Suppose the exceptional set E has order o(γ²n), and every remaining core vertex has at most σb neighbors in E, where σ is sufficiently small for the transfer. Suppose E is partitioned into ordered blocks, each with at most k independent parts of size at most b. There is no restriction on edges between the parts within one block. Assume each vertex of a block has at most κb neighbors in the union of earlier blocks, for a sufficiently small positive constant κ depending on k. There is **no** cap below b on attachment degree from an individual exceptional vertex into the core. Then the graphs pack at exact product.

## Sampling one block

Augment the source within cap a as before. Handle blocks in order, and parts in order within each block. Strengthen the requirement within a block by forbidding any source edge between the labels used by different parts. No prohibition between two labels in the same part is needed. In addition, every placement must respect actual target edges to the previously booked blocks.

At the start of a part let Q be the set of all n source labels with no source neighbor among the labels chosen for the earlier parts **of this block**. For the first part take Q to be all labels. If |Q|≥βn, choose a label for each slot uniformly from Q, deleting used labels and those forbidden by actual links to earlier blocks. At most |E|=o(n) labels are used, and at most aκb≤κn are forbidden by those links. Thus each sampling pool in this part has size at least βn/2, provided κ≤β/4 and n is large. The pool still uses the **same** Q throughout the part; the next reserve is computed separately so that edges within a source image of one independent part need not be avoided.

Write M_t for the number of labels in Q that have no source neighbor among the first t selections of this part. A newly sampled label removes at most a labels. Conditional on the past, the expected number removed is at most 2a M_t/(βn): for each of the M_t still eligible labels there are at most a neighbors in the sampling pool, and the pool has size at least βn/2. This does not use independence of the successive pools. Consequently, with λ=1−2a/(βn), the process M_t/λ^t is a submartingale. For t≤b and large n, λ^t≥exp(−4/β), using ab≤n, and its one-step change in absolute value is at most exp(4/β)(a+2a/β). Azuma's lower-tail inequality for submartingales gives

~~~math
\Pr[M_{|\mathrm{part}|}<\tfrac12\beta e^{-4/\beta}n
       \mid \text{history at its start}]
\le \exp(-c_\beta n^2/(ba^2))
\le \exp(-c_\beta b)
~~~

for some c_β>0 depending only on β. In fact M_0=|Q|≥βn, and the bad event forces the normalized submartingale below βn/2. The zero-length part is immediate. The final M_t is the next Q size. Start with β_0=1 and use β_{i+1}=β_i exp(−4/β_i)/2 for i<k. Choosing κ≤β_k/8 suffices throughout. Check the current reserve after each part, stopping the entire random process on failure. There are at most n nonempty parts, hence with probability tending to one the process books every block. It fulfills source injectivity, actual inter-block restrictions, and the stronger within-block restrictions.

## Weighted completion

Fix any source row x. At each of the |E| sampling slots, conditional on the complete past, the probability of choosing a neighbor of x is at most 2a/(β_k n). After an aborted process regard the remaining slots as zero indicators. The conditional exponential moment at exponent 1 is at most exp(2(e−1)a|E|/(β_k n))=exp(o(a)). The probability that x has more than σa chosen neighbors is exp(−σa+o(a)); the sum over all n rows tends to zero. This high-probability event and the no-abort event can hold in the same run. A chosen neighbor contributes weight at most b, so the weighted row cap σab follows with no restriction on the individual attachment degrees. The column cap was assumed. Apply the weighted transfer directly on the completed exceptional prepack. The centered cuts are in the original target; neither prepacking nor the proof of the drift asserts a separate cut property inside the exceptional blocks.

## Balanced equality example with dense neighborhoods and linked blocks

Take even s, b=a=3s+4, n=b²+2b, r=⌊b^(1/6)⌋. Use r exceptional blocks with four independent parts of size s each and every edge between distinct parts. Link successive blocks cyclically by one perfect matching between the complete vertex sets of successive blocks. Each exceptional vertex receives two inter-block neighbors and two distinct core neighbors, with all core endpoints of these attachments distinct. Its total degree is 3s+4=b. The exceptional order is O(rb), and every core column sees at most one exceptional neighbor. The backward cap is 2 in any block order. Yet the neighborhood of every exceptional vertex has density tending to 2/3 because the three other parts in its block induce a balanced complete tripartite graph. Each block exceeds b+1 for large s and there are edges between blocks, so neither the universal sparse-neighborhood condition nor the earlier independent-piece prepacking applies to this decomposition.

Put a (b−2)-regular spectral circulant on the final core as in the [prior construction](bec-saturated-bootstrap-columns.md). Its centered norm is O(√(b log n)). The exceptional modifications cost O(b|E|) in the unnormalized cut, and the core-size adjustment is O(|E|/n) in relative units. On eligible cuts, the normalized errors are O(√(b log n)/(bγ²)) and O(|E|/(γ⁴n)), both o(γ²). Core neighborhoods have density o(1), even before deleting exceptional adjacencies. With an a-regular source the exact product n+1 is attained. The same theorem also treats isolated full K_(b,b) blocks as two-part exceptional sets; it does not preserve a previously assigned seed class or any designated missing slot.

**Audit and limits.** The bound on each current-part sampling pool uses the reserve fixed at its start, rather than the shrinking next-part reserve. Rescaling uses a predictable deterministic factor within a given part. Stopping avoids making claims about sampling from a failed block, and the weighted estimate applies to the same successful realization. k is a fixed structural parameter; no guarantee is given with k growing arbitrarily or large links back into earlier blocks. The completion depends on the earlier legal-board proof and [Kim–Liu](https://arxiv.org/html/2612.10346v1). The latter proves asymptotic BEC and the sufficiently large bounded-cap case, and reports Kun's earlier exact large-order announcement without a verified proof manuscript.
