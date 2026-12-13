# Color-layer prepacking for exact BEC

**Scope:** Structured exact-product BEC result for arbitrary capped source. A small exceptional subgraph may be any bounded-chromatic graph, with dense links, unbounded component order, and no prescribed decomposition into small islands. No independent mathematical review, formal verification, priority claim, or solution of unrestricted BEC.

## Theorem

Use the degree regime, centered upper-cut estimate and final sparse-neighborhood assumptions of the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md). Let the exceptional set E have order o(γ²n), with every core vertex adjacent to at most σb vertices of E, for the small fixed σ in the [weighted transfer](bec-weighted-core-interface.md). Suppose F[E] has chromatic number at most a fixed k. Then H and F pack at exact degree product. There is no restriction on the order of a color class other than the bound on |E|, on the attachment degree of an exceptional vertex, or on the number of neighbors in earlier color classes.

## Separate reserves for all future targets

Augment the source H as before and fix any proper target coloring of E with colors 1,…,k. Book the color classes successively. Within a class use a deterministic vertex order, checking legality only against the actual blue edges to already booked classes. For each future target v let Q(v) be the set of all source labels with no source edge to any label used at an already booked neighbor of v. Used labels are **not** removed from Q(v); they are removed separately when it is used as a sampling pool. Initially every Q(v) has size n.

Assume that at the start of a color all unbooked targets have |Q(v)|≥βn. To book a target of this color, sample uniformly from its Q(v) after deleting all used labels. There are at least βn−|E|≥βn/2 choices. Since the current class is independent in the target, its Q sets do not change during the stage. In particular all current sampling pools have this lower bound; no ongoing reserve of a future target is needed to sample the current class.

Fix a vertex v of a strictly later color and track M=|Q(v)| throughout the stage. Only the slots adjacent to v can shrink M, and there are at most b of them. At each such step the actual pool may depend on the entire history and on the slot being filled, but its size is at least βn/2. The expected reduction of M is at most 2aM/(βn), since each of the M surviving labels has at most a neighbors in that pool. The absolute reduction is at most a.

After t marked steps rescale M by dividing by λ^t with λ=1−2a/(βn). This gives a submartingale with respect to the full chronological exposure. Nonmarked steps have increment zero. Over at most b marked steps the factor λ^t is at least exp(−4/β) for large n, and the absolute increment of the rescaled process at a marked step is bounded by exp(4/β)(a+2a/β). Thus the sum of squared increment bounds is O_β(ba²), regardless of the size of the color class. Azuma's lower-tail estimate shows that

~~~math
\Pr\bigl[|Q(v)|<\tfrac12\beta e^{-4/\beta}n
 \;\bigm|\;\text{history at stage start}\bigr]
\le \exp(-c_\beta n^2/(ba^2)) \le \exp(-c_\beta b).
~~~

Use β_0=1 and β_{j+1}=β_j exp(−4/β_j)/2. Stop if any future reserve falls below the next threshold at a stage boundary. The union bound over all at most kn stage–vertex pairs tends to zero. The capped-degree regime guarantees b is much larger than log n. On a successful run all placements are legal: each edge of F[E] joins different colors and is checked at its later endpoint. No marks from earlier classes are discarded; their effect is already present in the initial Q(v) at the current stage.

## Control the weighted source rows

On any nonaborted prefix the current sampling pool has size at least β_k n/2. For each fixed source row x, at a sampling step the conditional chance of choosing a neighbor of x is at most 2a/(β_k n). After an abort take the remaining indicators to be zero. The exponential moment at exponent 1 for the number of selected neighbors is at most exp(2(e−1)a|E|/(β_k n))=exp(o(a)). Therefore with probability tending to one all source rows have at most σa selected neighbors. This holds on the same probability space as survival of all color stages, so a complete legal prepack with this property exists. Every exceptional image has weight at most b into the core, giving the required weighted bound σab. The weighted transfer gives the desired full packing.

## Exact equality with dense links

Let s be large and even, let ℓ=⌊s/100⌋, and take even a=b=3s+2ℓ+2 and n=b²+2b. Use r=⌊b^(1/6)⌋ cyclically ordered exceptional groups, each a complete four-partite graph with s targets of each color. Between consecutive groups link color c to color c+1 mod 4 by ℓ edge-disjoint perfect matchings, e.g. ℓ distinct shifts on the s coordinates. This is globally properly four-colored, and every exceptional vertex has exactly 2ℓ external neighbors in the other groups. Give each exceptional vertex two distinct core attachments, with all core endpoints distinct. It then has total degree b, and each core vertex sees at most one exceptional vertex. The final exceptional size is O(rb), but each global color class has rs≫b vertices. In every order of the displayed groups the last incurs 2ℓ neighbors in earlier groups, a fixed positive fraction of b, far above the small backward cap used in the [multipartite-island reserve proof](bec-ordered-multipartite-islands.md). The density inside an exceptional neighborhood is at least 3s² divided by the binomial coefficient b choose 2, which tends to a constant greater than one half.

Give the core a (b−2)-regular spectral circulant as in the earlier exact-product witnesses. The centered cut calculation changes by O(b|E|) for exceptional edges and degree correction and by relative O(|E|/n) for the change in the core mean. The normalized spectral and exceptional errors on eligible cuts are O(√(b log n)/(bγ²)) and O(|E|/(γ⁴n)); both are o(γ²). The final core has sparse neighborhoods. With a b-regular source the exact product n+1 is attained; the proof works for arbitrary capped source.

**Audit and attribution.** The improvement over the earlier part-by-part argument is tracking a separate reserve for each future target's actual neighborhood. At most b deterministic slots in a color stage are marked for a given reserve even if that color class is much larger than b. This is why neither a part-size cap nor an inter-block degree cap is needed. The constants deteriorate with k and the stated proof assumes k is fixed. The final core/cut hypotheses and pointwise core-side attachment cap are not removed. Completion follows the prior weighted transfer built on [Kim–Liu](https://arxiv.org/html/2612.10346v1); their asymptotic and sufficiently large bounded-cap theorems do not settle unrestricted exact BEC, and Kun's reported exact large-order announcement is not treated as a verified manuscript.
