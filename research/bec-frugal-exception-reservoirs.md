# Frugal exception coloring for near-clique sources at exact BEC

**Scope:** Structured exact-product BEC theorem pairing a near-clique source with a small high-chromatic target exception. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Conditions

Use the degree regime, degree-centered upper cut condition, small exceptional order |E|=o(γ²n), final core condition and pointwise core-side attachment cap of the [weighted transfer](bec-weighted-core-interface.md). In the augmented source suppose there are disjoint reservoirs of sizes between a/2 and a+1, and every label belonging to a reservoir has at most θa source neighbors in the union of the other reservoirs. No within-reservoir condition is needed. Suppose F[E] admits a proper coloring, one reservoir per color, with maximum class size m=o(a). Assume moreover that each target of E has at most K neighbors in each one color class (a K-frugal coloring), with Kθ sufficiently small. Then H and F pack at exact product. Neither the number of colors nor K needs to be fixed.

The reservoirs follow naturally from the [near-clique obstruction lemma](bec-upper-cuts-triangle-concentration.md) when the augmented source is already known to have such a partition. Indeed, delete the o(n) labels whose cross-part degree exceeds θa for a suitably slowly vanishing θ, and discard parts that now have fewer than a/2 labels. All but o(n) labels remain: almost all were in parts of size (1−o(1))a, and discarding a formerly large depleted part charges a constant fraction of its original size to deleted labels. The surviving pieces have size at most a+1, hence number at least (1−o(1))n/(a+1)≥(1−o(1))b. Thus any fixed color budget (1−ν)b with ν>0 fits for sufficiently large n, provided the other coloring conditions hold. The theorem also accepts explicitly supplied reservoirs without an edit-distance assumption.

## Legal exceptional prepacking via random injections

Independently for each color i, uniformly inject its targets into reservoir R_i. Equivalently pad its slots with dummies and uniformly permute all labels of R_i. For each target edge uv from colors i,j and each source edge xy between R_i,R_j in the corresponding orientation, forbid the canonical two-assignment event u↦x and v↦y. Its probability is 1/(|R_i||R_j|)≤4/a². The usual lopsided graph for canonical injection events joins events that share a slot or label; this slightly enlarges the usual incompatible-assignment graph of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). To see the product version directly, force a canonical event in each independent reservoir by swapping each required label into its prescribed slot. This keeps the law uniform conditional on those assignments, by the uniform permutation symmetry on the remaining slots. A true event disjoint from the forced slots and labels stays true at each swap, since an overwritten unforced slot previously held a forced label. Thus avoidance of a family of nonneighbors is no more likely after forcing, which is the lopsided inequality needed. The same proof covers a canonical test event specifying any number of entries.

For each target slot u of color i, the full sum of bad-event probabilities using u is at most

~~~math
\frac{4K}{a^2}\sum_{j\ne i} e_H(R_i,R_j) \le 8K\theta.
~~~

Indeed u has at most K target neighbors in each class, and the reservoir's external source incidence count is at most (a+1)θa. Similarly for each source label x in R_i, the total bad-event probability using x is at most

~~~math
\frac{4K}{a^2}|V_i|\sum_{j\ne i}d_H(x,R_j)\le 8K\theta,
~~~

where V_i is the target color class and |V_i|≤a+1. Hence the neighbor sum for an atomic bad event is at most 32Kθ, summing over its two slots and labels. Take charges x_B=2Pr(B). With Kθ≤1/512 the neighboring charges sum to at most 1/8, and their complementary product is at least 1/2. The asymmetric lopsided local lemma gives positive probability of no bad event. Because the target coloring is proper, this is a legal prepack of the whole exception set.

## The same prepack has small weighted row loads

One cannot infer this just by an unconditioned union bound: the probability of no bad event can be small. Instead take a canonical test event T specifying r distinct entries. Its adjacent bad-event charges sum to at most 32rKθ, using the same slot and label bounds. The lopsided local lemma conditional bound gives

~~~math
\Pr(T\mid\text{no bad event})
\le \Pr(T)\prod_{B\sim T}(1-x_B)^{-1}
\le \Pr(T)\exp(64rK\theta).
~~~

For clarity, condition first on avoiding the nonneighbors of T, which by the forcing argument cannot raise Pr(T). Adding avoidance of its neighbors costs at most the reciprocal of the conditional avoidance probability of this second set. The standard local-lemma induction bounds each conditional bad-event probability in the chain by x_B, giving the product. For large a, x_B≤1/2, so the exponential bound follows.

Fix any source row w, whether or not it lies in a reservoir. Put r=⌊σa⌋+1≤a/4 for the small weighted-transfer constant σ. If r of its neighbors are booked, choose these labels in at most binomial(a,r) ways. Each can appear in at most m actual target slots in its assigned color, so there are at most m^r test patterns per choice; incompatible patterns may be discarded. A specified compatible pattern has unconditioned probability at most (4/a)^r, because each within-reservoir falling factorial uses at most r factors and the reservoir has at least a/2 labels. The conditional failure probability for w is therefore at most

~~~math
\left(\frac{4e m\exp(64K\theta)}{r}\right)^r .
~~~

This is exp(−Ω(a)) for sufficiently large n since m=o(a). Union bounding over all n source rows succeeds since a≥log^14 n. Thus some legal prepack has at most σa prepacked neighbors per row. Individual target weights into the core are at most b, giving σab weighted load. The weighted transfer now finishes.

### Isolated full cliques do not consume the frugal color budget

In the near-clique reservoir corollary, the exceptional set may additionally contain isolated K_(b+1) components. Pack these first using disjoint full equitable independent source classes: Hajnal–Szemerédi gives a+1 equitable classes, and the degree-product lower bound on n supplies at least a classes of size b+1 or larger. There are at most |E|/(b+1)=o(a) such components. Their target vertices have no outside edges, so the resulting legal bookings contribute zero weight into the final core and impose no restrictions on the remaining exceptional colors. Delete their o(n) source labels when constructing the near-clique reservoirs. The same depletion argument leaves (1−o(1))b reservoirs and retains the external-degree bound, so a fixed color deficit for the remaining exception still suffices.

## Equality witness with growing chromatic number and impossible raw greedy order

Let even a=b, n=b²+2b, and r=⌊b^(1/6)⌋. In the target make r exceptional blocks, each the complete multipartite graph with b/2+1 two-vertex parts. Every vertex has degree b there. Delete one edge per block (between distinct parts), and give its two endpoints separate edges to distinct bulk core vertices, restoring degree b. Distinct blocks use distinct core endpoints. Use a (b−2)-regular spectral circulant on the bulk. The core attachment cap holds, and the spectral and exceptional-edge perturbation checks are as in the [earlier witnesses](bec-ordered-multipartite-islands.md), since |E|=O(rb). Each exceptional block has chromatic number at least b/2: an independent set cannot meet two old parts except by using only the one removed edge, so its size remains at most two. The obvious coloring synchronizes parts across blocks, uses b/2+1 colors, has m=2r=o(a), and is 2-frugal.

As source start with b disjoint full K_(b+1) components and one K_b. On the full cliques arrange a cycle of 2-switches: for each adjacent pair choose one internal edge from each endpoint clique (distinct endpoints for the two incident switches in a clique), delete them and replace them with two matching cross edges between those cliques. This leaves all degrees unchanged. Each full reservoir has maximum cross degree one. The source is already maximal within cap a: the only deficient vertices are the vertices of the K_b, already adjacent. It supplies b reservoirs and θ=1/a.

Both caps are attained, with degree product n+1. The bounded-chromatic exception transfer does not cover this family. Also any greedy order of the full E has last vertex with at least b−1 earlier exceptional neighbors, and |E|≫b forces its raw pool lower bound n−|E|+1−a(b−1) to be negative. Hence the [reciprocal pool criterion](bec-reciprocal-prepacking-budget.md) cannot certify this decomposition in any order. The frugal proof needs neither of those mechanisms.

**Audit and provenance.** Both kinds of lopsided dependencies are charged, and the conditional rather than unconditioned weighted row bound is essential. The source clustering is only a sufficient way to obtain reservoirs; near-clique sources alone do not guarantee the required frugal target coloring with a color-count deficit. The final step is the prior weighted transfer using [Kim–Liu](https://arxiv.org/html/2612.10346v1). Their asymptotic result and the sufficiently large bounded-cap results do not decide unrestricted exact BEC. No priority claim is made.
