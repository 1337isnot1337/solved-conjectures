# Joint block coloring and prepacking for near-clique BEC sources

**Scope:** Structured exact-product BEC theorem. Small exceptional blocks need only local independent groups and a sparse cross-block degree cap; no preassigned global coloring or frugality bound is required. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Statement

Assume the degree, original-target cut, final core and core-side attachment hypotheses of the [weighted exception transfer](bec-weighted-core-interface.md), with exceptional order |E|=o(γ²n). Fix constants c>0 and a positive integer s. In the augmented source choose k≥cb disjoint reservoirs, each of size between a/2 and a+1. Each label in a reservoir has at most θa source neighbors in all other selected reservoirs. Partition E into r=o(a) blocks. Within each block, partition the targets into at most k independent groups of size at most s; no restriction is needed on edges between different groups of that block. Every exceptional target has at most δb neighbors outside its own block **within E**. If δ and θ are sufficiently small in terms of s and c, the graphs pack at exact product.

## Random block and bank assignments

Independently in each block, uniformly inject its groups into the k reservoir colors. Order the members of each target group deterministically, using position indices 1,…,s. In each reservoir independently uniformly inject the sr bank positions (block, position index) into its source labels. There are enough labels since sr=o(a). A target of index j in a group assigned color i uses the source label at position (its block,j) in reservoir i. This mapping is injective by the two injection properties. Within a group the target has no edge. Between groups of the same block the colors differ.

Forbid two kinds of canonical events:
1. A cross-block target edge has both groups assigned the same color. Each particular common color specifies a two-entry event of probability 1/k².
2. A target edge between different groups receives distinct colors c,d whose two block-bank positions hold the endpoints of a source edge xy across R_c,R_d. For fixed c,d,x,y this specifies four entries, two color assignments and two bank labels. Its probability is at most 8/(k²a²), since the color factor is at most 1/[k(k−1)] and the bank labels come from different independent reservoirs.

If no bad event occurs, the prepack is legal. As in the [frugal reservoir theorem](bec-frugal-exception-reservoirs.md), use the lopsided graph that links canonical events sharing a slot or a label **within the same injection**. Forcing prescribed entries by swaps in the independent padded permutations preserves any initially true disjoint event and gives the conditional uniform law, so the canonical negative dependency and its test-event version apply. This is the random-injection framework of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63).

## Lopsided bounds

The following charges bound the sum of probabilities of atomic events touching a given slot or label. Constants depend only on s and c.

- A color group slot has at most sδb cross-block incidences, costing at most sδb/k for type 1. A fixed color label in one block sees at most skδb cross-block incidences, each costing 1/k² when pinned to that label. Thus both type-1 charges are O(δ).
- A group slot has at most sb total target incidences. For each, summing type 2 over all ordered distinct reservoir pairs costs O(θ/k): the ordered total source edges across the k reservoirs is at most k(a+1)θa, and the event probability is at most 8/(k²a²). Thus its type-2 charge is O(θ).
- For one color label in one block there are at most skb target incidences at that block. Holding its reservoir color c fixed gives sum of probabilities O(θ/k²) per incidence, since the source edges from R_c to the other reservoirs number at most (a+1)θa. The total is O(θ). A given bank slot specifies a reservoir and block, and every event using it also uses that color label in that block, so its charge is no larger.
- A fixed source label x in reservoir c appears only in type 2. Across at most |E|b oriented target incidences, the cost per incidence with its chosen endpoint forced to x is O(θ/(k²a)), since x has at most θa cross-reservoir neighbors. Thus its total charge is O(θ |E|/(ab))=o(θ).

An atomic event uses at most eight slot/label coordinates. These bounds give it neighboring probability mass O(δ+θ); taking charges twice the event probabilities satisfies the local lemma when δ and θ are small. In particular the event of avoiding all atomic conflicts has positive probability.

## Weighted occupancy after conditioning

A canonical test specifying h bank entries has neighboring charge O(hθ), by the two bank bounds above (type 1 uses only color coordinates). The conditional local-lemma estimate, proved by the avoidance product in the earlier frugal argument, inflates its unconditioned probability by at most exp(O(hθ)). For any source row x take h=⌊σa⌋+1≤a/4. If at least h source neighbors of x are booked, some h of its neighbors occupy bank positions, even if one ignores all choices of block colors. Choose those labels in at most binomial(a,h) ways, and specify at most (sr)^h possible bank positions for them. Each compatible pattern has unconditioned probability at most (4/a)^h by the falling factorials of the independent reservoir permutations. Thus, conditional on legality, this row fails with probability at most

~~~math
\left(\frac{4 e s r\exp(O(\theta))}{h}\right)^h .
~~~

Since r=o(a), this is exp(−Ω(a)) for large n and the union bound over n rows holds. Some legal prepack therefore has at most σa chosen neighbors in every source row. Each booked target weight into the core is at most b, so the weighted row cap follows, and the earlier transfer completes the packing. This does not depend on a guarantee that the eventual color assignment is frugal.

## Spillover into unused reservoirs

The bank theorem can also handle a separate spill set S inside the exception, allowing arbitrary edges from S back to the banked blocks. More precisely, apply the block hypotheses only to E minus S. Suppose there is a fresh source set W, disjoint from all bank reservoirs, of size at least ζn for fixed ζ>0. Require each label in a bank reservoir to have at most θ'a source neighbors in W, with θ' sufficiently small in terms of ζ. Suppose S has an order in which each target has at most κb earlier neighbors in S, for θ'+κ≤ζ/4.

First apply the local lemma and conditional occupancy proof to E minus S, using row threshold σa/2. Book S in its given order from W. A target in S may have all b neighbors already in the banked blocks, but their source labels together prohibit at most bθ'a labels in W. Earlier S-neighbors forbid at most κab more, and used labels from W cost |S|=o(n). The available pool is at least ζn/2. Sampling uniformly at each step gives for each source row a conditional hit probability at most 2a/(ζn); the same exponential-moment argument as in [reciprocal prepacking](bec-reciprocal-prepacking-budget.md) adds at most σa/2 booked neighbors in all rows simultaneously with positive probability. Applying the weighted transfer to all of E then completes the packing.

For near-clique sources with a fixed positive fraction of reservoirs left unused, their union supplies such a W. In particular, one can move high-cross-degree seed vertices or extra vertices from a large part into S, and then use even singleton groups in the trimmed blocks when these fit in k colors. This requires low backward degree **among the spill targets only**, not into the rest of the exception. The canonical peeling estimates do not yet guarantee that property of S.

## Example and limits

At balanced equality let even a=b and n=b²+2b. For a small fixed δ choose ℓ=⌊δb/4⌋, and r=⌊b^(1/6)⌋. Each exceptional block is complete multipartite with b/2−ℓ parts of size two. Link successive blocks around a cycle by ℓ disjoint perfect matchings per adjacent pair. Give every exceptional target two distinct bulk attachments, using distinct bulk endpoints. The internal degree is b−2ℓ−2, the cross-block degree is 2ℓ, and the full degree is b. Take a (b−2)-regular spectral circulant on the bulk. The weighted-transfer core assumptions and centered upper-cut estimate follow by the same spectral and O(b|E|) cut perturbation bounds as in the [linked-island witnesses](bec-ordered-multipartite-islands.md). The number of local groups grows with b, and their global proper coloring is obtained by the joint argument rather than imposed in the input.

For source reservoirs take b cliques of order b+1, plus a separate K_b to complete n. In each full clique remove a 2t-regular circulant and link the reservoir cliques cyclically by t disjoint perfect matchings per adjacent pair, for t a sufficiently small fixed fraction of b. The source caps and actual degrees are preserved, the only deficient vertices form the remaining K_b, and the reservoir cross degree is 2t. Thus it is an augmented source satisfying the stated reservoir conditions with k=b and θ=2t/b. The exceptional chromatic number is linear in b, and any choice of labels consumes only o(a) bank positions per reservoir.

The method does not supply the local groups, and it still assumes a uniform small cross-block degree inside E. The [canonical peeling](bec-canonical-dense-neighborhood-peeling.md) by itself supplies only an average boundary bound and includes promoted vertices, so not all of it is covered. The completion inherits the weighted transfer and [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1); no claim about unrestricted BEC or priority is made.
