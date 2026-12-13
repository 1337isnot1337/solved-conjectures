# Exact BEC for linked near-full clique exceptions

**Scope:** Structured exact-product BEC theorem against arbitrary capped source. Near-full actual clique atoms need no deficit in the number of source colors. The exceptional part has no additional spill in this theorem. Direct written self-audit, no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Statement

Use the degree regime, original-target degree-centered upper-cut hypothesis and positive fraction of degree-at-least-b/2 targets of the [canonical exception reduction](bec-canonical-dense-neighborhood-peeling.md). Fix a nonnegative integer L. Suppose an exceptional set E of order o(γ²n) contains every tight-clustered target of that reduction, leaves at most the stipulated τb exceptional neighbors at each core column, and admits a partition into target cliques P_i with sizes between b+1−L and b+1. There is no restriction on which pairs of cliques are linked. Every vertex of E automatically has at most L neighbors outside its own clique, by degree cap. Then the graphs pack at exact BEC product for all large n.

## Choose clean equitable classes even with a few extreme source labels

Suppose there is an infinite nonpacking sequence satisfying the assumptions. The [source clustering theorem](bec-upper-cuts-triangle-concentration.md) shows that after maximal augmentation H is within o(an) edits of a partition into clique parts of size at most a+1; all but o(n) source labels lie in near-full such parts. In particular the total cross-part edge count is o(an). All but o(n) labels have full augmented degree a. Call a label regular if its degree is a and it has at most θa neighbors outside its partition part, with θ going to zero slowly. Choose θ so that only o(n) labels are not regular. Within its own part a regular label misses at most θa other labels, by the cap on part size.

Use one Hajnal–Szemerédi equitable coloring of the augmented source. At least a classes have at least B=b+1 labels under exact product; trim each selected full class to B. A class is clean if it contains at most ηb nonregular labels, for a suitably slowly vanishing η. At least a−o(a) full classes are clean since the total number of nonregular labels is o(n) and n≤2ab. Any clean independent class meets any single source partition part in o(b) labels, uniformly: if the intersection contains a regular label, every other member there must be a nonneighbor of that label and there are at most θa of those; otherwise all its members are nonregular and there are at most ηb. Thus every regular source label has o(b) neighbors in any clean class, combining the within-part bound and its outside-part θa cap. It follows that the total source edge count between any pair of clean classes is o(b²), since the irregular labels in the first class contribute at most ηba.

Fix a small constant ε'>0. Declare a directed class pair U→V dangerous if some x in U has more than ε'b neighbors in V. Only nonregular labels can cause danger for large n. Each such label has at most a/(ε'b) dangerous opposite classes, so every clean class has outdegree at most ηa/ε'=o(a) in this directed graph. The total arc count shows that after discarding o(a) classes with high indegree, the undirected danger relation has maximum degree o(a). For example discard indegrees exceeding √η a/ε'. The remaining family still has a−o(a) clean full classes.

## Match the genuinely heavy interfaces and apply the local lemma

Fix a small positive constant λ. Declare a pair of target cliques heavy if it has more than λb target edges between the two parts. Each target clique is incident to at most L(b+1) inter-part target edges, so this heavy quotient graph has bounded maximum degree, depending on L and λ. Assign distinct clean source classes to target cliques, avoiding dangerous pairs on heavy quotient edges. This is possible greedily: the number of parts is o(a), since they have size b−O(1) and |E|=o(γ²n); each earlier assigned heavy neighbor bans only o(a) classes. Only heaviness in the actual target quotient requires avoiding danger.

Independently choose uniform injections of each clique part into its source class. Its internal edges cannot conflict. For a cross-part target edge uv between P_i,P_j and a source edge xy between their assigned classes, use the canonical bad event u↦x, v↦y of probability 1/B². The injection lopsided graph and product forcing argument are as in the [frugal reservoir proof](bec-frugal-exception-reservoirs.md), crediting Lu–Székely.

For one fixed target slot, the sum of probabilities of its atomic bad events is o(1): it has at most L inter-part neighbors and each clean source class pair contributes o(b²)/B². For a fixed source label x of the assigned class of P_i, the sum is

~~~math
\frac{1}{B^2}\sum_{j\ne i} e_F(P_i,P_j) d_H(x,U_j)
\le \lambda+L\varepsilon' .
~~~

The light part uses e_F(P_i,P_j)≤λb and the total source cap a≤b. On heavy pairs the choice of classes ensures d_H(x,U_j)≤ε'b, and their target incidences total at most LB. Choose λ and ε' sufficiently small. Each event touches two slots and two labels, so the asymmetric local lemma with charges twice the atomic probabilities ensures a legal prepack.

This prepack automatically meets the weighted row budget: every exceptional image has at most L core neighbors and every source row has at most a booked neighbors, giving at most aL=o(ab). The core column cap was assumed, and the completion part of the canonical reduction now gives a packing. This contradicts the hypothetical nonpacking sequence. Near-clique structure of H was a consequence of hypothetical nonpacking, not an extra source assumption.

## Equality witness at zero palette slack

Let even a=b, n=b²+2b and r=⌊b^(1/3)⌋. Take r exceptional K_b cliques. Connect each pair by one target edge, using distinct endpoints for all cross edges at any clique, possible since r−1<b. Every exceptional vertex without such an edge receives one edge to a distinct bulk target, giving degree b everywhere in the exception. On the bulk put a (b−2)-regular spectral circulant, which stays within the cap after at most one attachment. The exceptional vertices are precisely the tight atoms for large b: two closed neighborhoods inside a clique agree on the full clique, while cross-clique overlaps are bounded. Bulk neighborhoods are sparse and bulk vertices do not join the closure. The target obeys the upper cut estimate by the usual spectral and O(b|E|) perturbation bounds, with |E|=O(rb). The clique quotient is complete, and every atom needs b singleton groups, so the earlier fixed fractional color-deficit theorem cannot certify this example. The present theorem allows it and also allows heavy interfaces in the same general class. With b-regular source the actual degree product is n+1.

**Limits and provenance.** The proof uses bounded inter-clique degree through fixed L, automatic for these particular near-full clique sizes. The small exceptional set here is exhausted by the near-full clique parts; no arbitrary added spill is handled. The local lemma for canonical injection events and the legal-board rotation are inherited from the preceding proofs and [Kim–Liu](https://arxiv.org/html/2612.10346v1). No claim of independent review, novelty priority, or unrestricted resolution is made.
