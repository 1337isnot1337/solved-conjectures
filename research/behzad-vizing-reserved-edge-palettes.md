# Reserved edge palettes for ordinary total colouring

**Status.** Completed written structural partial result for the Behzad–Vizing Total Colouring Conjecture, directly self-audited. No independent mathematical review, Lean verification, priority claim or unrestricted resolution. The theorem concerns ordinary total colouring, not its list version.

Let G be a finite simple graph of maximum degree Δ with vertex partition X⊔Y, where Y is independent and H=G[X] is bipartite. Write F for the crossing graph between X and Y, and Z for the isolated vertices of H. Let P⊔Q be a bipartition of the nonisolated vertices of H. Suppose a nonnegative integer t≤Δ and subgraphs S⊆F[Z∪Y] and M⊆H meet these conditions:
```math
\Delta(S)\le t,\quad \Delta(F-S)\le\Delta-t,\quad
M\text{ is a matching},\quad \Delta(H-M)\le t,
```
and M covers every vertex of P whose degree in G is Δ. Then G has an ordinary total colouring with Δ+2 colours.

A useful unconditional family is the following. If the nonisolated H is d-regular bipartite for some d≥1, and every vertex in Y has degree at most Δ−d+1, then G has a total (Δ+2)-colouring. The order, d and Δ need no fixed bound; only the stated partition and degree hypotheses apply. In particular this is not a bounded-degree instance theorem. The case H empty is the usual bipartite theorem.

## Reserve an edge palette without using it at the internal vertices

Use Δ base colours in total, reserving t of them for a palette K. Give S a proper edge colouring using K and F−S a proper edge colouring using the other Δ−t base colours. Both are bipartite, so [Kőnig's line colouring theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds25/pdf/) applies. The two edge palettes are disjoint and no vertex of H that has an internal edge is incident to S. Thus every colour of K is available for all edges of H at either end.

Properly edge-colour the bipartite graph H−M using K. Use one extra colour α on the matching M. These choices give a proper edge colouring of G, with no conflicts between H and F at their common vertices. Give all vertices of Y the colour α; their incident edges are in F, which used only base colours, so this is permitted. Give all vertices of Q and all isolated H vertices Z the other extra colour β. These vertices form an independent set and no edge uses β.

For each vertex x in P, choose a missing base colour. If x is incident to M then its α edge leaves at most Δ−1 incident base colours; otherwise the matching-coverage assumption implies d_G(x)≤Δ−1. In either case a missing base colour exists. P is independent, these colours avoid α on Y and β on Q, and each avoids its own incident edges. This is a total colouring with exactly the allowed palette size Δ+2 (possibly using fewer of the colours).

## Verify reserve feasibility in the regular-remainder family

Let t=d−1. A d-regular bipartite graph has a perfect matching in each nonempty component by Hall, so choose its union for M. This covers all vertices in P and leaves H−M of maximum degree t.

For z∈Z define the required reserve degree a_z=max(0,d_F(z)−(Δ−t)). We want a subgraph supported on Z×Y giving degree exactly a_z at z and degree at most t at each y∈Y. Fractionally give each edge incident with z weight a_z/d_F(z) when d_F(z)>0, and zero otherwise. Since d_F(z)≤Δ, this weight is at most t/Δ: if its numerator is positive, the ratio is 1−(Δ−t)/d_F(z), an increasing function of d_F(z). Thus the total incoming weight at y is at most d_F(y)t/Δ≤t. Each edge weight is between zero and one. The fractional requirements have an integral solution by bipartite flow integrality, yielding S with maximum degree at most t.

Deleting S leaves every z with F-degree at most Δ−t. At every nonisolated vertex x of H, the original F-degree was already at most Δ−d=Δ−t−1; at every y∈Y it was at most Δ−t by assumption. Thus Δ(F−S)≤Δ−t, proving all the required conditions. No independence between local colour choices, no assumptions on the degree sequence within Z, and no regularity of F are needed.

## More general matching and reserve certificates

The hypotheses are directly checkable by two matching/flow certificates. For M, in the bipartite graph H let the required vertices be all H-degree-(t+1) vertices, together with all full-G-degree vertices of P. If Δ(H)≤t+1 and each required side can be saturated on its own, alternating path/cycle union gives a matching saturating both. More explicitly, on even alternating paths choose the matching appropriate to the common endpoint side, on odd paths choose the one covering both endpoints, and on cycles choose either. This covers the stated vertices, so the remaining H edges have degree at most t. Thus separate Hall tests on the required sets in the two parts suffice.

For S, it is enough to have d_F(x)≤Δ−t at each nonisolated vertex of H and feasible lower quotas
```math
\ell(v)=\max\{0,d_F(v)-(\Delta-t)\},\qquad 0\le d_S(v)\le t,
```
on all z∈Z and y∈Y, supported on the actual Z–Y edges of F. This is a standard integral bipartite flow with lower bounds on both vertex sets and unit edge capacities. In the regular-remainder proof the Y lower bounds were zero; the general certificate permits high-degree vertices in Y too if the reserve can be routed without using a nonisolated H vertex. These conditions are sufficient, not necessary, for a total (Δ+2)-colouring.

## Scope, prior work and attribution

The construction is a palette-separation proof for ordinary total colouring. It cannot be applied to arbitrary item-specific lists: the use of globally disjoint palettes is essential. The [odd-cycle matching certificate](https://github.com/1337isnot1337/solved-conjectures/blob/ebc1d00e78e6d92d43e6aaf89ba612b93c829e2b/research/behzad-vizing-odd-cycle-matching.md) handles a different case, including odd cycles, but only when the internal induced degree is at most two. The present theorem permits bipartite internal degree growing with the graph order. It does not cover an unrestricted nonbipartite remainder or settle TCC.

Behzad and Vizing are credited independently for the conjecture; see [historical account](https://combinatorialpress.com/jcmcc-articles/volume-086/the-history-of-the-total-chromatic-number-conjecture/). The current ordinary problem is still described as open in [Zhu–Zhou–Xu, arXiv:2609.19503](https://arxiv.org/abs/2609.19503); the [large minimum-degree result](https://arxiv.org/abs/2507.05548) gives another, incomparable regime. [Murthy arXiv:2003.09658v3](https://arxiv.org/abs/2003.09658v3) is a claimed full proof, not a verified resolution established by this review. [Noel's refutation](https://arxiv.org/abs/2609.38417) is for the separate list version. No priority is asserted for this reserve certificate.
