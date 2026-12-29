# Caccetta–Häggkvist conjecture: average bounds for abelian cyclic layers

**Proposed improvement for general digraphs.** [Junru Li, Theorem 1.1](https://hexagonmath.org/pdf/2612.09243v1#page=1) reports a computer-assisted bound of $`\lceil n/r\rceil+1`$ for every nonempty loopless simple digraph on $`n`$ vertices with minimum outdegree at least $`r\ge1`$. At $`n=3r`$ this allows a four-cycle and does not force a triangle. The paper describes how GPT-6.3 Astra contributed and states that its author has not understood the intermediate proof steps. We have not checked its certificates.

14 December 2026. Exact structural directed-girth theorem, not a resolution of the unrestricted conjecture. Direct written self-audit only; no independent review, formal certification, or priority claim.

## Statement

Let a finite simple digraph X have q≥2 nonempty cyclically ordered layers, with arcs only from layer i to layer i+1 modulo q. Suppose one finite abelian automorphism group acts transitively on each layer, preserving all the layers, but need not act freely and need not be transitive across layers. Let n_i be the size of layer i and let d_i>0 be its uniform forward outdegree. Then
```
directed girth of X ≤ q² / sum_i (d_i/n_(i+1)).
```
In particular, on n vertices and with minimum outdegree δ, its directed girth is at most n/δ, giving the Caccetta–Häggkvist bound in this class. In the free action case, where all layers have size M, this gives the stronger bound by n divided by the **average** outdegree, even with different translation sets on every interface.

## Proof

First treat a translation lift with equal layers labeled by a finite abelian group A of order M. The arcs at interface i are x→x+s for s in a nonempty set S_i. Put B=S₁+⋯+S_q and let K be its translation stabilizer, so B is a union of whole K-cosets. In the quotient A/K of size N=M/|K| write S_i' for the images, k_i=|S_i'|, and U=sum_i k_i. The image B' is aperiodic. Indeed, if a quotient translation fixes B', any lift translation fixes the whole preimage B. The multi-summand aperiodic [Kneser inequality](https://arxiv.org/abs/1303.3539) gives |B'|≥U−q+1. To get the multi-summand form from the two-set theorem, note that a period of any initial partial sum also stabilizes the full B', so every initial partial sum is aperiodic. If 0 belongs to B', then 0 belongs to B, yielding a closed walk of q arcs by its chosen summands. It is already a simple cycle because each layer is met once.

Otherwise form the loopless Cayley digraph of A/K with steps B'. It is vertex-transitive and has outdegree |B'|. [Hamidoune’s vertex-transitive case of Caccetta–Häggkvist](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-iterated-image-size-for-pointsymmetric-relations/BC0DAC5C0A2231E25937605479CE6DDB) supplies a directed cycle of length at most t=ceil(N/(U−q+1)). The corresponding steps sum to zero modulo K. Lift each independently to some element of B. Their total is in K, and translating the last chosen element by its negative total leaves it in B and makes the sum exactly zero in A. Expand each B-step into q layer arcs, giving a closed walk of length at most qt; it contains a directed cycle no longer than the walk. This explicit final adjustment is essential: a quotient cycle need not otherwise lift with the same length.

To bound t, note first that t=1 implies t≤qN/U since every k_i≤N. For t≥2, integrality gives N≥(t−1)(U−q+1)+1. Then qN−tU is at least
```
((q−1)t−q)(U−q),
```
by expansion, and both factors are nonnegative for q,t≥2 and U≥q. Thus t≤qN/U in every case. If 0∈B' and we used a cycle of length q directly, the same bound on the number of laps follows from k_i≤N. Since |S_i|≤|K|k_i, altogether the girth is at most
```
q² N/U ≤ q² M / sum_i |S_i|.
```

For a transitive but not necessarily free abelian action on the layers, replace each layer by a regular copy of the automorphism group A. Choose a base vertex v_i in layer i and define S_i={s in A : v_i→s v_(i+1)}. Every actual outneighbor of v_i in the next layer has exactly |A|/n_(i+1) preimages, so |S_i|=d_i |A|/n_(i+1). The translation construction above projects to X by (i,x)↦x v_i, taking every arc to an actual arc. Therefore a directed cycle upstairs projects to a directed closed walk downstairs, with a directed cycle no longer than it, and the bound simplifies to the displayed theorem. Finally sum_i d_i/n_(i+1)≥δ sum_i 1/n_i≥δ q²/n by Cauchy–Schwarz. No assumption of equal stabilizers or equal layer sizes is needed.

## Asymmetric bipartite corollary

For q=2 this also proves the asymmetric [Seymour–Spirkl conjectured bound](https://arxiv.org/abs/1809.08324) within the present abelian layer-transitive class. If the two normalized forward densities are α and β and kα+β>1 for an integer k≥1, then the girth is at most 2k (also with α and β exchanged). In the regular translation lift, quotient by the stabilizer of B=S₁+S₂ as above. For the two image sizes a,b and quotient order N, one has α≤a/N and β≤b/N. The hypothesis gives ka+b≥N+1. Aperiodic Kneser gives |B'|≥a+b−1, and
```
k |B'| ≥ k(a+b−1) ≥ ka+b−1 ≥ N,
```
because k≥1 and b≥1. If B' has no zero, Hamidoune gives a quotient cycle in at most k steps, and saturation of B lifts it in exactly the same number of laps. A zero step instead gives a two-cycle. This is not the asymmetric bound for arbitrary bipartite digraphs.

[Bo Ning’s 30 August manuscript](https://doi.org/10.13140/RG.2.2.19313.85600) treats general bipartite digraphs with positive minimum out-degree on both sides. In the notation above, girth greater than $`2k`$ forces $`(k+1)(\alpha+\beta)\le2`$ in that paper. Here the two inequalities $`k\alpha+\beta\le1`$ and $`\alpha+k\beta\le1`$ imply this sum bound, and apply separately under the abelian layer hypothesis.

## Scope, sharpness, and audit

The original [Caccetta–Häggkvist conjecture](https://dwest.web.illinois.edu/openp/cacchagg.html) is for arbitrary digraphs at minimum outdegree, not just graphs with a cyclic layer cover. The vertex-transitive case used here is Hamidoune’s, and the structural point here is allowing different translation sets, different layer orders, and a nonfree abelian layer action, with an average/normalized bound. The current [primary directed-cycle work](https://arxiv.org/abs/2611.22909) does not solve the unrestricted conjecture. [Seymour and Spirkl’s bipartite short-cycle work](https://collaborate.princeton.edu/en/publications/short-directed-cycles-in-bipartite-digraphs/) studies much less restricted adjacency patterns; their Theorem 1.4 already covers equal-sized bipartitions with common in- and outdegree, without an abelian hypothesis. Conjecture 1.5 is asymmetric; the result here permits unequal layer sizes and different forward densities but requires a common abelian group transitive separately on the two parts. Their Section 3 also already uses a two-step auxiliary digraph. The use of the lap digraph itself is not a novelty claim.

Tight examples for the normalized bound include equal-size layers over cyclic A with each S_i a coset of a fixed subgroup K, and the total translation a generator of A/K. The first zero lap takes exactly |A/K| laps, and all |S_i| equal |K|. In this example the formula produces the exact girth. The method does not establish a comparable average-outdegree bound without the layer and symmetry assumptions. It also does not assume that B' generates the quotient; Hamidoune’s theorem applies to the finite vertex-transitive Cayley digraph even if disconnected. The q=2 case still uses distinct directed interfaces, and the projected closed walk cannot become a loop because it advances between layers. No computation is used. No priority claim.
