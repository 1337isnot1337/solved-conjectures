# Exact two-visit walks with prescribed single visits

14 December 2026. Supporting theorem for [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390), using the [subcubic tree and residual matching criterion](TUTTE-PADDING.md). Not a Hamiltonicity result for arbitrary tough graphs. No independent review or priority claim.

**Theorem.** Let t be at least three and let J be a t-tough finite simple graph of order at least three. For every vertex set A of size at most t, J admits a closed spanning walk visiting every member of A exactly once and every other vertex exactly twice. A need not be independent.

**Proof for noncomplete J.** Let a=|A| and H=J-A. This graph is connected: otherwise deleting A would cost at least 2t. Any nonuniversal vertex of J has degree at least 2t by deleting its neighbors, and universal vertices have at least as large a degree. Hence each vertex of A has at least 2t-a+1 neighbors in H, more than a-1. Choose distinct attachment vertices in H greedily, one neighbor for each member of A. Let E be the set of chosen attachments, of size a.

We require a spanning tree of H with degree at most two on E and at most three outside E. Use the degree-bounded spanning-tree theorem of [Ellingham–Nam–Voss, 2002](https://doi.org/10.1016/S0166-218X(01)00216-6), quoted as Theorem 1.2 in [Hasanvand’s author preprint](https://arxiv.org/abs/1702.06203) and its [published version](https://doi.org/10.1016/j.disc.2022.112998). Taking the initial forest to have no edges, the theorem suffices if every S contained in V(H) satisfies
```math
c(H-S)\le \lvert S\setminus E\rvert+2.
```
For a component count c at most one this is immediate. At c at least two, deleting S and A from J costs at least tc. Therefore |S minus E| is at least tc-2a. The inequalities a at most t and c at least two give
```math
tc-2a+2-c=(t-1)c-2a+2\ge0.
```
This proves the condition. Attach the vertices of A as leaves via their respective matched edges, obtaining a subcubic spanning tree T of J.

The residual target degree above T is one on A, and lies in {1,2,3} elsewhere. Its total is even because every target degree is even and the sum of the tree degrees is even. By the full-fibre Tutte certificate, any cut leaving at least two original components has demand at most three times the number of components; its deleted capacity is at least its number of vertices, enough by t at least three. For one surviving nontrivial component, at most one unit is owed, and the empty cut owes zero by parity. For one lone surviving vertex at most three units are owed; the noncomplete J has at least 2t+2 vertices (delete all but a pair of nonneighbors), so deleting all other fibres covers it. The empty survivor costs nothing. Thus the matching exists and induces a residual multiset of edges; adding it to T and taking an Euler tour gives the desired visit counts.

**Complete J.** Begin with a Hamilton cycle. If at least two vertices are outside A, add a cycle on them, using a doubled edge if there are exactly two. If exactly one vertex x is outside A, replace an edge yz of the Hamilton cycle not incident with x by the path y-x-z, allowing additional copies of edges already used. If no vertices are outside A there is nothing to add. Each operation gives precisely the specified counts.

## Limits and proof overlap

The proof preserves the stronger exact condition, rather than only a vertex-dependent upper bound. Hasanvand’s Theorem 6.6 gives upper bounds for each vertex but does not impose equality on the twice-visited complement. The graph-class comparison is also distinct from [Chen–Tang’s fractional Hamiltonicity theorem](https://arxiv.org/abs/2612.16583), which does not select any integer visits. Exact-visit and variable-degree searches found no matching prescribed-visit statement; priority is not certified. The attachment proof does not apply to a prescribed set of unbounded size at fixed t. In the port model this allows a bounded set of blocks to have singleton spectrum {1} and the rest to admit count two; it still does not turn all visits into one.

For comparison, the argument also works for larger A when one can find distinct attachments E and the displayed cut condition on J-A. The open tree-selection step at toughness two from the preceding note is not removed.
