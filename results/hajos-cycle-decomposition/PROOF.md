# Hajós’ cycle decomposition conjecture: routed splicing across even cuts

**Scope:** a reduction across cuts of unbounded size in the weighted multigraph formulation. It lets one shore omit a prescribed boundary pair, and a more general criterion allows several omissions. This does not settle the full conjecture. Direct written self-audit only; no independent review, formal verification, or priority claim.

For a loopless multigraph let w be its order plus the number of edges in excess of one per parallel class, and let f(t)=floor((t−1)/2). Subdividing every excess edge gives a simple graph of order w without changing the minimum cycle-partition count. In a multigraph a cycle may have length two using distinct parallel edges. Assume every nonempty even multigraph of weight smaller than w(G) has a decomposition into at most f of its weight cycles.

Fix a cut of 2k edges in an even multigraph G. Write X and Y for the two induced shores, x and y for their weights, and g=w(G)−x−y for excess cut-edge multiplicity. Label the cut edges, and let a be 2k minus the number of distinct X endpoints. Adjoin a vertex on X joined once to the X endpoint of each label. Its resulting graph is even and has weight x+1+a. Assume this weight is strictly less than w(G). In any partition within the smaller-weight bound, exactly k cycles meet the new vertex. Deleting it from those cycles gives k X paths and a pairing P of the cut labels. A path can have length zero if its paired labels have the same X endpoint. The number of untouched cycles on X is at most f(x+1+a)−k.

Mark d pairs in P, each with distinct Y endpoints. Route all unmarked pairs edge-disjointly in Y, using length zero when the endpoints agree. Delete the routed paths and add one artificial edge per marked pair between its Y endpoints. Let the resulting graph Y* have weight y+e, so e≤d (it may be negative after deletion). Assume y+e<w(G). The graph is even because all these operations together toggle each vertex once per incident cut label modulo two; transit vertices contribute zero. Take a decomposition of Y* meeting the smaller-weight bound. Assume that for each of its cycles the X paths corresponding to the artificial edges in that cycle are pairwise vertex-disjoint. It suffices that all marked X paths be mutually vertex-disjoint.

**Splice criterion.** If 2d+g≥a+e, then G satisfies the conjectured bound. To see this, replace each artificial edge in a Y* cycle by its two original cut edges with its X path between them. Each resulting cycle is simple: its Y vertices remain distinct, and the new paths in X are individually simple and pairwise disjoint within that cycle. This also holds for parallel edges in a two-edge cycle and for a length-zero X path. For each unmarked pair, join its reserved Y path to its X path using the two cut edges, giving one new simple cycle, of length two if both paths have length zero. Thus each original edge occurs exactly once, with a total of at most

```math
f(x+1+a)-k+f(y+e)+(k-d)
\le \left\lfloor\frac{x+y+a+e-2d-1}{2}\right\rfloor
\le f(w(G)).
```

**Unbounded one-omission case.** Suppose the cut has at least four edges, a≤1, and its Y endpoints are all distinct. If every pairing of the Y boundary can be routed edge-disjointly in Y after omitting at most one pair, then G satisfies the bound under the smaller-weight assumption. Use the apex pairing P and mark the omitted pair, or mark any pair and leave out its route if all were routed. Here d=1, e≤1, and a≤1. The within-cycle disjointness requirement is vacuous. The smaller-weight comparisons are strict since y≥2k≥4 and x≥2k−1≥3.

For instance, it is enough that the graph of boundary pairs on Y without a common neighbor off the boundary has matching number at most one. Any pairing contains at most one such pair; join each other pair through an off-boundary common neighbor. The routes are edge-disjoint because the boundary endpoints are distinct, even if they reuse an intermediate vertex. In particular this criterion can apply with an independent boundary. Another sufficient situation is a vertex off the boundary adjacent to all but at most one boundary vertex.

## Prior art and audit

[Fan and Xu](https://doi.org/10.1016/S0012-365X(01)00290-4) and [Fuchs, Gellert and Heinrich](https://arxiv.org/abs/1705.07066) supply the weighted framework and structural reductions. The [earlier repository four-cut proof](https://github.com/1337isnot1337/solved-conjectures/tree/53855fb5/research/hajos-cycle-decomposition) supplies the apex and boundary-splicing motivation; it covers cases at width four not covered by the one-omission criterion. The terminal routing premise belongs to the framework of [Csaba, Faudree, Gyárfás, Lehel and Schelp](https://www.renyi.hu/~gyarfas/Cikkek/62_CsabaFaudreeGyarfasLehelSchelp_NetworksCommunicatingForEachPairingOfTerminals.pdf). [Kim’s arXiv:2610.07840v2](https://arxiv.org/abs/2610.07840v2) proves the order of growth up to a constant factor, not the sharp Hajós bound. The exact weighted criterion above did not appear in the targeted search; priority is uncertain.

The self-audit checked edge identity, zero-length pairs, multiple artificial replacements in one simple cycle, the signed weight change e, the floor inequality, and strict smaller-weight comparisons. There is no claim that an arbitrary even cut has a shore with the required routing.

Supplemental direct checks verified 843,107 instances of the weight inequality and 47 exact edge partitions. The latter include cuts of size 4 through 48, substitutions of two artificial edges in the same cycle, and a repeated endpoint with a zero-length path. These finite checks are not the proof or independent review.

[Immutable research proof and audit](https://github.com/1337isnot1337/solved-conjectures/blob/b4b366bab4e215c9b9b9a4e191e1ede1dbfa2076/research/hajos-cycle-decomposition/routed-even-cut.md), blob `759cd5ea97c1d020a5858972410023fe231cc5e3`.
