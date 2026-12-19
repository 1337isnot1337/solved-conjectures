# Tutte 5-flow handoff, 14 December 2026

**Partial, open.** [ProofAtlas importance rank 219](https://www.proofatlas.ai/open-problems/#problem-tutte-5-flow-conjecture) · [Issue 362](https://github.com/1337isnot1337/solved-conjectures/issues/362#issuecomment-7717856066) · Batch 42ac63a3e2, worker 5.

[Tutte's question](https://doi.org/10.4153/CJM-1954-010-9) asks whether every finite bridgeless graph has an orientation with conserved integer edge values of absolute value one through four. [The research note](cycle-flows.md) and [checker](check_compression.py) were pushed in [fa4fbc403](https://github.com/1337isnot1337/solved-conjectures/commit/fa4fbc403040f5fe4187e704f5266fc8d2109169). They refute the fixed-direction unit adjustment in [Zhou's Lemma 3](https://doi.org/10.5281/zenodo.21386451) and give an exact criterion for that adjustment. The example has a 4-flow. Reversing one prescribed unit suffices in this example only.

**Checks.** A hand argument and direct enumeration agree. The checker verifies the graph, Hamilton cycle and two integer flows, then excludes every one of 256 cotree assignments with the five units fixed. Changed-file Markdown, GitHub math rendering, whitespace and raw GitHub content were checked. No Lean, independent review, full-tree scan or priority claim.

## Unfinished direction from the final session

These are working deductions for the cubic case, without independent review or a computational check. They concern freedom to change the boundary data.

Represent the outward residues at a cubic vertex by a sign s and one of two triples, up to permutation. They are (s,2s,2s) and (s,s,−2s) modulo five, with s equal to +1 or −1. Across a magnitude-one edge the signs are opposite. Across a magnitude-two edge equal signs require different triple types, while opposite signs require the same type.

This suggests a matching formulation. For fixed vertex signs, a component of the same-sign edges must be a singleton, a pair or a three-vertex path. A vertex incident with two such edges needs the first triple type, and consecutive vertices on those edges need opposite types. Contract each component of order t and give it demand 3−t in the bipartite graph of crossing edges. Seek nonnegative integer edge multiplicities with those exact incident sums.

* A pair needs one extra magnitude-two incidence at the endpoint of the first type. A three-vertex path needs none. An isolated vertex of the first type needs two single incidences. For the second type double its one crossing magnitude-two edge, whose other end necessarily also has the second type and is isolated among same-sign edges.
* Conversely a double edge identifies two isolated vertices of the second type. Other positive multiplicities designate crossing magnitude-two edges at first-type vertices. Use magnitude two on all same-sign edges and magnitude one on remaining edges. This recovers the triples above.

A possible way to choose the signs starts with a modular nowhere-zero flow after deleting an edge uv, when available. In a reference orientation replace each representative z in 1 through 4 by 2z−5. At cubic vertices the divergence is an odd multiple of five of magnitude at most nine, hence ±5. At u and v it is zero by parity and the bound six. Insert uv at value three directed from u to v and assign signs + at u and − at v, using divergence divided by five elsewhere. For every vertex set the quantity five times the signed sum minus three times the cut size is at most two. Summing over a same-sign component, or its complement, bounds its order by four.

**Gap and next step.** The last bound still allows a four-vertex component. Even when all components have order at most three, the corresponding weighted Hall condition can fall short by one unit. For a collection of negative components take their union with all positive neighbor components. Every boundary edge leaves a positive component. Half the preceding cut expression is then the negative demand minus the positive neighbor demand. A next step would be to vary the deleted-edge flow or its nonzero scalar multiple and show how to eliminate both obstructions simultaneously. There is no such argument here. The general conjecture remains unresolved.
