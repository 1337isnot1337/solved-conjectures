# List Edge-Coloring Conjecture: absorbing colour bands

**Scope:** an exact list-edge-colouring theorem on a structural class, with a polynomial certificate test for a one-sided band. It does not settle the unrestricted conjecture. Direct written self-audit only; no independent review, formal verification, or priority claim.

**Complete graphs.** [Amir Jafari, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2608.22895#page=2) proves that $`K_{p-1}`$ and $`K_{2p}`$ have list and online edge-chromatic indices $`p-2`$ and $`2p-1`$, respectively, for every odd prime $`p`$. This illustrates why an obstruction to a particular orientation certificate does not give a lower bound above the ordinary chromatic index.

## A two-sided certificate

Let G be a loopless multigraph, A,B a partition of its vertices, and c a proper ordinary edge-colouring with colours 1 through k. Write H for its crossing bipartite multigraph. At each vertex of A, require that every internal incident edge have lower c-colour than every crossing edge incident there. At each vertex of B, require the opposite separation. Also require that the c-colours of A-internal edges be at most the floor of (k+1)/2 and those of B-internal edges be at least the ceiling of (k+1)/2. Under these conditions, G is k-list-edge-colourable. If k is already its ordinary chromatic index, the conjectured equality holds for G.

Use Galvin's orientation at each incidence: point from larger to smaller colour in A, and from smaller to larger in B. Count arcs with multiplicity when edges share two endpoints; using this count suffices for the kernel list-colouring lemma. A crossing edge of colour i contributes at most i−1 outgoing arcs at its A end and at most k−i at its B end, so its outdegree is at most k−1. An A-internal edge of colour i contributes at most 2(i−1)≤k−1 in total, while a B-internal edge contributes at most 2(k−i)≤k−1. Crossing-to-internal adjacencies all point into the internal edges. Each shore's internal edge subdigraph is acyclic by strict colour monotonicity, and there are no adjacencies between the two internal parts. The crossing part is a Galvin orientation of a bipartite multigraph. In any induced subdigraph, choose kernels on the internal parts first. On the crossing part, discard any vertex that points to a chosen internal kernel vertex, then find a kernel in the induced crossing remainder. The union is independent because all crossing/internal arcs go into the internal part, and it absorbs every unchosen vertex. Thus the orientation is kernel-perfect. The standard kernel lemma gives list-edge-colourability.

The half-band colour limits can be replaced by directly checking that each internal edge has at most k−1 outgoing incidence arcs, which depends only on its own shore under separation.

## One-sided bands via a bounded-degree subgraph

Suppose all internal edges F lie on A, a proper t-edge-colouring of F is supplied, and 1≤t≤floor((k+1)/2). Let A0 be the A vertices with no F incidence. It is sufficient to find a subgraph J of H using only edges from A0 to B and satisfying, at every vertex v,

```math
\max(0,d_H(v)-(k-t)) \le d_J(v) \le t.
```

Colour F and J independently with the low band 1 through t; they have no common vertices because J touches A only in A0. Colour the remaining crossing edges with the high band t+1 through k, which is possible by König's theorem since their maximum degree is at most k−t. The preceding certificate applies. Conversely an ordinary colouring with F in the low band and no low crossing edge at an F endpoint yields exactly such a J, by taking its low crossing edges. Thus the condition is exact for this prescribed band decomposition and polynomial to test once the t-colouring of F is given: impose the displayed lower and upper quotas in a bipartite degree-constrained flow, with one unit per eligible edge. For t=1 this specializes to a matching avoiding the defect endpoints and meeting the vertices of crossing degree k.

The criterion can apply when every active A vertex is adjacent to vertices of crossing degree k, so simply colouring F and applying local maximum-degree lists to H after removing F's colours need not work. For instance start with a bipartite H0 of maximum degree k−t, with A containing the vertices of an arbitrary t-edge-colourable graph F. For each B vertex of degree k−t add t new leaf neighbors on the A side, using distinct new vertices. The new leaf edges form J. The presence of a B vertex of degree k makes the ordinary chromatic index exactly k, by the constructed colouring. F may contain arbitrarily many internal edges in one connected component; the result is not limited to a single defect edge. Choose H0 so that two endpoints of an internal edge share a B neighbor if a nonbipartite example is desired.

## Prior art and audit

[Galvin’s original proof](https://kostochk.web.illinois.edu/math581/galvin.pdf) and [McDonald, arXiv:1508.01820, §2](https://arxiv.org/abs/1508.01820) give the orientation framework and the single-internal-edge separation argument. [Plantholt and Tipnis](https://citeseerx.ist.psu.edu/document?doi=218a1d5c3dddebfb86b0a809405da265ebb2c78a&repid=rep1&type=pdf) are earlier work on nearly bipartite graphs. The extension here treats both arbitrary internal subgraphs supplied with side-appropriate separated bands and the exact bounded-degree flow test in the one-sided case. The search did not verify priority for either formulation.

The self-audit checked parallel-edge incidences, all three edge outdegree bounds, independence after combining kernels, and the necessity and sufficiency of the degree quotas for the prescribed band split. No conclusion is drawn when this certificate fails.

A direct supplemental program generated 160 properly banded examples, including 123 with parallel edges and 80 with internal edges on both sides. It verified the incidence outdegree at each of 1,647 edges and found a kernel in all 793,888 tested induced subdigraphs. These finite checks supplement the general proof; they are not independent review.

[Immutable research proof and audit](https://github.com/1337isnot1337/solved-conjectures/blob/fe5ff716b9de4b725c32d7fbd59c5898aa520bdc/research/list-edge-coloring-absorbing-bands.md), blob `55f4ade07deb2d7be36c20c8efbafb2ec7b18b34`.
