# Caccetta–Häggkvist conjecture

**Status:** Partial result on an open problem.

**Lean status:** partial. The headline theorem and its extension are [formalized in Lean](FORMALIZATION.md) with Seymour’s second-neighbourhood theorem as an explicit hypothesis; the supplements remain written.

Every r-outregular oriented graph on 3r vertices with indegree at least r−1 contains a directed triangle if the induced digraph on the vertices of indegree r−1 is acyclic. This is a structural partial result over all r; the full conjecture remains open.

**General degree bound.** [Anders Houlberg’s 23 December preprint](https://zenodo.org/records/25554266/files/caccetta_haggkvist_96a_palomar_v1.pdf#page=1) reports a Lean proof that minimum outdegree at least $`16933n/50000`$ forces a directed triangle. The threshold is still above $`n/3`$, where the structural assumptions here matter.

[Proof and direct audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/302)

[Deficient cycle cores and local attachments](CYCLE-CORES.md). The cycle-core supplement permits induced directed cycle components with bounded attachments and gives a separate local induced-cycle criterion.

[Abelian cyclic layers](ABELIAN-CYCLIC-LAYERS.md). The theorem gives a sharp normalized girth bound for abelian cyclic layers, including unequal layers and the asymmetric bipartite criterion in this class.

[Nonabelian layers and equality cases](NONABELIAN-LAYERS-AND-EQUALITY.md). Two nonabelian product certificates preserve the lap bound; the abelian supplement classifies equality and quantifies the gap.

## A local criterion for the triangle case

Consider an oriented graph on $3r$ vertices with minimum outdegree at least $r$ and minimum indegree at least $r-1$. Call a vertex of indegree $r-1$ deficient. A directed triangle is forced if, for every deficient vertex, the subgraph induced by its deficient predecessors is acyclic. The [in-neighborhood proof](deficient-in-neighborhoods.md) treats constant outdegree. The [support argument](cyclic-support-descent.md#the-weights-and-a-local-obstruction) gives the minimum-outdegree version.

A [separate descent](cyclic-support-descent.md) lifts a prescribed cyclic partition on the support of the weights to the entire graph. Each part then gives a smaller instance with the same degree conditions. Existence of such a partition is open. See the [review and finite checks](INCOMING-AUDIT.md).
