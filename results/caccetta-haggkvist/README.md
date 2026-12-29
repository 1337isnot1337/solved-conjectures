# Caccetta–Häggkvist conjecture

**Status:** Partial result on an open problem.

**Lean status:** partial. The headline theorem and its extension are [formalized in Lean](FORMALIZATION.md) with Seymour’s second-neighbourhood theorem as an explicit hypothesis; the supplements remain written.

Every r-outregular oriented graph on 3r vertices with indegree at least r−1 contains a directed triangle if the induced digraph on the vertices of indegree r−1 is acyclic. This is a structural partial result over all r; the full conjecture remains open.

**General degree bound.** [Anders Houlberg’s 23 December preprint](https://zenodo.org/records/25554266/files/caccetta_haggkvist_96a_palomar_v1.pdf#page=1) reports a Lean proof that minimum outdegree at least $`16933n/50000`$ forces a directed triangle. The threshold is still above $`n/3`$, where the structural assumptions here matter.

**Earlier triangle estimates.** [Ali Uyar, 3 December, Theorem 1.1](https://zenodo.org/records/24765052/files/caccetta-haggkvist-all-orders.pdf#page=2) reports a Lean proof for oriented graphs at minimum out-degree at least $`1453n/4292`$. This is slightly below $`16933n/50000`$. [Kias Henry’s 15 December paper](https://zenodo.org/records/25220293/files/chc_order6_facetex.pdf#page=1) gives an exact certificate at $`212n/625`$ without external inequalities. Its smaller numerical values in the discussion of barriers serve a different purpose. All three sufficient thresholds exceed $`n/3`$.

**A further triangle estimate.** [Chucheng Xiang, version 2](https://hexagonmath.org/pdf/2612.00396v2#page=1) reports a flag algebra certificate at minimum outdegree $`677n/2000`$, using the stated Chen–Karson–Liu–Shen bound. This threshold is slightly smaller than $`1453n/4292`$ and still exceeds $`n/3`$. We did not rerun the certificates.

**General girth bound.** [Arendacz, Grzesik, Kuc and Sikora, Theorem 1.1](https://hexagonmath.org/pdf/2612.04042v1#page=1) give a computer-assisted bound of $`n/r+2.5`$ on the shortest directed cycle at minimum out-degree $`r\ge1`$. At $`n=3r`$ this ensures a cycle of length at most five. The triangle conclusion here needs extra hypotheses.

**Proposed improvement for general digraphs.** [Junru Li, Theorem 1.1](https://hexagonmath.org/pdf/2612.09243v1#page=1) reports a computer-assisted bound of $`\lceil n/r\rceil+1`$ for every nonempty loopless simple digraph on $`n`$ vertices with minimum outdegree at least $`r\ge1`$. At $`n=3r`$ this allows a four-cycle and does not force a triangle. The paper describes how GPT-6.3 Astra contributed and states that its author has not understood the intermediate proof steps. We have not checked its certificates.

**Other cycle lengths.** For arbitrary simple digraphs on $`n`$ vertices, Drew Garman reports a [cycle of length at most four](https://airr.science/papers/ARR-2026-6EQTKGS1ME8XZSNP/ARR-2026-6EQTKGS1ME8XZSNP-v1.pdf#page=1) when the minimum out-degree is at least $`1047n/4000`$ and a [cycle of length at most five](https://airr.science/papers/ARR-2026-1YQD3P9EQS87DSXH/ARR-2026-1YQD3P9EQS87DSXH-v1.pdf#page=1) when it is at least $`22107n/100000`$. [Lluis Eriksson](https://airr.science/papers/ARR-2026-62777BHZEP86BVY9/ARR-2026-62777BHZEP86BVY9-v1.pdf#page=1) obtains $`M^*(g)/g\to4/\pi^2`$ for the Schur-harmonic relaxation. These estimates do not give the unrestricted directed triangle conclusion at $`n/3`$.

[Proof and direct audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/302)

[Deficient cycle cores and local attachments](CYCLE-CORES.md). The cycle-core supplement permits induced directed cycle components with bounded attachments and gives a separate local induced-cycle criterion.

[Abelian cyclic layers](ABELIAN-CYCLIC-LAYERS.md). The theorem gives a sharp normalized girth bound for abelian cyclic layers, including unequal layers and the asymmetric bipartite criterion in this class.

[Nonabelian layers and equality cases](NONABELIAN-LAYERS-AND-EQUALITY.md). Two nonabelian product certificates preserve the lap bound; the abelian supplement classifies equality and quantifies the gap.

## A local criterion for the triangle case

Consider an oriented graph on $3r$ vertices with minimum outdegree at least $r$ and minimum indegree at least $r-1$. Call a vertex of indegree $r-1$ deficient. A directed triangle is forced if, for every deficient vertex, the subgraph induced by its deficient predecessors is acyclic. The [in-neighborhood proof](deficient-in-neighborhoods.md) treats constant outdegree. The [support argument](cyclic-support-descent.md#the-weights-and-a-local-obstruction) gives the minimum-outdegree version.

A [separate descent](cyclic-support-descent.md) lifts a prescribed cyclic partition on the support of the weights to the entire graph. Each part then gives a smaller instance with the same degree conditions. Existence of such a partition is open. See the [review and finite checks](INCOMING-AUDIT.md).
