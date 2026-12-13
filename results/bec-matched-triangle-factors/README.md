# Bollobás–Eldridge–Catlin conjecture

**Lean status:** none.

**Unranked structural partial.** For sufficiently large even class size s and even class count L at least s + 2, arbitrary red graphs of maximum degree at most s pack against blue matched-cluster cycle factors. The cycle length profile, cluster interiors, and interface matchings may be arbitrary within this model. At L = s + 2, full interfaces and clique-minus-perfect-matching interiors reach the exact degree-product threshold with both degree caps s. A separate proof covers every prescribed quotient forest of fixed maximum degree, including branching trees, under the same conditions. Neither proof covers general branching quotients with cycles or settles the unrestricted conjecture.

- [Arbitrary cycle factors: theorem and proof](CYCLE-FACTORS.md)
- [Arbitrary bounded-degree forests: theorem and proof](FORESTS.md)
- [Triangle-factor case](GENERAL.md)
- [Sparse cuts and reservation transfer](CUTS.md)
- [Triangle product lemmas](ROTORS.md)
- [Original extremal-cut proof](PROOF.md)
- [Sources, priority, and verification scope](AUDIT.md)

Direct written self-audit. No independent review or Lean formalization.

## Hard placement-list complexity

[Proofs and scope](CYCLE-LIST-COMPLEXITY.md). When both edge sets are matchings, hard-list packing is polynomial-time solvable if every blue allowed cycle has at most four vertices, even with longer red allowed cycles. A six-vertex cap on both sides already allows NP-complete instances. If the blue edge set can contain two-edge paths, hardness already occurs with four-vertex allowed cycles. This does not resolve unrestricted BEC.

## Spectral-host theorem

[Exact packing](EXACT-SPECTRAL-HOSTS.md) holds for the stated growing degree caps when the target's centered adjacency norm is sufficiently small. No lower expansion, codegree, or block-partition hypothesis is required. [Regular obstruction examples](SPECTRAL-TWO-HIT-OBSTRUCTIONS.md) distinguish this from the earlier lower-test approach. Direct written self-audit; unrestricted BEC remains open.

[Upper-cut extension](UPPER-CUT-HOSTS.md): degree-centered upper discrepancy and local neighborhood sparsity suffice, including exact-degree targets with a planted dense defect that violates the norm bound.

[Exceptional dense neighborhoods](EXCEPTIONAL-NEIGHBORHOODS.md) concentrate into small blocks and can be handled under a source-neighborhood alternative. [Attached dense islands](ATTACHED-DENSE-ISLANDS.md) handle arbitrary capped sources when islands have the stated size and attachment constraints. The results leave unrestricted BEC open.

[Island prepacking extensions](ISLAND-PREPACKING.md): Brandt's forest theorem handles oversized disconnected islands; trimmed color classes and within-island swaps handle shorter connected islands; a frugal source coloring or an internal target matching reserve gives simultaneous cases.

[Adaptive reserves](ADAPTIVE-MATCHING-RESERVES.md) trim the source classes by an absolute budget. [Helper repair](ISLAND-HELPER-REPAIR.md) handles rare badly constrained target columns and reduces the matching reserve needed for connected oversized islands.
