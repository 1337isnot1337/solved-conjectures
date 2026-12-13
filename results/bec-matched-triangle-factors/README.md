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

## Red-side criteria and arbitrary blue interfaces

These are separate sufficient conditions within the equal-size clustered model. They do not impose the even-class assumptions of the cycle and forest theorems above.

- [Bounded external degree and bounded quotient degree](BOUNDED-INTERFACES.md): arbitrary interface shapes; red may be bipartite, have the stated chromatic bound, have constant degree slack, or satisfy the stated local degree or component criterion.
- [Unrestricted blue quotient, bipartite red](BIPARTITE-UNRESTRICTED-QUOTIENT.md): bounded blue external degree is enough, without an interface-size or red divisibility hypothesis.
- [Sparse blue interfaces, arbitrary red](SPARSE-INTERFACES.md): the quotient degree may be proportional to its order under the stated per-interface edge and external-degree bounds.
- [Large red color pools, growing blue external degree](LARGE-COLOR-POOLS.md): unrestricted quotient and interface shapes, no divisibility, and both actual graph maxima may grow.
- [Macroscopic red colors, linear blue external degree](LINEAR-EXTERNAL-DEGREE.md): a fixed positive fraction of blue neighbors may lie outside each vertex's own cluster.
- Supporting proofs: [bipartite red](BIPARTITE-RED.md), [color pools](COLOR-POOLS.md), [chromatic bound](CHROMATIC-RED.md), [local red criteria](RED-CRITERIA.md), [constant slack](CONSTANT-RED-SLACK.md), and [slot lift](SLOT-LIFT.md).

The unrestricted exact BEC conjecture remains open. These proofs have direct written self-audits only, with no independent review or Lean formalization.

## Hard placement-list complexity

[Proofs and scope](CYCLE-LIST-COMPLEXITY.md). When both edge sets are matchings, hard-list packing is polynomial-time solvable if every blue allowed cycle has at most four vertices, even with longer red allowed cycles. A six-vertex cap on both sides already allows NP-complete instances. If the blue edge set can contain two-edge paths, hardness already occurs with four-vertex allowed cycles. This does not resolve unrestricted BEC.
