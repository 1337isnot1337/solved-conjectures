# Holroyd–Talbot and unanchored double partitions

**Partial result on the graph conjecture.** In every disjoint union of at least three complete multipartite graphs, each with at least two nonempty parts, every largest intersecting family of independent $r$-sets is a full star whenever $2r$ is at most the sum of the smallest part sizes. This includes equality at the threshold. The part sizes are arbitrary.

The conclusion also holds with arbitrary positive weights on a set of ranks up to this threshold. This answers the anchor-removal question in [Borg and Holroyd's discussion between Theorems 1.5 and 1.6](https://staff.um.edu.mt/peter.borg/publications/paper1_final.pdf) for widths at least three. A two-component example in the proof explains the width restriction on strictness.

| Argument | Scope |
|---|---|
| [Independent traces](independent-traces.md) | A weighted star bound when a single independent set meets every pairwise intersection. |
| [Near-extremal trace obstruction](NEAR-EXTREMAL-TRACE-OBSTRUCTION.md) | Even one edge can force incompatible witnesses with exponentially small relative deficits. |
| [Trace recognition](TRACE-RECOGNITION.md) | Recognition is NP-complete on matching graphs and polynomial under the two-literal promise. |
| [Signed lift rigidity](SIGNED-LIFT-RIGIDITY.md) | Equality classification for uniform clique lifts of EKR bases. |
| [Double partitions](double-partitions.md) | Compression, all part sizes and the equality case, including the boundary. |
| [Clique separators](clique-trees.md) | Both Holroyd–Talbot conclusions for a different class, including equal-facet chordal complements and small overlaps of maximal independent sets. |
| [Audit and finite checks](trace-review.md) | Sources, precise assumptions, proof checks and commands for the [trace checks](check_double_partitions.py) and [separator checks](check_clique_trees.py). |

[Conjecture 12 of Holroyd and Talbot](https://arxiv.org/pdf/math/0307073) concerns all finite graphs. The hypotheses here leave the [general case](https://github.com/1337isnot1337/solved-conjectures/issues/348) open. This entry is outside the ranked solutions table.

Written proofs with an author audit and finite cross-checks. No independent review or external refereeing.

**Lean status:** partial. [`HolroydTalbotDoublePartitions.lean`](../../lean/Conjectures/HolroydTalbotDoublePartitions.lean) and its submodules prove the strict weighted theorem above, with only the standard axioms and no assumed theorem. They also cover the independent traces, the signed lifts and the near-extremal construction. The clique-separator and recognition theorems are not formalized. See the [formalization scope](FORMALIZATION.md).

For arbitrary base families in the separate signed-set strictness problem, see [Borg’s signed-set result](../borg-signed-set-strictness/). The unrestricted graph conjecture here remains open.
