# Edge transport in Conway’s 99-graph problem

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Sources and self-audit](REVIEW.md) · [Finite checks](check.py)

**Partial result.** Suppose a graph on 99 points has exactly one common neighbor for each adjacent pair and two for each distinct nonadjacent pair. Start at an edge with an arrow drawn on it. Move to the opposite edge of a square, keeping the arrow parallel. **All 1,386 ordered edges must be reachable**, including the initial edge with its arrow reversed.

1. [Unordered edges](PROOF.md). Parity of a polynomial of a Laplacian forces all 693 edges into one component under opposite-edge moves.
2. [Ordered edges and square boundaries](DIRECTED.md). Counting three-step walks rules out a consistent choice of parallel orientations. Every real matrix supported on the edges and diagonal and commuting with adjacency is a linear combination of adjacency and the identity. The oriented boundaries of squares span the real cycle space.
3. [Covers](COVERS.md). Every connected graph cover in which the squares lift to closed squares is finite, even when triangles need not close. Equivalently, filling the squares alone gives a complex with finite fundamental group.
4. [Integral and odd-characteristic square ranks](RANK.md). Alternating square vectors have rank 594 over every field of odd characteristic, answering a question from Wave 181 of the YesterdaysLemon archive. Over the integers they generate four times every vector in the unsigned incidence kernel.
5. [Fixed neighbour transport](holonomy/README.md). Using the same cyclic rule on every crossing gives a doubly transitive group on fourteen directions. The [square fundamental group](holonomy/covers.md) has derived length at most three, with an abelian normal subgroup of index at most 22. If the transport acts projectively, the index is at most 14 and [each square is in at most two induced cubes](holonomy/fixed.md).
6. [Binary incidence bounds](binary-incidence/README.md). The point-by-triangle matrix has [binary rank at least 89](binary-incidence/FOUR-WORDS.md). Deleting the rows of a closed neighbourhood leaves rank at least 80. A set meeting every triangle evenly has [at most 56 points](binary-incidence/WEIGHT-60.md).

The proof assumes no symmetries of the graph. Its existence remains open. The [earlier triangle-exterior work](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-99-triangle) studies a different question.

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit. There is no independent mathematical review or external refereeing.

**Which Lean result concerns the rank?** [Healy-Gardner, 27 December, Section 5](https://zenodo.org/records/25700718/files/main.pdf#page=13) corrects secondary accounts of Davis’s separate [level-seven calculation](https://github.com/1337isnot1337/conway-99/blob/85bf6860c7e767ed2d54630840b83c185db93557/lean/Conway99LevelSeven.lean#L420-L504). The exclusions there concern even ranks through 32 under explicit algebraic hypotheses. The [companion note](https://github.com/1337isnot1337/conway-99/blob/85bf6860c7e767ed2d54630840b83c185db93557/research/eigenlattices/level_seven.md#L1-L4) leaves 34, 36, 38, 40 and 42. Healy-Gardner [lists additional assumptions](https://zenodo.org/records/25700718/files/main.pdf#page=1) for the later exclusions through 36. These ranks refer to $`I+2A-J`$ over $`\mathbb F_7`$ for a hypothetical 99-graph. They are separate from the transport result in this repository.

**Lean status:** partial. [`ConwayNinetyNineTransport.lean`](../../lean/Conjectures/ConwayNinetyNineTransport.lean) proves the connectivity of unordered and ordered edges and the commuting-matrix statement with only the standard axioms. The span of the cycle space in item 2 and all of items 3–6 are not formalized. See the [formalization scope](FORMALIZATION.md).

If you use the result, please cite [Cinna Davis](https://itsdavis.com/) and the [proof in this repository](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/conway-99-transport). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
