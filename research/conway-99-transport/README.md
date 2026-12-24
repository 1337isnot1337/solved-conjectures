# Edge transport in Conway’s 99-graph problem

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Sources and self-audit](REVIEW.md) · [Finite checks](check.py)

[Lean proof of the two real square spans](SQUARES.md) verifies Section 4 of the ordered-edge argument, including the dimensions 595 and 594.

**Partial result.** Suppose a graph on 99 points has exactly one common neighbor for each adjacent pair and two for each distinct nonadjacent pair. Start at an edge with an arrow drawn on it. Move to the opposite edge of a square, keeping the arrow parallel. **All 1,386 ordered edges must be reachable**, including the initial edge with its arrow reversed.

1. [Unordered edges](PROOF.md). Parity of a polynomial of a Laplacian forces all 693 edges into one component under opposite-edge moves.
2. [Ordered edges and square boundaries](DIRECTED.md). Counting three-step walks rules out a consistent choice of parallel orientations. Every real matrix supported on the edges and diagonal and commuting with adjacency is a linear combination of adjacency and the identity. The oriented boundaries of squares span the real cycle space.
3. [Covers](COVERS.md). Every connected graph cover in which the squares lift to closed squares is finite, even when triangles need not close. Equivalently, filling the squares alone gives a complex with finite fundamental group.
4. [Integral and odd-characteristic square ranks](RANK.md). Alternating square vectors have rank 594 over every field of odd characteristic, answering a question from Wave 181 of the YesterdaysLemon archive. Over the integers they generate four times every vector in the unsigned incidence kernel.

The proof assumes no symmetries of the graph. Its existence remains open. The [earlier triangle-exterior work](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-99-triangle) studies a different question.

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit. Lean covers the [two real square spans](SQUARES.md) and, in the [published module](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/FORMALIZATION.md), edge transport and the commuting matrices. The covers and the integral and odd-characteristic ranks are not formalized. There is no independent mathematical review or external refereeing.

If you use the result, please cite [Cinna Davis](https://itsdavis.com/) and the [proof in this repository](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-99-transport). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
