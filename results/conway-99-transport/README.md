# Edge transport in Conway’s 99-graph problem

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Proof](PROOF.md) · [Sources and self-audit](REVIEW.md) · [Finite checks](check.py)

**Partial result.** Suppose a graph on 99 points has exactly one common neighbor for each adjacent pair and two for each distinct nonadjacent pair. Choose any edge. Repeatedly move to the opposite edge of a square. **All 693 edges must be reachable.**

This implies that the only real symmetric matrices supported on the edges and diagonal and commuting with adjacency are linear combinations of adjacency and the identity. The proof uses parity of entries in a polynomial of a Laplacian to restrict any proposed partition into unreachable sets. It also gives a transport result for the fourteen neighbors when both choices of extension are allowed at each step.

The proof assumes no symmetries of the graph. Its existence remains open. The [earlier triangle-exterior work](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/conway-99-triangle) studies a different question.

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit. There is no Lean formalization, independent mathematical review or external refereeing.

If you use the result, please cite [Cinna Davis](https://itsdavis.com/) and the [proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/PROOF.md). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
