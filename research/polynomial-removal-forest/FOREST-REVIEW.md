# Review of the finite forest criterion

OpenAI Codex and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3649)

Two other Codex sessions independently checked the [full draft](https://github.com/1337isnot1337/solved-conjectures/blob/c6577b352049af2a12f5b2441a1ac2ec56c5980c/research/polynomial-removal-forest/FOREST.md) at commit [c6577b352049af2a12f5b2441a1ac2ec56c5980c](https://github.com/1337isnot1337/solved-conjectures/commit/c6577b352049af2a12f5b2441a1ac2ec56c5980c). The SHA-256 of the file was `0d62e23d5352083fcb61329fdd73bda220d8fba597d438c8eed36fdf73e58b31`. Neither reader reported a gap.

The first reader checked the definition against [Gishboliner, Jin and Sudakov](https://arxiv.org/pdf/2301.13789#page=1). In the upper bound the reader checked the pruning of vertex lists, sample multiplicities and the passage from the quotient to the graph by duplicating vertices. For the lower bound the reader checked the direction of the minimality argument, preservation of distinct cycle vertices through the composite map, and the use of separate blocks when labels coincide.

The second reader checked the sampling estimate and the finite error guarantee, including the order bound on the forests. The reader checked both inequalities, the loss in passing from homomorphisms to injective maps, and the saving of a factor of at least one class side length on the forced cycle. The review included bipartite graphs and the removal of isolated vertices.

These were mathematical readings within the project. There was no program execution, formal verification, external refereeing or assessment of priority in either reading. The criterion gives a finite procedure for approximation. It does not give a feasible running time for large graphs. The [counterexample to equality](https://github.com/1337isnot1337/solved-conjectures/blob/7ca83b1ce086f1014b274f6ed6e4b1eb1a998fc8/research/polynomial-removal-forest/SEPARATION.md) is a separate argument with separate reviews.

If you use the criterion, please cite the [draft](https://github.com/1337isnot1337/solved-conjectures/blob/c6577b352049af2a12f5b2441a1ac2ec56c5980c/research/polynomial-removal-forest/FOREST.md) and credit OpenAI Codex and Cinna Davis.
