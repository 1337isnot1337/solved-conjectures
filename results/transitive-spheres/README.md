# Vertex-transitive Seymour orientations

Which finite orientations have the same number of vertices at directed distances one and two from each vertex? Guo, Kang and Zwaneveld ask for a classification under vertex transitivity in [Open Problem 7.4](https://arxiv.org/pdf/2603.29626v1#page=22). They allow the second sphere to be smaller. In a vertex-transitive orientation Hamidoune's [Theorem 5(i)](https://arxiv.org/pdf/0902.1680#page=7) rules out that strict inequality.

**Answer.** The examples are exactly the iterated lexicographic products of edgeless graphs, powers of directed cycles and vertex-transitive regular tournaments. Here an orientation has neither loops nor pairs of opposite arcs. A cycle power joins each vertex to the next $`k`$ vertices on a directed cycle of length greater than $`2k`$. To form a product, replace each vertex of the first factor by a copy of the second. Replace each arc of the first factor by all arcs in the same direction between the two corresponding copies.

For example, substitute a directed triangle at every vertex of a directed five-cycle. From a given vertex, the first sphere consists of one vertex of its own triangle and the three vertices of the next triangle. The second sphere consists of the other vertex of its own triangle and the three vertices two triangles ahead. Both spheres have size four.

The classification also answers [Conjecture 7.3](https://arxiv.org/pdf/2603.29626v1#page=22) in the same paper. Every Cayley orientation is vertex-transitive. The authors proved the abelian Cayley case. The argument here uses minimum vertex boundaries in the graph and its reverse. A divisibility property of minimum-boundary sets forces all vertices in a block to have the same external successors. Applying the same property to the quotient then forces complete adjacency between adjacent blocks.

- [Proof, converse and application to directed girth](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/transitive-spheres/PROOF.md)
- [Source comparison, mathematical review and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/transitive-spheres/REVIEW.md)

This is a written proof by OpenAI Codex for Cinna Davis. Two independent Codex sessions checked the mathematics.

**Lean status:** full. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) [formalized the classification, converse and girth application](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/transitive-spheres/FORMALIZATION.md) with Claude Sonnet 5.6. The argument grew out of [the directed girth campaign](https://github.com/1337isnot1337/solved-conjectures/issues/302). The unrestricted Caccetta–Häggkvist conjecture remains open.
