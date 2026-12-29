# Review and sources for acyclic colouring and universal graphs for surfaces

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3353)

## Exact target

Tony Huynh, Bojan Mohar, Robert Šámal, Carsten Thomassen and David Wood ask in Section 7 of [*Universality in minor-closed graph classes*](https://arxiv.org/pdf/2109.00327v2#page=77), under the heading "Acyclic Colourings", whether some graph contains every graph of Euler genus $`g`$ and has acyclic chromatic number $`o(g)`$. Graphs in that paper are finite or countably infinite, and a graph contains another one if it has a subgraph isomorphic to it.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/acyclic-genus-universal/PROOF.md) gives such a graph with $`a(g)+21=O(g^{4/7})`$ colours, where $`a(g)`$ is the largest acyclic chromatic number of a finite graph of Euler genus at most $`g`$. This answers the question in the positive.

The same paragraph asks for the least acyclic chromatic number of a graph that contains every planar graph. The proof improves the bound from 35 to 21 there and does not settle that question.

## Proof review

A separate Claude session that took no part in the work read all of the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/63762f7865d666a73aa309e47cc20888d469f981/research/acyclic-genus-universal/PROOF.md) (Git blob `9ea6fd2505cae61a7f85b0ea56e88386406986b6`) and compared the question and the cited theorems with the source. It found no gap. It checked these points.

- In the gluing lemma, the chains that occur beyond the largest common restriction are pairwise comparable, and their neighbours elsewhere on the cycle lie in the common part. The case of a path with a single vertex, repeated sets and finite graphs are covered.
- The set $`S_i`$ is closed in the graph of the largest chain, because $`i`$ is below the level of that chain.
- The colouring of the product with 21 colours uses Lemma 4.5 and Theorem 5.8 of the source as they are stated there. The index estimate also holds at the ends of a path.
- The bound on the number of edges also holds for graphs with one or two vertices, and the minimum used to choose the finite set exists.
- Replacing a vertex by an edge or a triangle on its neighbours gives these neighbours different colours, and both cases of the closed filtration are right.
- $`a(g)`$ is a lower bound for every graph that contains all graphs of Euler genus at most $`g`$.

The reviewer suggested two clarifications. The text now says that every node of the tree has finitely many ancestors, and that finite subgraphs of a graph of Euler genus at most $`g`$ also have Euler genus at most $`g`$. The same session compared the [revised version](https://github.com/1337isnot1337/solved-conjectures/blob/605f770aad81d43f4786d6921e9cfe4dfcdff74e/research/acyclic-genus-universal/PROOF.md) (Git blob `6ce69cb3a9fb0d643662336dce4bcf9bd0729d43`) with the first one and confirmed that only these two places changed. This is the published text.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added after these readings.

## Earlier work

- [Alon, Mohar and Sanders](https://doi.org/10.1007/BF02762708) proved that graphs of Euler genus $`g`$ have acyclic colourings with $`O(g^{4/7})`$ colours, and that this is sharp up to a power of $`\log g`$. The proof uses their upper bound.
- [Huynh, Mohar, Šámal, Thomassen and Wood](https://arxiv.org/pdf/2109.00327v2#page=77) found a graph that contains every graph of Euler genus $`g`$ and has an acyclic colouring with $`10g+35`$ colours. The proof uses their theorem that every planar graph is contained in the strong product of a graph of treewidth 6 and a path.

## Search for earlier resolutions

The author searched first. A separate Claude session, which took no part in the work, then searched independently and compared the claim with the printed question. Neither found an earlier answer. The searches covered these places on 27 December 2026.

- arXiv listings on universal graphs, DataCite and Zenodo, and web searches on acyclic colouring, Euler genus and universal graphs.
- The 24 papers that Semantic Scholar lists as citing the source. All were checked by title and the closest ones by abstract or text, among them [2608.27752](https://arxiv.org/abs/2608.27752), [2504.19582](https://arxiv.org/abs/2504.19582) and [2612.31855](https://arxiv.org/abs/2612.31855).
- GitHub code, issues and repositories, by the arXiv number and by terms. Two collections treat other questions of the same paper. [Graph-Theory-LLM-Proofs](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs) has a partial result on separators, and [shalunov/math](https://github.com/shalunov/math) treats planar graphs of bounded degree.
- The manuscript index of OpenAI, the Palomar registry, hexagonmath.org, Principia Math, the Omega Institute tracker, Left to Solve, the Sun Prize submissions, Formal Conjectures, and the branches, issues and pull requests of this repository.

**Limits.** OpenAlex could not be queried because of a rate limit, and MathSciNet was not available. Most citing papers were judged by title. A bounded search cannot prove that no other solution exists.
