# Review and sources for the least graph containing every planar graph

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3338)

## Exact target

Tony Huynh, Bojan Mohar, Robert Šámal, Carsten Thomassen and David Wood ask in Section 7 of [*Universality in minor-closed graph classes*](https://arxiv.org/pdf/2109.00327v2#page=77), under the heading "Minimality", whether some graph contains every planar graph and is a subgraph of every graph that contains every planar graph. Graphs in that paper are finite or countably infinite, and a graph contains another one if it has a subgraph isomorphic to it.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/least-planar-universal/PROOF.md) gives two graphs that contain every planar graph and have no common subgraph that does so. This answers the question in the negative.

Linda Cook’s entry in the [problem list of the MATRIX–IBS workshop](https://dimag.ibs.re.kr/home/cook/wp-content/uploads/sites/14/2026/09/Open_Problems_Matrix_IBS_2023-tinyupdate2026.pdf#page=25) (Problem 34.1) cites the same question and asks for a "minimal" graph. The remarks at the end of the proof say what this word can mean. One reading is trivial, one is the question above, and one is not treated.

## Proof review

An OpenAI Codex session that took no part in the work read all of the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/435ef8ed9a9cc2d2302e82a4c18c79f587bb8d74/research/least-planar-universal/PROOF.md) (Git blob `474ef80d1dae81a4f04c2c6393eb0f029f444b4d`). It confirmed the convention on countable graphs and the wording of the question, and found no gap. It checked these points.

- In the first graph, two new vertices per triple are enough, also for embeddings that are not induced.
- The rest of a tube always lies in the face with four sides, and two continuations inside one planar graph have to agree step by step.
- The lists of common neighbours of opposite rim vertices are right. The argument on faces also covers the case where the separating set is a path with three vertices.
- Restrictions of chains are chains, the edge count in the second graph charges every edge to a strong set, and vertices from incomparable chains give a forbidden split even if the chains have nothing in common.
- Both continuations are compared inside the same finite planar graph, and the three extra letters are enough.
- The bound on prefixes needs no assumption on how the embeddings are chosen, because it uses outer measure.

The published proof is identical to the version that was read. The reviewer did not check priority or other readings of the word "minimal".

The authors also ran a [small computer check](https://github.com/1337isnot1337/solved-conjectures/blob/435ef8ed9a9cc2d2302e82a4c18c79f587bb8d74/research/least-planar-universal/check.py) of Lemmas 3, 4 and 5 for short words. It includes two cases outside the lemma in which the statement fails, as it should. The proof does not depend on it.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

- [Pach (1981)](https://doi.org/10.1016/S0195-6698(81)80043-1) proved that no planar graph contains every planar graph, which answered a question of Ulam.
- [Huynh, Mohar, Šámal, Thomassen and Wood](https://arxiv.org/abs/2109.00327) proved that every graph containing all planar graphs has an infinite complete minor. They constructed several such graphs with good sparsity properties and noted that a least one would have to be a common subgraph of these.
- [Krill](https://arxiv.org/abs/2203.12643), [Bastide and coauthors](https://arxiv.org/abs/2504.19582) and [Huynh and coauthors](https://arxiv.org/abs/2608.27752) study universal graphs for other relations, finite graphs and graphs of bounded path-width.

## Search for earlier resolutions

The author searched first. A separate Claude session, which took no part in the work, then searched independently and compared the claim with the printed question. Neither found an earlier answer. The searches covered these places on 27 December 2026.

- arXiv listings on universal graphs, DataCite and Zenodo, and web searches on least and minimal graphs that contain every planar graph.
- The 24 papers that Semantic Scholar lists as citing the source. All were checked by title and the closest ones by abstract or text, among them [2608.27752](https://arxiv.org/abs/2608.27752), [2504.19582](https://arxiv.org/abs/2504.19582) and [2612.31855](https://arxiv.org/abs/2612.31855).
- GitHub code, issues and repositories, by the arXiv number and by terms. Two collections treat other questions of the same paper. [Graph-Theory-LLM-Proofs](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs) has a partial result on separators, and [shalunov/math](https://github.com/shalunov/math) treats planar graphs of bounded degree.
- The manuscript index of OpenAI, the Palomar registry, hexagonmath.org, Principia Math, the Omega Institute tracker, Left to Solve, the Sun Prize submissions, Formal Conjectures, and the branches, issues and pull requests of this repository.

Two recent works by Henriksson, [2612.07656](https://arxiv.org/abs/2612.07656) and [Finite diagrams and countable universal graphs](https://doi.org/10.5281/zenodo.25132678), study universal graphs for finitely many forbidden finite subgraphs. They do not treat this question.

The catalogue of open problems in Graph-Theory-LLM-Proofs still listed this question as open in November 2026.

**Limits.** OpenAlex could not be queried because of a rate limit, and MathSciNet was not available. Most citing papers were judged by title. A bounded search cannot prove that no other solution exists.
