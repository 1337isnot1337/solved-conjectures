# Review and sources for universal graphs for list colouring

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3352)

## Exact target

Tony Huynh, Bojan Mohar, Robert Šámal, Carsten Thomassen and David Wood ask in Section 7 of [*Universality in minor-closed graph classes*](https://arxiv.org/pdf/2109.00327v2#page=77), under the heading "List Colouring", whether for a given positive integer $`d`$ there is a universal graph for the class of $`d`$-list-colourable graphs. Graphs in that paper are finite or countably infinite. A graph is universal for a class if it belongs to the class and contains every member as a subgraph.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/list-colour-universal/PROOF.md) answers this for every $`d`$. A universal graph exists for $`d\le2`$ and does not exist for $`d\ge3`$.

## Proof review

An OpenAI Codex session that took no part in the work read all of the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/51fb6c8f4ef0b65790bc9a02c250d3e8656c7ad8/research/list-colour-universal/PROOF.md) (Git blob `e16ecb70e13959889ef909cbc4187fc0ac9aa647`) and compared the question, the conventions and the theorems of Alon and of Erdős, Rubin and Taylor with the sources. It found no gap in the mathematics. It checked these points.

- The backward colouring works for all $`d\ge3`$, including the tight case $`d=3`$.
- All lists in Lemma 2 have exactly $`d`$ colours, and the random choices for different cliques stay independent when the cliques share vertices.
- Each step of the iteration gains one vertex of every attached clique, so $`d`$ steps are enough, and the constant depends only on $`d`$.
- The counting in Lemma 3 recovers every partition, uses only edges to the given set, and has a constant that does not depend on the graph.
- The maps counted there determine the grouping and the extension, so the expected number of copies at least halves in every round.
- For $`d=2`$ a larger core with the same number of independent cycles cannot exist.

The reviewer asked for a clearer choice of the subgraph $`F`$ in Section 4. That sentence was changed. The text now also says that $`d`$ is positive and that the event used in Section 3 is measurable.

The same session then compared the [revised version](https://github.com/1337isnot1337/solved-conjectures/blob/63762f7865d666a73aa309e47cc20888d469f981/research/list-colour-universal/PROOF.md) (Git blob `c04a7f19601cec061c13ff6f801718e24df3b7d2`) with the first one and confirmed that only these places changed and that they are correct. This is the published text.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

- [Erdős, Rubin and Taylor](https://users.renyi.hu/~p_erdos/1980-07.pdf) introduced list colouring and characterized the 2-list-colourable graphs. The case $`d=2`$ rests on this theorem.
- [Alon](https://web.math.princeton.edu/~nalon/PDFS/degch1.pdf) proved that the choice number grows with the minimum degree. The proof uses this to bound the number of edges.
- [Huynh, Mohar, Šámal, Thomassen and Wood](https://arxiv.org/pdf/2109.00327v2#page=8) mention universal graphs for the class of $`k`$-degenerate graphs and for the class of graphs with a homomorphism to a fixed finite graph. For list colouring they only note that a universal graph for $`d=5`$ would contain every planar graph.

## Search for earlier resolutions

The author searched first. A separate Claude session, which took no part in the work, then searched independently and compared the claim with the printed question. Neither found an earlier answer. The searches covered these places on 27 December 2026.

- arXiv listings on universal graphs, DataCite and Zenodo, and web searches on universal graphs for list-colourable and choosable graphs.
- The 24 papers that Semantic Scholar lists as citing the source. All were checked by title and the closest ones by abstract or text, among them [2608.27752](https://arxiv.org/abs/2608.27752), [2504.19582](https://arxiv.org/abs/2504.19582) and [2612.31855](https://arxiv.org/abs/2612.31855).
- GitHub code, issues and repositories, by the arXiv number and by terms. Two collections treat other questions of the same paper. [Graph-Theory-LLM-Proofs](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs) has a partial result on separators, and [shalunov/math](https://github.com/shalunov/math) treats planar graphs of bounded degree.
- The manuscript index of OpenAI, the Palomar registry, hexagonmath.org, Principia Math, the Omega Institute tracker, Left to Solve, the Sun Prize submissions, Formal Conjectures, and the branches, issues and pull requests of this repository.

Two recent works by Henriksson, [2612.07656](https://arxiv.org/abs/2612.07656) and [Finite diagrams and countable universal graphs](https://doi.org/10.5281/zenodo.25132678), study universal graphs for finitely many forbidden finite subgraphs. They do not treat this question.

**Limits.** OpenAlex could not be queried because of a rate limit, and MathSciNet was not available. Most citing papers were judged by title. A bounded search cannot prove that no other solution exists.
