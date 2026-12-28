# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [partial Lean proof](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Two other Claude sessions, which had not worked on it, each read the whole text with SHA-256 `7b3dcb411d40428520c90288c8a68f80f9fcf7113e0d86a88051a877f0d053d4` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/c0b7f458c9140fa67a4ca9ad0e53d5a18a4c3e19/research/thin-partitions-on-omega/PROOF.md)) and found no gap. The text published here is the text they read. Both checked these points.

- The classes for a finite set of group elements have at most $`m`$ points, up to finitely many exceptions.
- The order on conditions is transitive, and the two families of dense sets are dense.
- Two conditions with the same colouring are compatible, by Kőnig's edge colouring theorem.
- The colouring given by the filter has thin colour classes.

Both compared the question with the source. One of them also compared the definitions and Theorem 6.3.

## The question

The target is [Problem 6.7](https://arxiv.org/pdf/2004.01979v5#page=16) of Banakh and Protasov, *Set-Theoretical Problems in Asymptology*: "Is there a ZFC-example of a subgroup $`G\subseteq S_\omega`$ of cardinality $`|G|=\omega_1`$ such that the finitary coarse space $`(\omega,\mathcal E_G)`$ is 2-thin but cannot be covered by finitely many 1-thin subspaces?" Since such a group need not exist, the answer is no.

## Earlier work

The case of the continuum hypothesis follows from Theorem 6.3 of the source. Deklan Webster gave a [Lean proof](https://github.com/DRMacIver/topology-by-example/blob/cd2633004e8f/lean/TopologyByExample/OpenProblems/Resolved/TwoThinMatchingGroup.lean) of it on 20 December 2026. The [record](https://github.com/DRMacIver/topology-by-example/blob/HEAD/data/open-problems/solutions/TBE-OP-3282.yaml) there says that the consistency of nonexistence remains open. That is the statement proved here.

We found no earlier proof of it. On 27 December 2026 we searched arXiv, the papers that cite the problem list in Semantic Scholar, Crossref, DataCite with Zenodo, web search, public GitHub issues and commits, topology-by-example, Hexagon, Palomar, the OpenAI manuscript index, open-math-agents, unsolved-science, the Omega repository, Principia Math and the kiwi collection.

**Limits.** OpenAlex was over its request limit and was not searched. A bounded search cannot prove that no other solution exists.
