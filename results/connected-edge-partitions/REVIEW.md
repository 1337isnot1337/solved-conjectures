# Review and sources for connected edge partitions

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3561)

## Exact target

The conjecture is Conjecture 1.1 on [page 1 of arXiv:2612.40746v1](https://arxiv.org/pdf/2612.40746v1#page=1) (24 December 2026), attributed to Jünger, Reinelt and Pulleyblank and recorded in [Catlin's survey](https://doi.org/10.1002/jgt.3190160209) of 1992:

> Every 3-edge-connected graph has an s-partition for every positive integer s, where the final part is allowed to have between 1 and s edges.

The original paper is M. Jünger, G. Reinelt and W. R. Pulleyblank, *On partitioning the edges of graphs into connected subgraphs*, [J. Graph Theory 9 (1985), 539–549](https://doi.org/10.1002/jgt.3190090416). We used the statement as given in arXiv:2612.40746. We did not have access to the full text of the two older papers.

The result refutes the conjecture for every $`s\ge53868`$. The values $`5\le s<53868`$ are not settled by it. The counterexamples are simple, cubic and 3-connected, and their number of edges is a multiple of $`s`$.

## What was already known

- Every connected graph with an even number of edges has a 2-partition (Kotzig 1957). Every 2-edge-connected graph has a 3-partition, every 3-edge-connected graph has a 4-partition, and every 4-edge-connected graph has an $`s`$-partition for every $`s`$ (Jünger, Reinelt and Pulleyblank).
- For every $`s\ge4`$ there is a simple cubic 2-edge-connected graph whose number of edges is a multiple of $`s`$ and which has no $`s`$-partition ([Barát, Blázsik, Máčajová and Mazák](https://arxiv.org/abs/2612.40746v1)). They state that their examples do not address the conjecture and that it remains open to the best of their knowledge. Their blocks with two terminals and two branches are related to the three-terminal blocks used here.
- Cubic bipartite 3-connected graphs without a Hamiltonian cycle were found by Horton. The graph with $`54`$ vertices is due to [Ellingham and Horton](https://doi.org/10.1016/0095-8956%2883%2990046-1).

## Proof review

The reviewed proof has SHA-256 `2013a5db68121d724065a5e5d1988027aec1ef97491b0d39316a19145961d66f`. The [published proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/connected-edge-partitions/PROOF.md), with SHA-256 `006b0d25ebe4b4a4b79da8f8c56404a438ce0e7bfd6603330155f93af8f7748d`, differs from it only in the wording of the sentence that defines substitution in Section 2. That sentence did not display correctly. The readers are AI sessions that took no part in the work. They read the text without running code.

- One Claude session read Sections 1 to 4 in full. It rechecked both lemmas, the arithmetic of Section 3, all five claims and the three cases of Claim 5. It found no gap.
- Two OpenAI Codex sessions, separately, read all five sections in full and rechecked the same points. One of them also compared the conjecture with page 1 of arXiv:2612.40746v1 and the existence of the 54-vertex graph with the abstract page of the 1983 paper. Neither found a gap.

All three readers took the properties of the Ellingham–Horton graph as given. These are checked by [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/connected-edge-partitions/check.py), which counts Hamiltonian cycles exactly and reproduces the known counts for four small graphs. The program also checks the graph $`B`$, the skeleton of $`G`$, the arithmetic of Section 3 for a range of $`s`$, and one small instance of the complete construction. It does not search for partitions.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Search for earlier answers

No earlier resolution was found on 27 December 2026. The search covered arXiv, DataCite, general web search, the papers listed by Semantic Scholar as citing the 1985 paper and arXiv:2612.40746, GitHub code by arXiv number and by author names, GitHub issues, a shared index of AI result collections, and both branches, issues and pull requests of this repository. A [public problem list](https://github.com/Matthew-Eucaristo/math-problems) contains the question as open.

**Limits.** OpenAlex refused our query because of a daily limit. A bounded search cannot prove that no other solution exists.
