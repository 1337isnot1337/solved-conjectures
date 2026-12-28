# Review and sources for optimal tree-decompositions at maximum degree four

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3419)

## Exact target

Kevin Hendrey and David R. Wood, *Optimal tree-decompositions with bags of bounded treewidth*, [arXiv 2511.22196](https://arxiv.org/abs/2511.22196), [published in Combinatorics, Probability and Computing](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/optimal-treedecompositions-with-bags-of-bounded-treewidth/A3AC29F7C32F0AD97C6526369A252637) on 24 July 2026. [Problem 1 in Section 9](https://arxiv.org/pdf/2511.22196#page=23) asks for a constant $`c`$ such that every graph of maximum degree at most $`4`$ has an optimal tree-decomposition in which every bag has treewidth at most $`c`$. The published version still lists the problem as open.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/optimal-tree-decompositions-degree-four/PROOF.md) shows that $`c=4`$ works and is best possible. It holds for every tree-decomposition that is basic in the sense of Hendrey and Wood. Problems 2 and 3 of the same section are not treated.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it at SHA-256 `5735258e4921e1c9c6f337bc3ae168aa4fb831f91f57f349086781e1a8c41ef9` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/b3bb7784bebdd9d80c1c9e31b2eb24f74fa0879f/research/optimal-tree-decompositions-degree-four/PROOF.md)), compared the statement with the source, and passed it. It checked these points.

- Lemma 1 and Lemma 2 give tree-decompositions of the same graph with a smaller vector of bag sizes.
- A vertex with three neighbours in a bag is in at most one adjacent bag.
- The last case, in which three vertices of the bag are outside the adjacent bag, and the example $`K_5`$.

The text here is the reviewed text. This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

- Hendrey and Wood prove the case of maximum degree $`3`$, and they introduce basic tree-decompositions.
- Lemma 2 is close to a known property of potential maximal cliques, due to Bouchitté and Todinca. Two non-adjacent vertices of a bag have a common neighbouring component outside the bag.
- Liu, Norin and Wood give the bound $`15`$ for tree-decompositions that need not be optimal.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier answer and found none. The searches covered the published version, the five papers that cite it in OpenAlex, among them [work on optimal tree-decompositions with bags of bounded pathwidth](https://arxiv.org/abs/2607.27601), arXiv, DataCite (which includes Zenodo and figshare), literature on minimal triangulations, general web search, and the issues of this repository.

**Limits.** A bounded search cannot prove that no other solution exists.
