# Review and sources for tree-decompositions of 3-dimensional grids

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3411)

## Exact target

[Chun-Hung Liu, Sergey Norin and David R. Wood, *Product Structure and Tree-Decompositions*](https://arxiv.org/abs/2410.20333), 2024. [Open Problem 4.30 on page 39](https://arxiv.org/pdf/2410.20333#page=39) asks whether 3-dimensional triangulated grids have bounded tree-treewidth. Theorem 4.29 of that paper shows that a larger parameter, which uses two tree-decompositions of the whole graph, is unbounded for these grids. This does not answer the question, because the tree-decompositions of the single bags need not come from one tree-decomposition of the whole graph.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-treewidth-3d-grids/PROOF.md) shows that the answer is no, for every triangulation. Corollary 3 on maximum degree $`7`$ depends on the construction that Liu, Norin and Wood quote on [page 40](https://arxiv.org/pdf/2410.20333#page=40). It was not checked again here.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it and passed it. It suggested a version of Theorem 2 without a purity condition, which matches the source exactly in Section 4. The reader then checked the changed passages and passed the final text at SHA-256 `38719ac3922a531282426ea8b9542397659cbd756e107d34cbac36273b6c2d0c` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/b3bb7784bebdd9d80c1c9e31b2eb24f74fa0879f/research/tree-treewidth-3d-grids/PROOF.md)). It checked these points.

- The fixed-point argument in Lemma 1, also for disconnected complexes and repeated members of the family.
- The gluing of the complex $`Y`$, the contractible subcomplexes, and the bound $`2k`$, also at points of the glued trees and of the added edges.
- The map to $`Y`$ on simplices of every dimension.
- The reduction to spanning trees, the simply connected unions and the final count.

The text here is the reviewed text. This is an internal mathematical review by an AI system. The proof has not been refereed. A partial [Lean formalization](FORMALIZATION.md) was added after this review.

## Earlier work

- Lemma 1 is a case of a theorem in an [unpublished note of Norin](https://www.math.mcgill.ca/snorin/papers/HighDBrambles.pdf). The proof here is self-contained.
- The family of subcomplexes in Section 3 is the bramble that Liu, Norin and Wood use for Theorem 4.29. They take it from work of Eppstein, Hickingbotham, Merker, Norin, Seweryn and Wood.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier answer and found none. The searches covered the 13 papers that cite the source in OpenAlex, arXiv, DataCite (which includes Zenodo and figshare), general web search, and the issues of this repository. The closest later papers are on [optimal tree-decompositions](https://arxiv.org/abs/2511.22196) and on [iterated treewidth](https://arxiv.org/abs/2612.04784). Neither has a statement on these grids.

**Limits.** Semantic Scholar and Crossref were rate limited, and OpenCitations returned no record. A bounded search cannot prove that no other solution exists.
