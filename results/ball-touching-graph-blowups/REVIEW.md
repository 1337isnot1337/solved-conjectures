# Review and sources for the theorem on touching graphs of balls

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3307)

## Exact target

[Zdeněk Dvořák and David R. Wood, *Product structure of graph classes with strongly sublinear separators*](https://arxiv.org/abs/2208.10074), Innovations in Graph Theory (2025). [Open Problem 6 on page 5](https://arxiv.org/pdf/2208.10074#page=5) asks the following for a hereditary class with separation number $`O(n^{1-\epsilon})`$. Is there a constant $`c`$ such that every $`n`$-vertex graph in the class is contained in $`H\boxtimes K_m`$ for some graph $`H`$ of treewidth at most $`c`$ and some $`m\in O(n^{1-\epsilon})`$? [Page 22](https://arxiv.org/pdf/2208.10074#page=22) lists unsolved special cases of particular interest. The first one is the class of touching graphs of balls in $`\mathbb R^3`$, with $`m\in O(n^{2/3})`$. A [problem page of Pat Morin](https://patmorin.github.io/houdrouge.html) also lists it as open.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ball-touching-graph-blowups/PROOF.md) answers this case with an apex-forest $`H`$, so with $`c=2`$. It covers every dimension $`d\ge2`$ and all intersection graphs of fat convex bodies of bounded ply.

It does not answer Open Problem 6 in general. It also does not answer the other cases on page 22, which are string graphs, $`k`$-crossing-degenerate graphs and graphs of bounded layered treewidth. The constants are not given explicitly.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it at SHA-256 `82cad1ab7af6109f3b28ca48db6d813aad693922ad26b1a2565ae4d2a97714b9` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/557baa54ef474d185bab0fd186a9fb80be3a38fe/research/ball-touching-graph-blowups/PROOF.md)), compared the statement with the source, and passed it. It checked these points.

- Both volume comparisons in Lemma 1, with repeated centers and with bodies that reach in from outside.
- The depth argument for the parallel copies and the simultaneous bounds on all costs.
- How the measures change between cuts and between rounds.
- The threshold sums in Lemma 4 for $`p\gt2`$ and the endpoint $`p=2`$.
- The induction over regions, the position of every edge in the tree-partition, and the final counts with all exponents.

The same session had also read the earlier [proof for minor-closed classes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/PROOF.md), whose structure is used here. After the reading, Remark 3 was changed to name all hypotheses of Theorem 2, as the reader asked, and links were added at the top. Nothing else was changed.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

- [Miller, Teng, Thurston and Vavasis](https://doi.org/10.1145/256292.256294) prove the separator bound $`O(n^{1-1/d})`$ for touching graphs of balls and for $`k`$-nearest-neighbour graphs in $`\mathbb R^d`$. Random spheres are also their main tool.
- Dvořák and Wood prove for all classes in Open Problem 6 that $`H`$ can have tree-depth $`O(\log\log n)`$ with $`m\in O(n^{1-\epsilon})`$, and bounded tree-depth with $`m\in O(n^{1-\epsilon+\delta})`$ for every $`\delta\gt0`$.
- For planar graphs, which are touching graphs of discs, treewidth two was shown by [Distel and coauthors](https://arxiv.org/abs/2212.08739).
- [Merker, Scherzer, Schneider and Ueckerdt](https://arxiv.org/abs/2409.01732) note that triangle-free intersection graphs of unit balls in $`\mathbb R^3`$ are not contained in strong products of a path with graphs of bounded treewidth. That is a different target. Here the path is replaced by a complete graph that grows with $`n`$.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier answer and found none. The searches covered papers citing the source, arXiv titles and texts, the journal page, OpenCitations, DataCite (which includes Zenodo and figshare), Hexagon, Palomar, several collections of machine-written proofs, GitHub, general web search, and both branches and the issues of this repository.

**Limits.** Some citation services were rate limited for one of the two searches. Social media was reached only through general web search. A bounded search cannot prove that no other solution exists.
