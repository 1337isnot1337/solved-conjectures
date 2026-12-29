# Review and sources for the lower bound on fan blowups

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3232)

## Exact target

- [Marc Distel, Vida Dujmović, Gwenaël Joret, Piotr Micek, Pat Morin and David Wood, *Planar graphs in blowups of fans*](https://arxiv.org/pdf/2407.05936#page=3), Advances in Combinatorics 2026:1. Theorem 1 gives fan blowups of order $`O(\sqrt n\log^2n)`$ for planar graphs. Section 1.2 calls the results best possible, except possibly for the factor $`\log^2n`$.
- [*Product structure of $`K_5`$-minor-free graphs*, Question 6.1](https://arxiv.org/pdf/2612.21399#page=15), 14 December 2026: "Is every $`n`$-vertex $`K_5`$-minor-free graph ($`n\ge1`$) isomorphic to a subgraph of $`H\boxtimes K_{O(\sqrt n)}`$ for some outerplanar graph $`H`$, or even for some fan $`H`$?"

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/PROOF.md) shows that fans do not suffice at order $`\sqrt n`$, already for planar graphs. It does not settle the question for outerplanar graphs, and it gives no rate.

## Proof review

Claude wrote the proof. Two readers who did not develop it, an OpenAI Codex session and another Claude session, each read all of it at SHA-256 `d6a3a68966a4bb5b151f8253356a159559f349d9d747b37b9340d7046a9ec63e` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/7d3c71bfad7451e8ad1526420fa8b2aff8270486/research/planar-fan-blowups/PROOF.md)). Both passed it and found no gap. They checked these points.

- Why a set without a Lipschitz map onto an interval has only null images on the line, and the compactness argument in Lemma 1.
- The paths between good grid vertices in Lemma 2, including boxes cut off by the border of the grid and the smallest grids.
- The measure of the cells of bad vertices.
- The order in which the constants are chosen, and the final count of pendant vertices.

After the readings one sentence in the proof of Lemma 2 was reworded as a reader suggested, to state the numbers of rows and columns of a box separately. A link in the remarks now points to the published theorem on pathwidth four. Nothing else changed.

The theorem of Vituškin, Ivanov and Mel’nikov is used as published and was not proved again. One reader compared its statement with [Theorem 1.3 of Balka and Keleti](https://arxiv.org/pdf/2308.02639#page=2). The full proof is in Keleti’s paper cited on the proof page, which we could not open. We rely on the statements in three later papers, which agree.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) with a different key lemma was added later.

## Earlier work

- The upper bound and the lower bound $`\Omega(\sqrt n)`$ are in the first source above. Its table of results lists no larger lower bound.
- [Distel](https://arxiv.org/abs/2409.13248) extended the upper bound to all proper minor-closed classes, with the same logarithmic factor.
- Chung and Seymour described trees whose bandwidth is much larger than their local density. The bound here must hold after any $`O(\sqrt n)`$ vertices are deleted, which such examples do not address.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier lower bound above $`\sqrt n`$ and found none. The searches covered papers citing the sources, arXiv listings through December 2026, publication lists of the authors, title indexes of several proof repositories and data archives, forums, general web search, and both branches and the issues of this repository.

**Limits.** Social media and some preprint servers were reached only through general web search. A bounded search cannot prove that no other solution exists.
