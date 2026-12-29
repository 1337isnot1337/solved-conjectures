# Review and sources for the apex-forest theorem

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3273)

## Exact target

- [Marc Distel, Vida Dujmović, David Eppstein, Robert Hickingbotham, Gwenaël Joret, Piotr Micek, Pat Morin, Michał Seweryn and David Wood, *Product structure extension of the Alon–Seymour–Thomas theorem*, Section 5](https://arxiv.org/pdf/2212.08739#page=14), published in the SIAM Journal on Discrete Mathematics (2024). The first two problems there ask to determine $`f(\mathcal G)`$ for a given proper minor-closed class, and whether every $`n`$-vertex planar graph is contained in $`H\boxtimes K_m`$ for some apex-forest $`H`$ and $`m\in O(\sqrt n)`$. Page 2 of the paper defines $`f`$.
- Kaiyang Lan, Zhen Liu and Chuanshu Wu, *Product structure of* $`K_5`$*-minor-free graphs*, [Question 6.2](https://arxiv.org/pdf/2612.21399#page=15), 14 December 2026, asks for treewidth at most two for graphs without a $`K_t`$ minor, for every $`t\ge6`$.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/PROOF.md) answers all three. It gives an apex-forest for every proper minor-closed class. With Proposition 1 of the first paper, $`f(\mathcal G)`$ is at most one for bounded treewidth and exactly two otherwise.

It does not answer Question 6.1 of the second paper, which asks for an outerplanar graph $`H`$. Fans are ruled out by [another result here](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/README.md). Other outerplanar graphs are not decided. The constants in the proof are not optimized and are not given explicitly.

## Proof review

Claude wrote the proof. Two readers who did not develop it, an OpenAI Codex session and another Claude session, each read all of it at SHA-256 `1d34f6b2bdcb6dad88d0bab3265584de9293f6fd1ea3155522cbfd47cde4ab23` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/baae595b73dc6020414740e6ac08d450d7397035/research/apex-forest-blowups/PROOF.md)). Both passed it and found no gap in the argument. They checked these points.

- Both proofs of Lemma 1. The Codex reader compared the general case with the cited statements in [Kelner, Lee, Price and Teng](https://arxiv.org/pdf/1008.3594).
- The order of the parallel copies in Lemma 2 and the expectations there.
- The choice of the degree thresholds in Lemma 4.
- The growth of the measures under a cut, including the new fronts.
- The proof that the bags form a tree-partition, with all shifts between rounds.
- The counts of cuts in Lemma 8, the induction in Lemma 9, and the final bounds for the deleted set and for every part of the bags.

After the readings the text was made more precise as the Codex reader asked. Regions of different rounds now count as different objects, empty bags are allowed, and some statements now name the vertices or cases that they exclude. The lemmas and the arguments are otherwise unchanged.

A small numerical test of Lemma 4 on 300 random degree sequences found no violation. The proof does not depend on it.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

- The first source proves $`f(\mathcal G)\le4`$ in general and $`f\le2`$ for graphs without a $`K_{3,t}`$ minor, which includes planar graphs. [Distel](https://arxiv.org/abs/2510.09063) proves $`f(\mathcal G)\le3`$ in general. The second source proves $`f\le2`$ for graphs without a $`K_5`$ minor.
- [Lingyu Lv and Huayue Liu](https://link.springer.com/article/10.1007/s40840-026-02106-5) prove the apex-forest statement for planar graphs with $`O(\sqrt{kn})`$ in place of $`O(\sqrt n)`$, where $`k`$ is the greatest length of a cycle inside a layer of a breadth-first search. We consulted the abstract only.
- [Fans](https://arxiv.org/abs/2407.05936) are special apex-forests. They work for all proper minor-closed classes with an extra factor $`\log^2n`$ ([source](https://arxiv.org/abs/2409.13248)).
- [Treewidth 2 in the planar graph product structure theorem](https://arxiv.org/abs/2411.00343) uses products of two apex-forests. It concerns a different statement without a bound of order $`\sqrt n`$.
- The tools are circle packings, the spreading weights of Kelner, Lee, Price and Teng, the padded partitions of Klein, Plotkin and Rao, and the separator theorem of Alon, Seymour and Thomas.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier answer and found none. The searches covered papers citing the sources, arXiv listings through December 2026, publication lists of the authors, DataCite (which includes Zenodo and figshare), Hexagon, Palomar, the Omega tracker, several collections of machine-written proofs, GitHub, general web search, and both branches and the issues of this repository.

**Limits.** Social media and some preprint servers were reached only through general web search. A bounded search cannot prove that no other solution exists.
