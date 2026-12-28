# Sources and verification for commensurators of free pro-p groups of different ranks

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

The question is on [page 54](https://arxiv.org/pdf/2507.04120v3#page=54) of version 3 of *On commensurators of free groups and free pro-p groups* by Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel. It fixes a prime $`p`$ and asks for which ranks $`d,e>1`$ the groups $`\mathrm{Comm}(F_d)`$ and $`\mathrm{Comm}(F_e)`$ are isomorphic as abstract groups. The answer covers every prime and all finite ranks at least 2. The next page of the paper says that it would be enough to prove that every isomorphism is continuous. The proof shows this, and also allows two different primes.

## Results used from the literature

* Lubotzky’s theorem that a finitely generated closed subgroup of a free pro-$`p`$ group is a free factor of an open subgroup, [Theorem 3.2](https://doi.org/10.1016/0022-4049(82)90086-X). The source paper quotes it as Theorem 3.11.
* Basic properties of the scale function of [Willis](https://doi.org/10.1007/BF01450491) on a totally disconnected locally compact group. The source paper uses them in the same way in [Proposition 10.5](https://arxiv.org/pdf/2507.04120v3#page=42).
* Standard facts about free pro-$`p`$ groups, namely Schreier’s formula, torsion-freeness and centralizers of elements.

The readers took these as known.

## Mathematical readings

Two independent Codex sessions that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/free-pro-p-commensurator-rank/PROOF.md), tried to break it and compared the statement with the paper. Both found no gap. One of them suggested the present proof of Lemma 3, which is shorter than the first one, and both checked it again.

They read the version with SHA-256 `ada47a8a0a7ce628fc3e250f2bda0ea216a8b8de105124f2144415f82cfa7cea`. The published text adds one sentence in the last paragraph, on the domain of $`g`$, which a reader suggested.

These are internal readings of the mathematics. They do not judge priority.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **Citing papers.** [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2507.04120/citations?fields=title,publicationDate,externalIds&limit=100) lists two. [Le Boudec](https://arxiv.org/abs/2609.35323) treats discrete free groups and surface groups. A paper on [simple lattices](https://arxiv.org/abs/2605.09493) does not mention pro-$`p`$ groups.
* **Newer work on the same group.** [Compactly generated simple envelopes of free pro-p groups](https://hexagonmath.org/pdf/2612.03356v3) treats another question of the paper. [On commensurations of pro-C groups](https://arxiv.org/abs/2609.01234) studies common overgroups. Neither treats abstract isomorphisms.
* **Other indexes.** arXiv listings, Hexagon by the names of the source’s authors and by topic, DataCite, Crossref, web searches, the public trackers of the Omega Institute and Open Math Agents, and nine public collections of machine-assisted proofs gave nothing further. OpenAlex was over its daily limit.

Later or unindexed answers could have been missed.
