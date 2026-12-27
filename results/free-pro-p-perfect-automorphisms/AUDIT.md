# Sources and verification for determinants on free pro-p groups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statements checked

The questions are on [page 54](https://arxiv.org/pdf/2507.04120v3#page=54) of version 3 of *On commensurators of free groups and free pro-p groups* by Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel.

| Question | Status here |
| --- | --- |
| 7(a), is $`\mathrm{SAut}(\mathbf F)`$ perfect as an abstract group for a free pro-$`p`$ group of finite rank at least 3? | no for every $`p`$ and rank |
| 7(b), the same as a topological group | no for every $`p`$ and rank |
| 6(a), is $`\mathrm{Comm}(\mathbf F)`$ simple? | no for $`p\ge5`$, and for $`p=3`$ in odd rank. Open otherwise |
| 6(b), is $`\mathrm{Comm}(\mathbf F)`$ virtually simple? | open |

The proof of Theorem B uses Propositions 7.10 and 7.14 of the paper, on [page 30 and the following pages](https://arxiv.org/pdf/2507.04120v3#page=30). They bound the quotient from above. The answer to Question 7 does not use them.

## Mathematical readings

Two independent Codex sessions that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/free-pro-p-perfect-automorphisms/PROOF.md) and tried to break it. Both passed Theorems A and B and Corollary C, and compared the scope with the paper. Neither proved the cited propositions again.

They read the version with SHA-256 `4f9bae45e20801dbcb7625b2572ee017e1c272a0e33a1e5ae6010fbff828c98e`. The published text adds a byline and two clarifications that a reader suggested. Section 1 now says that the determinant comes from one integral matrix. Section 2 now says that the graph is built from the discrete free group on the chosen basis.

These are internal readings of the mathematics. They do not judge priority.

## Calculation

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/free-pro-p-perfect-automorphisms/check_determinants.py) uses a Schreier basis and exact integer determinants. For the automorphism in Theorem A it gives these values on the abelianized Frattini subgroup, as the formula predicts.

| $`p`$ | $`d`$ | Rank of $`\Phi(\mathbf F)`$ | Determinant |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 5 | 25 |
| 2 | 3 | 17 | 625 |
| 2 | 4 | 49 | 390625 |
| 3 | 2 | 10 | 50653 |

It also confirms the two determinants modulo $`p`$ in Lemma 1 for subgroups of index 3, 5 and 7. It stops with an error if any value differs from the prediction. The proofs do not depend on these runs.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer to Question 7 and no earlier determination of the quotient.

* **Citing papers.** [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2507.04120/citations?fields=title,publicationDate,externalIds&limit=100) lists two. [Le Boudec](https://arxiv.org/abs/2609.35323) treats discrete free groups and surface groups, and answers Question 5. A paper on [simple lattices](https://arxiv.org/abs/2605.09493) does not mention pro-$`p`$ groups.
* **Newer work on the same group.** [Compactly generated simple envelopes of free pro-p groups](https://hexagonmath.org/pdf/2612.03356v3) treats other questions about $`\mathrm{Comm}(\mathbf F)`$ and does not answer Question 7.
* **Related older work.** [Romankov](https://doi.org/10.1007/BF00975176) showed in 1993 that automorphism groups of free pro-$`p`$ groups are not finitely generated. The question of perfectness is different.
* **Other indexes.** arXiv listings, Hexagon, Zenodo, DataCite, public GitHub repositories and seven public collections of machine-assisted proofs gave nothing further. OpenAlex was over its daily limit.

Later or unindexed answers could have been missed.
