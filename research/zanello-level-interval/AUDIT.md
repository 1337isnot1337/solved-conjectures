# Sources and verification for Zanello’s Interval Conjecture

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. OpenAI Codex found the quartic counterexample, the quartic gap theorem and the cubic theorem for Cinna Davis’s project. Claude checked these proofs, extended the failure to every higher socle degree and wrote the program.

## Statement checked

The target is [Fabrizio Zanello, Conjecture 1.1(i), page 3](https://arxiv.org/pdf/0705.0806#page=3), published in [Journal of Algebra 321 (2009), 2705–2715](https://doi.org/10.1016/j.jalgebra.2007.09.030). For a positive integer $`\alpha`$, if $`(1,h_1,\ldots,h_i,\ldots,h_e)`$ and $`(1,h_1,\ldots,h_i+\alpha,\ldots,h_e)`$ are level h-vectors, it asserts that $`(1,h_1,\ldots,h_i+\beta,\ldots,h_e)`$ is level for every $`0\le\beta\le\alpha`$. [Page 2](https://arxiv.org/pdf/0705.0806#page=2) fixes the setting. The algebras are standard graded, Artinian and over a field of characteristic zero, and they are level when the socle lies in the last degree. There is no restriction on the codimension, type or socle degree. The counterexamples meet all of these conditions and also work in positive characteristic.

Part (ii) of the conjecture, for Gorenstein algebras, is a separate statement.

## Mathematical readings

Reviews of the pinned files are recorded in the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3162). They are internal and concern mathematical validity. The files published here differ from the reviewed blobs only in links to this repository and in the notation for five named operators, which GitHub’s renderer required. Undoing that notation change gives the reviewed blobs exactly.

* **[Quartic counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/PROOF.md)**, Git blob `c83923f41b5e15b61069c5d2f5a0b981e5143f6e`. Two independent Codex readers and Claude checked the whole proof against the source.
* **[Quartic gaps](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/GAPS.md)**, blob `c22039ed5e32ac00e204c07e793025f5f4aa2e42`. One independent Codex reader and two Claude sessions that did not write it checked the whole proof.
* **[Higher socle degrees](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/SOCLE.md)**, blob `202d07f26e378e44bb6c88212d6384a0244d0750`. An independent Codex reader and a Claude session other than the author’s checked the whole proof. The Claude reader also enumerated the two monomial ideals for three to five variables and socle degrees five to eight, and found the dimensions in formula (7).
* **[Cubic theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/CUBIC.md)**, blob `117cccf70a5490baa10595b6e04f6cf4674d3460`. One independent Codex reader and two Claude sessions checked all seven sections. The Claude readings re-expanded the polynomial inequalities that finish Section 7.

The readers looked for errors in the arguments and did not judge priority.

## Calculation

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/check_level_gaps.py) builds each family as sums of divided-power monomials, contracts them by every monomial dividing a term and finds the dimensions by exact elimination. It confirms 35 Hilbert functions, in characteristics zero, two, three and five and through socle degree six. It also checks the numerical conditions of the [higher-degree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zanello-level-interval/SOCLE.md). The proofs do not depend on it, and it does not test the missing values.

## Search for earlier resolutions

The search ran on 27 December 2026 UTC. It found no earlier counterexample to part (i) and no earlier determination of the socle degrees in which it holds.

* **The author’s own account.** Zanello’s [2022 paper, page 8](https://arxiv.org/pdf/2210.09447#page=8) says both conjectures have resisted all attempts at a proof or a counterexample. The [survey by Migliore, Nagel and Zanello, page 8](https://arxiv.org/pdf/1204.5247#page=8) calls the level case wide open and explains why the counterexample for pure O-sequences does not settle it.
* **Citing papers.** [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:0705.0806/citations?fields=title,publicationDate&limit=1000) lists 14 records and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1016/j.jalgebra.2007.09.030) lists 12. The latest is the 2022 paper above. The others concern Gorenstein algebras, pure O-sequences, pure complexes and differential posets.
* **Other indexes.** arXiv listings for level algebras and level Hilbert functions, Crossref, DataCite and Zenodo gave nothing further. Conjectures.io could not be reached.
* **Public proof collections.** The [type-two projection theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e89d4a3912c078e21f8fd5851885930fe3a0ffa6/results/algebra-and-coding/s0988-zanello-type-two-penultimate-interval/PROOF.md) and [Alexander’s support bounds](https://github.com/ascendnoosphere/Stuff/blob/f8bd392a4bd99d0fc15418303176c80aa6d9dd51/Dec20/ContractionRanks.tex) let the other entries vary. A [census of cubic level functions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e89d4a3912c078e21f8fd5851885930fe3a0ffa6/results/algebra-and-coding/s0103-fixed-socle-level-hilbert-census/PROOF.md) overlaps with part of the cubic theorem. An [archived paper on middle entries](https://github.com/Toolbloxindex/solved-problems/blob/419e70b23b4d41bb4c68d8503452dad6369135e9/research/stanley-zanello-gorenstein-interval/PROOF.md) treats special cases of part (ii). GitHub code and issue searches for the paper’s arXiv number and the name of the conjecture gave no other relevant result.
* **This collection.** No other result or issue on either branch concerns part (i). [Issue 3170](https://github.com/1337isnot1337/solved-conjectures/issues/3170) tracks separate work on part (ii).
