# Sources, reviews and checks

## Statement and source

- M. Tkačenko, [Generating dense subgroups of topological groups](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=18), Topology Proceedings 22 (1997), 533–582. Problem 1.5 on page 549 reads: "Does every linearly orderable topological group have a (closed) suitable set?" The text before it says that a positive answer is very likely.
- F. Lin, J. He, J. Yang and C. Liu, [Suitable sets for topological groups revisited](https://arxiv.org/pdf/2508.13443v2#page=2), version of 22 April 2026. The question is listed as open in Problem 1.2. Problem 4.1 there is a reformulation. It also quotes Problem 4.4 of Sanchis and Tkachenko (Problem 4.10) and states Theorem 4.21.
- M. Sanchis and M. Tkachenko, [Suitable sets for subgroups of direct sums of discrete groups](https://doi.org/10.1016/S0022-4049(01)00120-7). We had no access to the full text and rely on the quotation of Problem 4.4 in the preprint.
- The club guessing theorem is due to Shelah. The statement we use is a case of [Theorem 1.1 in a note of D. Soukup and L. Soukup](https://arxiv.org/pdf/1003.4670#page=1), which gives the references. The proof is included in Section 1.

## The conflict with a preprint

Theorem 4.21 of arXiv 2508.13443v2 and the theorem here cannot both be true. The preprint derives Theorem 4.21 from Lemma 4.17, whose proof begins with the sentence "Clearly, $`B`$ is closed". Section 4 of our proof shows that this lemma fails for the group constructed here. For $`\tau=\omega`$ Theorem 4.21 is not affected, since the groups are metrizable.

## Prior work

Searches on 27 December 2026 covered arXiv, Crossref, DataCite, Zenodo, web search, both branches and the issues of this repository, and the registries in the [venue list](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md). None gave an answer to the question or an ordered group without a suitable set. A 2025 paper on [gyrogroups](https://arxiv.org/abs/2507.10909) also lists the question as open. We did not have access to the full texts of all papers citing Sanchis and Tkachenko.

## Reviews

A Claude Opus 5.6 session which had no part in the work read the whole proof on 27 December 2026 and found no gap. It then checked the later changes, which are the remark on groups with an $`\omega^\omega`$-base and the note on a misprint in the preprint. It also compared Theorem 4.21 and its quoted proof with the preprint. It did not check the search for earlier work. The final text checked has SHA-256 `f50dfa2897f0fcb1f99da2291a67e13c480e6806d4a090d44eaf8a5a2786dd73` and is the published one.
