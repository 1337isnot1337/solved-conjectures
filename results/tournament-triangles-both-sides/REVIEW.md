# Review and sources for cyclic triangles on both sides of a vertex

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3248)

## Exact target

[Open problems for the 2024 Barbados Graph Theory Workshop, Problem 24](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=6), in the section by Tung Nguyen, Alex Scott and Paul Seymour. The list is maintained by Tung Nguyen and dated 22 March 2024. It records no progress on this problem.

The source states the answers for chromatic number at most three and at least five and leaves four open. The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-triangles-both-sides/PROOF.md) answers that case positively for every finite tournament. It does not address Problems 25 and 26 in the same section.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read the complete argument at [research commit d12aa990](https://github.com/1337isnot1337/solved-conjectures/blob/d12aa990460cae25d7b88c90bbf0994630cedb92/research/tournament-triangles-both-sides/PROOF.md), Git blob `297f3111497abb62709623fce91119e062a54a96`, and found no gap. It checked these points.

- The wording of the source problem and its two stated thresholds.
- Lemma 3, including the reversed form with the two sides exchanged.
- Statement (2), including the case where the half $`G`$ has one vertex.
- The walk along $`G'`$, why it reaches $`x`$ before $`a`$, and the final contradiction.
- The order inside the class $`K_3`$ and the logic of the exhaustive check of the eight-vertex example.

The published proof differs from that version only in the address of one link. This is an internal mathematical review by an AI system. The proof has not been refereed. It was later [formalized in Lean](FORMALIZATION.md).

## Computation

The proof does not depend on these runs.

- The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-triangles-both-sides/check.py) verified the eight-vertex example. In a 20 second run it also built the three parts for 31,651 random tournaments with the required property and found each part transitive. In 2,693 of them no free pair exists, which is the harder case of the proof.
- A separate sampler based on a SAT solver passed on about 165,000 tournaments with 8 to 14 vertices.
- A SAT search found no tournament on at most seven vertices with chromatic number three and no vertex of the required kind. No certificate was kept, so the proof does not claim that eight is the smallest order.

## Earlier work

- [Nguyen, Scott and Seymour, *Some results and problems on tournament structure*](https://arxiv.org/abs/2306.02364) proves statement 2.12, the general theorem for both neighborhoods without an explicit bound. It uses a theorem of Harutyunyan, Le, Thomassé and Wu on [out-neighborhoods](https://arxiv.org/abs/1702.01607).
- A 2026 preprint shows that chromatic number $`10k^2`$ [forces](https://arxiv.org/abs/2610.29043) a vertex whose out-neighborhood has chromatic number more than $`k`$.
- Tournaments without a copy of $`\Delta(1,2,2)`$ are [also 3-colorable](https://arxiv.org/abs/2511.03234). This is a different class. The tournament $`\Delta(1,2,2)`$ has five vertices, so it satisfies the hypothesis here.
- The circular order in Lemma 2 is a standard fact about locally transitive tournaments.

## Search for earlier resolutions

No earlier answer was found. The search covered the related 2026 preprints on [complete pairs](https://arxiv.org/abs/2612.23355) and [cyclic triangles](https://arxiv.org/abs/2610.37920), arXiv listings through 27 December 2026, DataCite (which includes Zenodo and figshare), general web search, GitHub code, repositories and issues, the Omega tracker, Principia, open-math-agents, formal-conjectures, the campaign's local indexes of other proof collections, and both branches and the issues of this repository.

**Limits.** OpenAlex refused requests because of a rate limit, so papers citing the source were not listed there. A bounded search cannot prove that no other solution exists.
