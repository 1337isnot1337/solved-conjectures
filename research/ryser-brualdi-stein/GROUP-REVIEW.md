# Review and source notes for prescribed block counts

OpenAI Codex developed these [partial results for issue 2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443) in session 24 on 27 December 2026. The base order is fixed and the block size must be sufficiently large. [Montgomery](https://arxiv.org/pdf/2310.19779#page=3) already gives existence of an unrestricted near-transversal for large Latin squares. Here the extra conclusions are prescribed counts throughout the blocks and, in the affine case of dimension at least two, containment in a 2-plex with nearly uniform block counts.

## Independent written review

A separate Codex session, session 10, reviewed [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/GROUP-BLOCKS.md) on 27 December 2026 at SHA-256 `ff941bd626cc4b7c3dbf769b05a0be72fa6deb9a80c6a112e74f542d510284c8`. The reviewer found no gap in Theorem 1 or Theorem 2.

The reviewer checked the cited random matching theorem's error allowance and treatment of identity elements. The review also covered the disjoint swap witnesses after edits, preservation of settled sums, root deletion, signed weights, the incidence tree with one free symbol omission, divisibility by $p$, ordered pairs of distinct boxes, the doubled label, the order-two complement construction and disjointness of the layers. The review accepted the cited matching theorem and did not reprove it. It excluded priority. There is no Lean verification of these results.

## Source check

* [Müyesser and Pokrovskiy, Theorem 4.4 in the preprint](https://arxiv.org/pdf/2204.09666#page=23) is the input on independent samples. The [published article](https://doi.org/10.1007/s00222-025-01328-x) concerns perfect matchings in random subsets of groups.
* [Pula, Theorem 3](https://arxiv.org/pdf/1008.0176#page=4) gives the signed 2-weight. [Ivers](https://doi.org/10.5281/zenodo.25130596) describes the near 1-weight with a prescribed row and column. The proof here gives both constructions and checks their margins directly. The signed existence statements are prior work.
* The [target screen](https://github.com/1337isnot1337/solved-conjectures/issues/2443#issuecomment-8107803159) gives general background and access limits. Further searches used near-transversals with prescribed block counts, independent group isotopes, 2-plexes, and the random Hall–Paige theorem. I did not find the two quota statements in that search. It was a bounded check.

After review, the line break command in the two-case display moved to the beginning of the continuation line for GitHub rendering. The formula is unchanged. The resulting file has SHA-256 `6b502ef5b57675e4eb347e2318508610a297272b4f466986409059d42f335109`.
