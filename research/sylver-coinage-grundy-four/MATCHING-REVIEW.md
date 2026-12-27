# Scope and review of the matching argument

27 December 2026. This is a written partial result on Guy’s Question 11, tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/1869#issuecomment-8113916908>. The question asks whether $`G(4)=\omega+1`$ in Sylver Coinage. See <https://doi.org/10.1080/00029890.1976.11994197> and the transcription at <https://sicherman.net/sylver/20q.html>. We used the transcription since the publisher’s text did not load.

## Mathematical checks

The independently read manuscript has SHA-256 `e7d6e7ba1a8a5b349d7b490f5c1c17c9d9200ee684bcb4cdc473289bdbb6ba16`.

* One separate OpenAI Codex session checked §§1–3 by inspection, assuming the earlier game facts and the starting conditions in §2. It checked the legal reductions, the gap from $`2k+1`$ to $`2k+3`$, the signed crossing counts and both kinds of exclusions at a failed row. In applying (2), choose the cut far enough into the indicated tail that the smaller endpoints of the backward pairs are also in it.
* A second separate OpenAI Codex session checked §4 assuming §§1–3. It checked absorption, the unresolved-value count, the periodic input and entering bit, contraction under sorting, the permutation on nonconstant columns, the two period estimates and the logarithmic bounds. Neither check found a proof gap in its scope.

The proof uses no search or numerical certificate. There is no external referee report or Lean verification of the new claims. The Lean result at <https://itsdavis.com/solved-conjectures/results/sylver-coinage-grundy-four/formalization/> concerns finite coverage after the opening 4 and the lower bound on the ordinal.

## Relation to earlier work

The earlier strip procedure and linear cutoff appear at <https://itsdavis.com/solved-conjectures/results/sylver-coinage-grundy-four/strips/> and <https://itsdavis.com/solved-conjectures/results/sylver-coinage-grundy-four/cutoff/>. They also imply the partner count used here. The question about ratios of losing pairs at <https://github.com/1337isnot1337/solved-conjectures/issues/1852> uses matchings at value zero. The new argument follows one arbitrary finite value, given the indicators for its predecessors. It gives a signed crossing criterion and reduces the growth of possible periods to permutation orders. No priority claim is made for general facts about sorting or permutation orders.

The earlier search is recorded at <https://itsdavis.com/solved-conjectures/results/sylver-coinage-grundy-four/audit/>. I compared the current catalogue and research files, including the opening 16 and the 4-pair question, and searched for the title, game, Guy, Grundy ordinals, fixed levels and the opening 4. The 2026 work at <https://mathdiscoveries.org/results/sylver-coinage-openings> studies outcomes on slices. The level-set result at <https://doi.org/10.5281/zenodo.24749417> studies the opening 3. An account at <https://yetanothermathblog.com/2026/12/17/sylver-coinage-revisited/> discusses winning openings. Those results leave the value of $`G(4)`$ undetermined.

The updated check included the seven citations returned by Semantic Scholar, Crossref, OpenCitations, DataCite, preprint and discussion searches and the registry checks summarized in the claim. Some were limited to titles or index entries, two of the seven citing records had abstracts, and OpenAlex rate-limited its citing-paper request. I found no resolution of the equality. These checks cannot establish that none exists. The problem of finding a missing value in every layer remains open here.
