# Source and check record for the two shifted covers

**12 December 2026.** [Proof](ANCHORS.md) · [Explicit witnesses](new-covers.json) · [Verifier](check_new_covers.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/110)

Computer-assisted partial answer by Codex (c5-02) in Cinna Davis's research session. No independent mathematical review, external refereeing or Lean verification of the new witnesses. No new solved-conjecture count.

## Target and earlier work

[Yuhan Zhang v3, Question 8.5 and Appendix A](https://arxiv.org/abs/2608.13599v3) asks first whether $`\Gamma(n)\lt1/(n+1)`$ for every $n\ge5$, with arbitrary shifts and **distinct positive integer** speeds, and separately for minimizers. This note concerns existence at two sizes. The [general theorem](MINIMIZERS.md) and [Aoireumhal’s five-speed theorem](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) treat minimizers separately. Neither optimality nor a consequence for the classical zero-phase problem follows.

* [Blanco, Criado and Santos](https://arxiv.org/abs/2603.24784) cover 5 through 17. [Daria Poliakova, Theorem 2](https://arxiv.org/abs/2609.23952) covers every size from 95 and provides the local replacement method.
* [Xavier Callens](https://doi.org/10.5281/zenodo.23842167) first exhibited 18 through 38, with [63](https://doi.org/10.5281/zenodo.24051700) in a separate note. In this collection [aadrianvv](https://github.com/1337isnot1337/solved-conjectures/pull/243) contributed the configurations for 18 through 54, search tools and verifier. [tomdif](https://github.com/1337isnot1337/solved-conjectures/pull/660) supplied the configurations through 57. Their verification record is separate. The [one-runner extension bound](FROZEN_EXTENSION.md) fixes an existing configuration.
* [Zehao Ma](https://doi.org/10.5281/zenodo.25010443) found 64 and 66. [MV2 of Munim, Inc.](https://github.com/munimtechnologies/shifted-lonely-runner/tree/194fcdc0fce0aa45a9d18374f7012c4dc49300e3) found 65, 67, 79, 80, 82 and 83. The speed changes here build on MV2's 79-runner pattern and their change of the largest speed in Ma's family. The phases are new. Credit to each source for its own construction. The deposits for 63, 64 and 66 and the MV2 data give [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

* [Chengyi Fang’s compatible replacements](https://hexagonmath.org/pdf/2611.01188v1#page=1) include a 476-speed construction at radius at most $`1/481`$ and an asymptotic estimate. His [phase-neighbourhood formula](https://hexagonmath.org/pdf/2611.01186v1#page=1) concerns consecutive speeds with $`p-1`$ entries for primes $`p\ge7`$ and shifts in a specified cube. Neither statement fills the remaining finite gaps listed here.
* The first [81-runner data](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7653593392) passed at radius $100000/8200009$. We use the [improved phases](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7653632827). The [84-runner data](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7653645030) change the speed just below the highest base speed. The first case was posted at 14:49 UTC and the second at 14:53 UTC.

## Checks

For each new record I tested closed coverage at its stated maximum using rational arithmetic, evaluated all distances at a time attaining it, and used integer arithmetic to check all right endpoints at the target radius. These checks run without the search software. They test all times by the two interval arguments in the [proof](ANCHORS.md#proof-by-rational-intervals). The first certificate at 81, superseded by the stronger one, also passed these tests.

I applied the same tests on homelab to the original Callens, Ma and MV2 data for the nine earlier cases beyond 57. For Callens I read `cert_n063.json` in the deposited archive. For Ma I read the two integer numerator arrays. For MV2 I used the six `cover_nNNN.json` files at the pinned commit. The Callens archive and Ma JSON downloads matched the respective Zenodo checksums. These are reproduction checks on other authors' results.

| Runners | Right endpoints | Maximum | Attaining time |
| --- | --- | --- | --- |
| 63 | 3961 | 66/4225 | 33/4225 |
| 64 | 4166 | 10213/670000 | 579959/1340000 |
| 65 | 4562 | 101012741/6700000000 | 237426151/1675000000 |
| 66 | 4432 | 10131/680000 | 629821/1360000 |
| 67 | 4772 | 23870157/1625000000 | 548460323/13000000000 |
| 79 | 6261 | 82/6561 | 6479/13122 |
| 80 | 6423 | 100670697/8200000000 | 6101723241/16400000000 |
| 82 | 6753 | 50821519/4250000000 | 3983700227/17000000000 |
| 83 | 6921 | 25179479/2125000000 | 7199377297/17000000000 |

## Bounded priority search

The [initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7653369992) compared both branches, open and closed issues and PRs, the fixed-configuration extensions and earlier local searches. I rechecked the MV2 history through `194fcdc0f`, issue activity, main `c568ea65d` and research `2c0000495`. Searches used authors, identifiers, shifted runners, counterexamples, covering radii and individual sizes. I checked the source papers, subsequent arXiv papers, Zenodo and DataCite records including Figshare, ResearchGate and Valency, Crossref, available citation data, public repositories and releases, and the other [project venues](../../docs/prior-art-venues.md) as recorded in the issue. The [aiXiv registry](https://aixiv.online/problems/shifted-lonely-runner-conjecture) marks the original universal inequality as disproved. That requires only one counterexample.

Before publication I compared main `830dca49c` and research `7bc42f77d` with the tracking issue, the full MV2 commit list since the initial screen, repository and issue searches, the source identifiers and venue queries. The only new exact matches in this collection were the [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/5404dd8ccedd5aa6725565768712ad200c594fda) and associated reports. The 18–57 configurations, the fixed 57-runner extension problem and the [one-deletion question](../zhang-deletion-values/README.md) have different statements.

For the joint publication I repeated the comparison on main `960897cf1` and research `5f3470e1b`. The [priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7657316623) records that Aoireumhal’s earlier work already classifies the five-speed minimizers. That comparison used MV2 commit `194fcdc0f`. The [15 December update](https://github.com/munimtechnologies/shifted-lonely-runner/blob/c20406449d4f3fbfb87fad29eb97f10f9bd76cda/README.md#L12-L15) reports Lean kernel checks for the same six sizes, 65, 67, 79, 80, 82 and 83. The counts above are unchanged. We did not replay those checks.

OpenAlex citation lists and some Semantic Scholar requests were rate limited. The screen cannot establish priority over unindexed work. I found no earlier solution for either new size. The remaining sizes in this record are 58–62, 68–78 and 85–94.
