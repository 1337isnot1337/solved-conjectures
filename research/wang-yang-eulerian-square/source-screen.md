# Eulerian square source and overlap check

**11 December 2026, [issue #804](https://github.com/1337isnot1337/solved-conjectures/issues/804).** This is a bounded prior-work search for the unrestricted mixed-minor conjecture and for the [new threshold estimates](mixed-minors.md). I found no earlier proof of either the unrestricted conjecture or the near-linear estimates in the records inspected. This check cannot exclude unindexed or differently phrased work.

## Identifying the square

[Wang and Yang's manuscript, p. 9](https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf#page=9) gives Conjecture 4.3. See also [arXiv:1702.07822](https://arxiv.org/abs/1702.07822), the [journal record](https://doi.org/10.1016/j.disc.2018.01.012), [Yang's publications](https://cfc.nankai.edu.cn/ylb_en/main.htm) and [positivity problem P2.5](https://bishaldeb.com/positivity/themes/TPCM/totalpos.html). The conjecture asks for strictly positive determinants at arbitrary orders in a matrix with both the length and the descent count varying. The source uses excedances, equidistributed with descents.

The earlier work on this branch gives [principal minors, pairs and a cubic-logarithmic sufficient distance](README.md), [sparse submatrices](sparse-minors.md), [absolute monotonicity](differences.md), [fixed offsets](diagonal-minors.md) and [fixed-order tail rectangles](tail-minors.md). The last result has no explicit threshold uniform in the order. The [CSP-0076 work](https://github.com/ymkaddur/computer-science-problems/pull/46) by ymkaddur includes a [sufficient distance of eight times the width squared](https://github.com/ymkaddur/computer-science-problems/blob/cc8c6f4cd88d54d02a515f5484d053aa15e8122d/research_programs/eulerian_quadratic_tail_forest_barrier_20261210.md) and [a limit on a spectral argument](https://github.com/ymkaddur/computer-science-problems/blob/cc8c6f4cd88d54d02a515f5484d053aa15e8122d/research_programs/eulerian_rainbow_structural_certificates_20261210.md). The interpolation proof builds on that quantitative question.

## Other matrices

- [Mao](https://arxiv.org/abs/2608.29224) proves total positivity through order three for the ordinary triangle and other triangles. Taking these entries along moving diagonals changes the minors.
- [Mu, Wang and Zhu](https://doi.org/10.1016/j.disc.2026.115247) work at a fixed permutation length, with the initial letter and number of descents as the two indices.
- The [ordinary matrix-square project](https://doi.org/10.5281/zenodo.24991479) studies real zeros of rows of a matrix product. [Amazing matrices](https://doi.org/10.1016/j.aam.2022.102387) have carry-transition indices.
- [Cui and Zhu](https://arxiv.org/abs/2308.05167) use step weights depending on height. In the direct path recurrence for the Eulerian square, the vertical and horizontal weights use different coordinates. The hypothesis does not apply directly.

## Coverage and limits

I searched the source title, arXiv identifier, the author names with Eulerian numbers and total positivity, the square and triangle, the ascent–descent formulation and terms for Vandermonde estimates and tails. I screened the 24 Semantic Scholar citation records returned for the source, 17 with abstracts, and checked relevant theorem statements. OpenAlex work records were accessible but searches and cited-by queries were rate-limited. Some GitHub queries also hit shared rate limits.

The [collection checklist](../../docs/prior-art-venues.md) screen included DataCite, including Zenodo, figshare, ResearchGate and Valency records, arXiv, Hexagon, Palomar, the Omega tracker, trureturing.org, Principia's proof texts, Lee Marshall's results and releases, formal-conjectures, open-math-agents, Mathlib, Justin Sun Prize submissions, personal GitHub repositories and indexed social posts. I also checked the OpenAI collection, mathdiscoveries.org, graph-theory-AI repositories, the open problems catalogue, count-ex-machina, aiXiv, Erdős Problem a Day and Wikipedia's solved list. Some checks used just path, catalogue or release indexes. No corresponding numbered Erdős, OEIS or Kourovka problem was used. I checked the collection's main and research branches, existing claims, issue and PR records. This continues the existing issue.

The interpolation proof and exact checker were checked by the authoring session. No independent review or formal proof is claimed.
