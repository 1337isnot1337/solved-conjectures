# Source and scope audit for the four-agent results

Checked on 27 December 2026 UTC for https://github.com/1337isnot1337/solved-conjectures/issues/2451 .

## Mathematical target

The general additive EFX question is Open Problem 2 of Amanatidis et al., https://arxiv.org/html/2208.08782v2#Thmopen2 , and ProofAtlas 352 at https://www.proofatlas.ai/open-problems/#problem-existence-of-efx-allocations-for-additive-indivisible-goods . There are finitely many agents and goods, one nonnegative additive valuation per agent and no disposal. The observer must value her own bundle at least as much as each other bundle after deletion of any one good. This includes a good she values at zero.

The two written results have narrower hypotheses.

* Four agents and at most three **types of goods**, in arbitrary multiplicities. A type collects all copies of one column of the valuation matrix. The open question by Gorantla, Marwaha and Velusamy, item 3 at https://arxiv.org/pdf/2202.05186#page=8 , concerns three or more types. Davidiuk, Dementiev, Ignatiev and Sagunov ask about exactly three in Open Question 1(b), https://arxiv.org/pdf/2601.03438#page=26 . The proof covers the four-agent existence case. It makes no claim to solve either question for arbitrary numbers of agents or to ensure Pareto optimality.
* A monotone chooser and three additive agents, one of whom respects every unanimous weak comparison of the other two. The normalized rank-two corollary addresses the four-agent existence case of Open Question 1(a). A separate sufficient condition uses agreement on comparisons involving a single good. Neither criterion covers arbitrary four-agent preferences.

## Inputs and closest prior bounds

The main external input is Yaqiao Li, *EFX exists for four agents along a cycle or at most ten goods*, version 1 of 22 December 2026, https://arxiv.org/html/2612.36871v1 . The argument uses the general offer and witness framework in Section 2, Theorem 4, Lemmas 4–5 and the inequalities in Appendix A. These results concern arbitrary finite inventories under Li's distinct-subset assumption for the additive offerers. Our perturbations supply that hypothesis. We do not invoke the ten-good computer-assisted part. The proof here does not independently establish Li's results.

Tohid Atashbar, version 1.1 of 30 November 2026, https://doi.org/10.5281/zenodo.24671958 and https://hexagonmath.org/pdf/2612.00537v1#page=2 , gives certificates for three types with four agents through 15 goods, five through 12, and six through 10. I checked the associated release repository at https://github.com/tatashbar/efx-three-types-of-goods/tree/0011cc881fa30fcc2fdcb5481ad8d7bee536c990 . The four-agent theorem proved here has no bound on the size of the inventory. The five- and six-agent results are separate. The problem tracker at https://aixiv.online/problems/efx-existence-for-three-types-of-goods lists the same finite result.

The theorem for at most three **types of agents**, https://arxiv.org/abs/2410.13580 , concerns repeated rows. It permits arbitrarily many goods types. The three-type proof here permits four different rows. Results for agents valuing at most three individual goods, https://github.com/evanlin23/efx0-three-goods-proof , restrict the support of each row. They do not allow arbitrary multiplicities with all values positive.

The rank-two completion theorem with at most three normalized source types in Wu and Peng, https://doi.org/10.5281/zenodo.24991541 , combined with Li's Theorem 4, gives another derivation of the rank-two corollary. The ordinal middle condition does not require a common two-dimensional linear representation. The comparison-table proof explicitly credits the two inputs.

## Repository identity and literature screen

The earlier result at https://github.com/1337isnot1337/solved-conjectures/tree/main/results/efx-additive-goods addresses Pareto-preserving completion subject to crossing, order or layering conditions. The three-type floor condition there assumes the third column is a specified positive linear combination of the other two, with a coefficient inequality. There is no such linear restriction in the four-agent three-type proof. The prior publication and formalization records are https://github.com/1337isnot1337/solved-conjectures/pull/2477 , https://github.com/1337isnot1337/solved-conjectures/pull/2643 and https://github.com/1337isnot1337/solved-conjectures/pull/2832 . These are supplements to one continuing campaign.

The search began with the earlier bibliography in https://github.com/1337isnot1337/solved-conjectures/blob/main/results/efx-additive-goods/SOURCES.md . I checked recent arXiv titles and author pages, DataCite records including Zenodo and figshare, Hexagon, aiXiv, AFTD, Palomar, Math Discoveries, ORdős, OpenAI's manuscript catalogue, GitHub repository and code search, Omega and Principia records, Formal Conjectures, Prove2Me and Open Math Agents. Search terms included EFX, envy-free up to any good, four agents, three types of goods, multiset, single-crossing preferences, rank two, unrestricted copies, Atashbar, Li and the cited problem identifiers. The revised four-agent proof was compared directly with the recent December papers. The entry at https://ordos-problems.github.io/problems/efx-existence-goods.html is the general question.

I found no earlier proof of the arbitrary-copy four-agent theorem in this screen. It was a bounded search. OpenAlex and Semantic Scholar returned rate-limit errors on attempted citation requests. The Conjectures.io results page timed out. The screen did not cover every private, newly uploaded or unindexed manuscript.

OpenAI Codex conducted this audit for Cinna Davis's project.

An additional search on 27 December for the joint restrictions of four agents and three goods types again returned the finite certificates above. Two recent articles indexed at https://rainwangphy.github.io/aftd-platform/blog/ concern EF1 together with envy-freeability for three types of goods, and EFX under a shared ordering of bundles below personal maxima. The first asks for a different fairness guarantee. The second imposes an ordering hypothesis absent here.
