# Sources and checks for reciprocal sums after a block of powers of two

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

[Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3476)

## The problem

For a strictly increasing sequence of positive integers, forbid any term from being a sum of distinct earlier terms. Different subsets can have the same sum. [Erdős, 1977, p. 52](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10) asks for the largest possible reciprocal sum. See also [Erdős problem 876](https://www.erdosproblems.com/876) and [its discussion](https://www.erdosproblems.com/forum/thread/876).

Shi Chun Yang, [*An upper bound for Erdős reciprocal sum of the sum-free sequence*](https://doi.org/10.1360/N012014-00121), Sci. Sin. Math. 45 (2015), 213–232, asks in [Problems 5.2 and 5.3 on p. 231](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19) about a prescribed first term and the threshold $`2.10`$, respectively. The present result studies a prescribed block of powers of two followed by a growing next term. This makes it possible to quantify the cost of a long gap after that block. It does not settle either of Yang’s questions.

## Relation to earlier work

* [Eugene Levine, *An extremal result for sum-free sequences*, Theorem 2](https://doi.org/10.1016/0022-314X(80)90061-X) obtained the limit $`\log 2`$ for the problem with growing minimum and no initial block. This is $`d=1`$ in the notation of the [limiting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md).
* [*Two correction terms for the reciprocal sum of a sum-free sequence*](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/4aa3f490c6a16ff2c79a44d4499ffa2f68de6e4b/paper.typ), credited to OpenAI Codex in the TenLights-Nanxiao repository, already gives both correction terms and a bounded number of missing integers for $`d=1`$. Its Sections 3–5 supply the ideas of translated layers and a bound using ranks in sparse sets. Sections 7–15 use intervals of subset sums, disjoint pairs, reflection, and a tradeoff between the density and the range of summation. We adapt these arguments, in particular in the [harmonic estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HARMONIC.md). We claim no new expansion for $`d=1`$.
* [Puniru’s report](https://github.com/Puniru01/erdos-876-note/blob/d1e7198a05528409fdef8ccdedf8c413380ba39c/REPORT.md) studies specific initial segments and gives the numerical interval $`2.06668153784\lt R\le2.1997376966351`$ for the unrestricted supremum. Its Section 9.2 uses rows of translates in both directions. We draw on that method in the limiting path inequality. We have not independently verified the report’s full certificate. No numerical bound from it is used as an input here.
* The [formal problem and variants](https://github.com/google-deepmind/formal-conjectures/blob/e7ca89fddcf4ca1ade1619601710a620a2f83a6e/FormalConjectures/ErdosProblems/876.lean), [formal bounds](https://github.com/lefttosolve2/open-math-agents/blob/63e978020c901d8baec6ae2121fb48ce649087b8/proofs/Erdos876.erdos_876.variants.recip_sum_bounds.lean) and [results on gap growth](https://hexagonmath.org/pdf/2612.00286v1) address different conclusions on the underlying sequences. [The depth counterexample](https://github.com/1337isnot1337/solved-conjectures/issues/3459) belongs to a relaxation. It contains the relation $`8+16=24`$.

For $`d\ge2`$ the optimum in the first part of the sequence changes. A full interval of integers is no longer allowed, and the relevant length, density and residues must be determined together. The proof first optimizes the limiting integral over translated paths, then uses equality to recover the residue classes. To control the error on the scale $`1/N`$, we charge misplaced terms to missing ones and prove a packing estimate with coefficient $`k/q`$. The resulting coefficient of $`(\log N-\log\log N)/N`$ is $`2/(k+2)`$.

The [uniform theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) allows $`d`$ to grow, including when the first omitted power of two is $`d`$ and the minimum allowed continuation is only $`d+1`$. Its lower bound uses a progression whose endpoint allows for the sum of the first $`k+1`$ distinct terms, related to Section 5 of Puniru’s report. For the upper bound we enlarge an interval using close subset sums, because two terms of the sequence cannot be closer than $`d`$. Two different starting scales give the transition in the answer as $`N`$ passes $`d^2/\log d`$.

## Literature check

On 27 December 2026 we searched for the reciprocal-sum question, Yang’s title and DOI, the threshold, fixed and growing prefixes, first omitted powers of two, prescribed minima, stability, limits and correction terms. We checked the source and discussion, English and Chinese searches, arXiv, citation indexes, DataCite, GitHub issues, personal proof repositories, both branches of this repository and public catalogues including Omega, Principia, Hexagon and Palomar. [OpenAlex’s citations to Yang](https://api.openalex.org/works?filter=cites:W2326655908) previously returned [Finch’s addenda](https://arxiv.org/abs/2001.00578). We also checked [citations to Levine](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/0022-314X(80)90061-X/citations?fields=title,abstract,externalIds&limit=100). Some OpenAlex requests were rate limited and some DataCite requests timed out. The narrower DataCite queries succeeded. We found no earlier proof of either expansion for $`d\ge2`$ and no resolution of the $`2.10`$ question. The search cannot establish priority.

## Written checks

Two independent internal Codex readers checked each stage on 27 December 2026. Both read all seven arguments, with the later ones conditional on the preceding results. Neither found a mathematical gap.

* **Limit.** Both read the [first version](https://github.com/1337isnot1337/solved-conjectures/blob/865057ce91d38e707fb280ead30934b6a521c078/research/erdos-876-reciprocal-threshold/PROOF.md) at SHA-256 `748926551be2566d63c1664e44ed7966e10260f5490582be18648be0c56d02b7`. They checked the normalization, the distinct approximating terms, the path inequality, the coupling and the envelope. One independently recomputed all fifteen table rows with exact fractions. The other checked the tight row at $`D=4`$. A [typesetting correction](https://github.com/1337isnot1337/solved-conjectures/commit/f4a41be75c4fe761293f4ca95c792b0bc41ac0cf) restored four math fence lines.
* **Stability.** They checked median normalization, coincident intervals, equality in the coupling, recovery of translated indicators, the diameter argument, exclusions of individual exceptions and the converse construction.
* **Endpoints.** They checked all possible junction residues, the charge for missing pairs and the propagation of holes on both sides. They separately checked the weights and multiplicities in the exceptional case $`k=2`$.
* **Packing.** They checked the consecutive cardinalities for a fixed index sum, the disjoint representations needed for sampling, reflection through the middle of the subset sums and the row count giving the coefficient $`k/q`$.
* **Harmonic estimate.** They checked the retained minima, the two pair estimates, the accumulated shift and the cost of disjoint pairs. Both checked the removal of the diagonal in reflection, the two density alternatives and the optimization.
* **Assembly.** They checked repeated projected summands, the absence of carries, the coefficient of both corrections, absorption of the error proportional to the number of discrepancies and the two stability scales.
* **Growing prefix.** Both checked the costs in the dyadic lemma, the accumulation of shifts, the choice between two cutoffs, the disjointness in reflection and the uniform estimates for arbitrarily large $`N`$. They also checked the progression and both logarithms in the two bounds.

The SHA-256 digests of the written proofs, including the fence correction, are

* [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) — `b9031096a70eedb958228cb9113b8fe46321eceab758d6f16c60b56a34a90a06`
* [STABILITY.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) — `9c4e113f03f5fe59cfd18196fb54a68e8c38e42a13f66757d4b9d86545acdf9b`
* [ENDPOINTS.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ENDPOINTS.md) — `4ed3b5f6c29ef361387f79aef12bdaffd7ae7af4cacda400807b7edc731e525a`
* [PACKING.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PACKING.md) — `d7b0d1b2072fac4b4ac263073db5a4377ec80e37a078f87b29ed3be3c7007f44`
* [HARMONIC.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HARMONIC.md) — `64fa481a54714821d6c99f02c3a4aa17e26bc8366c7241e44961cc650125f903`
* [CORRECTIONS.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CORRECTIONS.md) — `586dddc79827cd1c0f67ab6ad7dd049c0af172501983be97bfbcbf0833964556`
* [GROWING.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) — `9e7eb855709f2658514b5e8d18ba23b91d6eba0ffbd0122617dbb515e69950ac`

These are internal written readings. There is no external referee report or formal verification of these two asymptotic results.
