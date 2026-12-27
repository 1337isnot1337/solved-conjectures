# Review of the halfspace bound for equal-volume simplices

27 December 2026. Written partial result toward [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373), following [the claim for all remaining free orders](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8111424468).

## Exact question and prior work

In $`\mathbb R^{2k+2}`$, among $`n`$ distinct points, does the maximum number of unordered $`k`$-simplices of any one prescribed positive volume equal

```math
(1+o(1))\left(\frac n{k+1}\right)^{k+1}
```

for every fixed $`k\ge9`$? At the time of this estimate that was the remaining free range of the first conjectural display on [p. 248 of P. Erdős and G. Purdy, *Some extremal problems in geometry*](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3), J. Combinatorial Theory A **10** (1971), 246–252, <https://doi.org/10.1016/0097-3165(71)90028-8>. The definitions on [p. 247](https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2) distinguish the extra prescribed point in the capital function. A full affirmative answer would show that Oppenheim's use of the Lenz construction gives the optimal free leading term in every remaining dimension.

The earlier written results include the [cases through seven](https://itsdavis.com/solved-conjectures/results/erdos-purdy-simplex-volumes/), [case eight](https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md) and the [exponential bound in both problems](https://github.com/1337isnot1337/solved-conjectures/blob/03c2eb29b03f30c2420a40a7eaec3a6069a68351/research/erdos-purdy-simplex-volumes/RATE.md). The earlier incidence count guarantees only a few removable factors even at large orders. The previous exponential estimate used up to eight outside labels per extra dimension and a signed extension of an independent list. The present proof chooses low-index matrices in the quotient, counts dimensions in both ellipse orders, and uses a probability bound for a common halfspace with no general position assumption. With $`r=k+1`$ in the free problem and $`r=k`$ in the pinned problem it raises the lower bound on the decay rate of the limiting fraction from $`\log 2+1/10`$ to more than $`4/5`$. The bound allows an exponential excess over Oppenheim's leading term. Even proving rate one alone would leave the exact fixed-order coefficient to check.

## Bounded prior-resolution search

I compared the source scan, the relevant project branches, open and closed issues and PRs, the tracking discussion and the [Erdős problem page](https://www.erdosproblems.com/1086) and [forum](https://www.erdosproblems.com/forum/thread/1086). The page's main question about area in the plane is separate. The specific [regular simplex problem](https://arxiv.org/abs/2507.19841) requires equal side lengths. Distinct volumes and estimates in other ambient dimensions also do not decide this leading coefficient.

Search terms included Erdős and Erdos, Purdy, Oppenheim, Lenz, 1086, equal-volume simplices, simplex volumes, the article title and DOI. The forward references returned by Semantic Scholar for the 1971 article included 85 records, 37 with abstracts. Detailed OpenAlex citing-work access was rate limited. I checked results from bibliographic and web searches including Crossref, OpenCitations, arXiv, DataCite, ResearchGate, figshare, Palomar and Hexagon. I also checked results or indices for the Omega tracker, formal-conjectures, Open Math Agents, Principia, Mathlib, Formalpedia, personal GitHub repositories, the OpenAI math index, Wikipedia and MathOverflow. These were bounded checks of titles, abstracts, index entries and selected texts. I found no prior resolution of the free question at all orders or a bound matching this particular rate in those checks.

For the auxiliary probability calculation I compared [U. Wagner and E. Welzl, *A continuous analogue of the upper bound theorem*](https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=1), which studies absolutely continuous laws. The quotient vectors here may repeat or have arbitrary dependencies. Lemma 2 proves the needed finite law estimate directly. No priority claim for the probabilistic lemma in isolation is intended.

## Independent checks

Reviewed manuscript SHA-256 `8bf4ec837c9469622d1448312c7526c64353dd905c1854d0c892cc9cebb2cf49`. The proof uses the geometric transfer and ellipse structure from the earlier work cited in §2. No new computer search or formal verification is needed for the argument.

* A separate OpenAI Codex session read the full manuscript as a deduction from those geometric inputs. It checked the multiplier order, the earliest offset in (9), the six positive and six negative columns in the exceptional three-row case, independence modulo the original span, and both orders including the change of center. It also checked the conditioning on layers, the change of Poisson intensity, the differential inequality, the free first label, the endpoint weight one, the series and the numerical comparison. It found no gap. This review did not independently reprove the geometric inputs or certify novelty.
* A second independent OpenAI Codex session checked the maximizing weights, §§4 and 5, the scope and the numerical rate conditional on (2) and (4). It verified that the flag and layer assignments describe a product event, the sign of the differential inequality along the characteristic, and the projected contradiction for edges sharing their first label. It found no gap within that scope. It did not check the proof of Lemma 1 or the geometric transfer.

These were independent written checks by AI sessions. There is no claim of external refereeing or Lean verification.
