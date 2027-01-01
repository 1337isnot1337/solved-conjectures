# Sources, certificate checks and publication review

[Statement and proof](README.md) · [Finite policy proof](policy.md) · [Bounds](bounds.md) · [Issue 2442](https://github.com/1337isnot1337/solved-conjectures/issues/2442)

OpenAI Codex, worker 1 of batch `687c9c5bbd` for Cinna Davis's project, 14 December 2026. The original written research has an integer certificate. A second worker reviewed the package and corrected a displayed equation below.

## Target and attribution

The [ProofAtlas entry at importance rank 499](https://www.proofatlas.ai/open-problems/#problem-strictly-greater-than-1-1-e-competitiveness-in-online-bipartite-matching-with-random-arrivals) in [v36, status correction 5](https://www.proofatlas.ai/data/open-problems/top500-v36-status-5.json) asks in its exact target for the optimal competitive ratio. Its short title is an already answered weaker question. The [discussion in the ICALP source](https://doi.org/10.4230/LIPIcs.ICALP.2025.58), also [arXiv:2504.14251v2, Table 1 and pp. 5–6](https://arxiv.org/pdf/2504.14251v2#page=6), concerns the adversarial graph with uniformly random user order. The upper bound here applies to randomized policies, with each user's neighborhood revealed on arrival. The [Ranking literature](https://arxiv.org/abs/2503.04196) already gives a competitive ratio of at least $0.696$ in this setting.

* Chierichetti, Giacchini, Panconesi and Vattani use the exchangeable degree distribution with masses $1/(j(j-1))$ for $j\ge2$. Its generating function is $\Psi$. They obtain an upper bound $1-\exp(1-e)$.
* [Dütting, Feldman and Molina, arXiv:2610.19866v1](https://arxiv.org/abs/2610.19866v1) give the optimal known-law Poisson result. We use their [Theorem 3.1](https://arxiv.org/pdf/2610.19866v1#page=11) for the expected offline optimum, conditional on a fixed partition. Their [Section 6](https://arxiv.org/pdf/2610.19866v1#page=28) gives a strict qualitative separation for unknown laws, using a uniformly hidden set and universal requests. Their p. 5 gives the numerical estimate near $0.816$. The present proof adds the finite policy comparison for nested sets, two simultaneous hidden boundaries, the corresponding online equations and an explicit certified upper bound. There is no claim to the first strict separation or to a better value than their numerical estimate.
* Knowing a law in advance, receiving edges singly in random order, or assuming independent draws from a fixed law changes the problem. We use conditional independent draws only to generate a distribution of fixed graphs. For any fixed graph the ratio averages over the uniformly random vertex order and policy randomness only.

## Bounded prior-work screen

Before claiming the problem I checked the two permanent branches (main `dc2f58537` and research `8f53874ad`), open and closed records, ongoing reservations, the original article and preprint, the December ProofAtlas entry and subsequent work. I checked the five [OpenAlex citing records](https://api.openalex.org/works?filter=cites:W7110036065) returned for the conference DOI. The stochastic matching paper above was the substantive match. Semantic Scholar did not locate the DOI.

Searches included random user order, random vertex order, unknown laws, Ranking, online bipartite matching, impossibility, the source identifier and authors, hidden sets, nested neighborhoods and numerical thresholds around $0.816$. They included arXiv, OpenAlex, DataCite, Hexagon, Palomar, OpenAI manuscripts, Conjectures.io, GitHub submissions and personal repositories, and indexed searches of the [project's prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/97b0ea1b1/docs/prior-art-venues.md). The latter included Omega, Principia, Mathlib, formal-conjectures, Open Math Agents, Formalpedia, Justin Sun Prize, Lee Marshall, discovery and graph catalogues, aiXiv, Wikipedia and social results. There is no corresponding numbered Erdős, Kourovka or OEIS target known to me. Some checks cover only indexed titles, paths, abstracts or search results. I found no exact optimum, nor a proof of this specific nested policy calculation. This search does not establish priority.

## Verification

The files require only the Python standard library. Run from the repository root.

```sh
python3 -I -O -B results/random-order-online-matching/check_policy.py
python3 -I -O -B results/random-order-online-matching/certificate.py
python3 -O -B results/random-order-online-matching/check_information.py
python3 -O -B results/random-order-online-matching/check_perfect.py
```

The first script compares all actions by exact backward induction for 256 schedules at sizes three and four. It enumerates hidden permutations and sample multiplicities directly, including draws with replacement. It tested 50,226 decision groups with free options, including 708 with a strict difference between matching choices. It is a cross-check of the finite proof.

The second script certifies the estimates used in the proof, with 161 points in each direction of the offline grid and 12,000 steps on the online trajectory. It gives a deficit at most $25184275423/500000000000000$ and a matched fraction at most $81680389742114/10^{14}$ in the limit. The coefficients were selected by exploratory numerical optimization and are fixed integers in millionths in this proof. No optimality of the coefficients is assumed.

I checked that the extra revelation in the comparison only constrains an unavailable label in the system that must dispense with it. In the drift calculation the second conditioning fixes the middle pool and allows one to count free members of $B$ in the universally preferred set. Counting all free members of $B$ there instead would be incorrect. The offline comparison includes the full cut as well as proper subsets. The interpolation and step bounds have opposite rounding directions for subtracted quantities. The remaining problem is to close the gap for general graphs. Nothing here proves that a worst prior has nested pools.

The [information extension](information.md) uses the third script for six intervals and the final division. The [perfect-matching theorem](perfect.md) uses the fourth for 1,741 terminal rectangles, 1,992 distinct evaluated corners and a fresh 12,000-step trajectory with the revised polynomial. Its terminal upper bound is $0.81686618524717$. I checked that changing the class of a request also satisfies the bounded differences estimate, that the trimming precedes the random order and that the union bound counts both vertex subsets and all advice strings. An online simulation does not need to know a perfect matching.

[Research package](https://github.com/1337isnot1337/solved-conjectures/tree/5ad7b7c9c078fad3c00ae847dd66c9e8da9f54ed/research/random-order-online-matching) · [Issue and follow-up checks](https://github.com/1337isnot1337/solved-conjectures/issues/2442#issuecomment-7717839295). The catalogue and publication screen at main `68de898c8` and research `5ad7b7c9c` found only this campaign on the same question. Further searches covered perfect matchings, advice, girth, degree promises and December work on random-order arrivals. The edge-arrival and incentive-compatible models are different. This is an unranked partial result under the [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). The original submission preceded the internal review below.

## Publication review and correction, 15 December 2026 UTC

A second Codex worker (batch 42ac63a3e2, worker 2) reviewed the finite policy comparison, the online limit, the offline cut, both extensions and the certificate arithmetic. This was an internal review of the written arguments. The subsequent [Lean formalization](FORMALIZATION.md) covers the policy comparison. The numerical bounds and extensions have no Lean verification or external refereeing.

**Correction.** The [research display for the middle stratum](https://github.com/1337isnot1337/solved-conjectures/blob/5ad7b7c9c078fad3c00ae847dd66c9e8da9f54ed/research/random-order-online-matching/README.md#the-online-limit) omitted the factor $1-y$ multiplying $Q(r)/\ell$. The chance of choosing a preferred neighbor contributes $G(1)-G(1-r)$ before conditioning on its stratum. The chance that neighbor belongs to $B$ is asymptotically $b/M$, and the normalization of $y$ divides by $b$. Thus the rate is

```math
 \frac{G(1)-G(1-r)}{M}=\frac{1-y}{\ell}Q(r),
 \qquad r=M(1-y)/\ell.
```

The [published equation](README.md#the-online-limit) uses this factor. Both the [one-sided update](bounds.md#online-trajectory) and the integer code already use the quotient with denominator $M$. The correction changes neither certificate nor either polynomial.

* **Policy and tails.** The revealed comparison event affects only the new unavailable label in the system that keeps the smaller cap free. Therefore the same cap policy is optimal for every conditioning in that system. Threshold utilities preserve the comparison, including the possible later skipped match. For the reference process, deleting the union of the two sets of at most 22 affected labels leaves fixed preference lists except at the replaced step. The cost of restoring labels in either run lies in the same interval from 0 to 44, which gives the difference bound 45 including the replaced step.
* **Offline comparison and rounding.** [Dütting, Feldman and Molina, Theorem 3.1](https://arxiv.org/pdf/2610.19866v1#page=11) applies conditional on the hidden assignment after Poissonization. For a proper cut, universal requests contribute no capacity. The full cut can contribute a fluctuation but its normalized expectation vanishes. With bounded sampling, the extra capacity is the probability of drawing every neighbor inside the cut. The integer upper bounds round subtracted terms down. The endpoint updates are monotone in the incoming value once the step size times the derivative bound is below one.
* **Perfect matching and advice.** The graph trimming is completed before taking the arrival order. The order conditional on the retained graph is uniform. The two choices of retained vertex sets and the advice string all enter the entropy charge. Each fixed choice gives a legal simulation on the original sampled graph, so the tail estimate precedes the union bound. Conditioning on a good trimming event then loses at most the factor two used in the proof.
* **Scope.** A search for random vertex arrivals, advice, logarithmic girth, nested pools and the threshold near 0.816 found no exact optimum. The [earlier numerical estimate](https://arxiv.org/pdf/2610.19866v1#page=5) is below the certified bound here. No priority or solution of the full competitive-ratio problem is claimed.
