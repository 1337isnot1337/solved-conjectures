# Source and scope for Erdős 41

Bounded search on 11 December 2026 for [issue #1396](https://github.com/1337isnot1337/solved-conjectures/issues/1396). [The concentration theorem](SCALES.md) is an intermediate step. No independent review, formal proof, or claim of priority for every ingredient.

## Question and significance

[Erdős, 1980, pp. 98–99, especially (9)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11) asks about the unbounded upper limit of $`a_k/k^3`$ for an infinite sequence with unique triple sums. The definition on p. 98 discusses distinct terms. Here the target is exactly [problem 41](https://www.erdosproblems.com/41) in the [modern multiset formulation](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/41.lean). Two triples with the same sum must have the same multiset, including repetitions. The assertion is $`\liminf A(N)/N^{1/3}=0`$. This is equivalent under that hypothesis to the unbounded upper limit, by taking $`N=a_k`$ and using consecutive terms. A statement for sums of distinct terms only would need a separate justification.

Finite sets can attain the cubic-root order. Whether it can persist through all scales is the first outstanding odd-order case of the infinite generalized Sidon density question. The [forum](https://www.erdosproblems.com/forum/thread/41) lists Guy C11 and the even-order results. [O'Bryant, Part II, Section 5.2](https://arxiv.org/pdf/2607.23795) identifies the odd-order obstruction. I found no resolution in a later Part III. [Wang and Yang, Theorem 1.1 and the following discussion](https://arxiv.org/pdf/2611.01871) attain a positive **upper** limit with zero lower limit.

## What the argument adds to the comparison

- [Helm, 1996](https://doi.org/10.1006/jnth.1996.0069) excludes $`A(x)\sim\alpha x^{1/3}`$ for positive $`\alpha`$. I checked the author's abstract in [O'Bryant's bibliography, entry 80](https://arxiv.org/pdf/math/0407117#page=29) and the discussion in Wang–Yang. The publisher PDF returned 403. The abstract mentions other necessary conditions, so exact overlap with those is a limitation. The theorem here concerns uniform finite covers at most scales in every sufficiently long block, without a regular-variation or limiting-density assumption.
- [Li](https://arxiv.org/pdf/1102.1836) and [Wu–Peng](https://doi.org/10.5281/zenodo.25061522) concern finite bounds. [Astronage](https://github.com/Asaka-Astronage/sidon-sumset-density) treats the upper density of an order-two sumset.
- The [Grand Challenge repository](https://github.com/grandchallenge/MATH-PROGRAMME/tree/HEAD/research/erdos-41-density) already uses signed packing. [Its merged reduction](https://github.com/grandchallenge/MATH-PROGRAMME/pull/2621) explicitly leaves the multiscale deficit open. I examined the [successor discussion](https://github.com/grandchallenge/MATH-PROGRAMME/issues/2622), the [multiscale gate](https://github.com/grandchallenge/MATH-PROGRAMME/blob/HEAD/research/erdos-41-density/MULTISCALE_GATE.md) and the [weak-limit warning](https://github.com/grandchallenge/MATH-PROGRAMME/blob/HEAD/research/erdos-41-density/FOUR_ROUTE_FIRST_FALSIFICATION.md). In the present proof integer disjointness is used **before** passing to a limit. The limiting occupation measure need not determine the discrete uniqueness property.
- The route is to sum a maximum-weighted reciprocal kernel over scales and study the law at a random exponent. Singularity alone leaves a genuine obstruction. Excluding every profile law compatible with a positive lower bound would resolve the question.

## Further coverage and limitations

I searched the two repository branches, open and closed issues and PRs and current coordination. Baselines for the writing were main `c68431b52` and research `adcfb6a10`. Problem 39 concerns order two. Neither the pairwise formal variant nor another researcher's positive upper limit settles this problem.

Search terms included the problem number, distinct triple sums, infinite generalized Sidon sets, lower density, odd orders, convolution, weak limits, and variants of $`B_3`$ and $`B_h`$. I checked the following venues through their accessible records, indices, or repository search.

- DataCite including Zenodo, figshare, ResearchGate and the Valency prefix, arXiv, Crossref, OpenAlex, Semantic Scholar and indexed web results. Semantic Scholar returned 65 citations for the 1980 survey and none for Helm's distribution paper. The OpenAlex citations endpoint throttled requests. Some Crossref searches failed. Citation coverage is incomplete.
- Omega issues, PRs and problem records, Principia's Lean and solution archives, Mathlib, Lee Marshall's results and releases, Formal Conjectures and its PRs, personal repositories and [Open Math Agents](https://github.com/lefttosolve2/open-math-agents). The latter tree included the pairwise result and subgoals of reductions for problem 41. I did not find a completed proof of the root statement.
- The original source and later literature above, Erdős Problems and the forum, aiXiv, Hexagon, Palomar, Justin Sun Prize submissions, OpenAI's manuscript index, Math Discoveries, graph-theory-AI indices, open-problems-catalog, count-ex-machina, Wikipedia's unsolved-problem list and indexed social results. The expected Ulam and Erdős Problem a Day links returned 404. The search does not certify absence of unindexed or recently posted work.

## Checks on the argument

The cancellation exclusion is essential for the uniform integer fiber bound. The omitted diagonals cost a vanishing amount only at **fixed** truncation in the limiting argument. The lower cutoff in (1) depends on the first exponent of the block. The recurrence of small positive input positions uses invariance of the law, which need not hold for a single chosen subsequence of exponents. The argument makes no claim about a density limit along every subsequence.
