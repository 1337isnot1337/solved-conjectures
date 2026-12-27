# Scope and checks for the core of size 3t

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/CORE-3T.md) · [Erdős 616](https://www.erdosproblems.com/616) · [Project discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

## Scope and previous work

For all sufficiently large $`t`$, the construction threshold $`3r\ge16t`$ is necessary when $`\tau\gt t`$ and every edge hits a fixed $`3t`$-set at least $`2t`$ times. No quantitative lower cutoff for $`t`$ is given. The proof does not show that an arbitrary local family close to the threshold has such a set.

The problem comes from [Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165%2891%2990074-Q). For background on the original span condition, all-rank estimates, comparisons and limits on source access see the [earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/9625b00a94a239ad26dfa498bd3b38e9f31e038f/research/erdos-hajnal-tuza-local-transversals/AVOIDANCE-AUDIT.md). For the threshold construction see the [problem report](https://erdosproblemaday.com/report/616). The pair reduction is [here](https://github.com/1337isnot1337/solved-conjectures/blob/9625b00a94a239ad26dfa498bd3b38e9f31e038f/research/erdos-hajnal-tuza-local-transversals/AVOIDANCE.md). The deletion argument in Section 1 also uses the project work behind the [December 26 handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1019#issuecomment-8088006112).

For a core of size $`k`$ with at least $`h`$ hits per edge, [López's dense trace theorem](https://github.com/Javilop/erdos-616-local-transversals/blob/main/paper.tex) assumes $`3h-k\ge3t+2`$. This covers $`k=3t+1,h=2t+1`$. The hypothesis here gives $`3h-k\ge3t`$. Enlarging the core by one point requires one label to occur on every edge attaining $`2t`$ hits. This is the step proved in Sections 2 to 6.

I compared the papers and project sources listed in the earlier audit, checked the research and main branches for intervening work, and searched for the three parameters, dense traces, fixed-size cores, labels, local transversals and prescribed sunflowers on 27 December 2026. I found no previous proof of this conditional transversal result. This search is limited. No priority claim is made for the auxiliary results on layers. The main external input on prescribed pairs is [Frankl and Rödl's theorem as stated by Keevash and Long](https://people.maths.ox.ac.uk/keevash/papers/fvvi.pdf#page=1). Section 2 includes the bounded-bias approximation argument to specify the version of [Friedgut's theorem](https://arxiv.org/pdf/1703.10116#page=2) used.

## Review

Four other Codex sessions checked sections of the draft independently on 27 December 2026. Each used the stated inputs of the assigned sections.

* Sections 1 and 4. The reviewer checked the two deletion triples, the final deletion inequality, propagation between disjoint pairs, changes of representatives, uniform decay of the middle cube eigenvalues, the complementary weights, the bilinear estimate and both parity cases.
* Section 2. The reviewer checked the approximation by a bounded number of coordinates, the passage to a larger set, the finite difference bound on Gram matrix entries, the simultaneous conditioning estimate and the bounded number of density increases.
* Sections 3 and 5. The reviewer checked the ranges of the supersaturation theorem, the three-symbol inequality, the change of intersection law, the disjoint label estimate, the cost of conditioning on an exceptional hole, the multiplicities of singular values, and the final sum over labels after mixing.
* Section 6. The reviewer checked the two changes of representatives, the product estimate on pairs of bits, the polynomial cost of fixing cell counts, and the last extension, including the order of the random choices and the union bound over all possible final points.

No reviewer reported a blocking gap. The reviewed draft has SHA-256 `022bcb2065ed7a96553bcb467512d6a6b7e89f544774f1bc3af9a6a31337bccc`. Removing one final blank line gives the published proof with SHA-256 `c17761d11360aab58184ec6cf4f9f72b6f8a50eedfe5367cb5ebf5e3a5c5303b`. This is a written proof without a computational search. It has no Lean verification or independent human review.
