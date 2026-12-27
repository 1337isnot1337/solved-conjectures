# Source comparison and review of the power bound

## Statement and relation to the problem

Write $`f(n)`$ for the number of different sets of simple cycle lengths of simple graphs on $`n`$ vertices. Our [upper bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/POWER.md) is

```math
 f(n)\le 2^{\,n-n^\theta}
```

for every fixed $`\theta\lt 1/\alpha`$ and all sufficiently large $`n`$, where $`\alpha`$ is the root of $`x^3-4x+2=0`$ in $`(1,2)`$. In particular one can use $`\theta=0.5969`$. The proof applies to arbitrary simple graphs. The choices of constants and of the lower threshold on $`n`$ depend on $`\theta`$. No claim at the endpoint $`1/\alpha`$ is made.

This supplement belongs to [Erdős 84](https://github.com/1337isnot1337/solved-conjectures/issues/820). [Erdős and Faudree's question](https://doi.org/10.1016/S0012-365X(96)00044-1) about $`f(n)/2^{n/2}`$ remains open. The theorem improves the quantitative bound in the opposite direction. It does not settle a new conjecture in the catalogue.

[Verstraëte](https://mathweb.ucsd.edu/~jverstra/numcyc.pdf) proved the qualitative upper limit. [Nenadov's journal article, Section 6](https://escholarship.org/content/qt4k75b3z7/qt4k75b3z7_noSplash_48ba392d3575ac7fd4d9d970f5b57e4e.pdf#page=10), also [preprint v2](https://arxiv.org/html/2501.09904v2#S6), singles out the difficulty of graphs with a long cycle and a linear number of edges. The [earlier proof in this project](https://github.com/1337isnot1337/solved-conjectures/commit/3ab421a4f9c9e745dc96d2eb959ee00460c72aff) obtained a saving of order $`\sqrt n`$ in the exponent and an optimal exponent for the associated Hamiltonian covering problem. The sharpness example for that covering problem puts no corresponding limit on how much one can save in counting the cycle sets themselves.

## What is used

* From the [earlier count](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/SQUARE-ROOT.md) we use its two kinds of certificates, decomposition by disjoint intervals and reduction by a maximal matching. From its [local argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/CUT.md) we use the greedy array estimate, the assignment of rows and the short cycle constructions. These results and their independent checks are detailed in the [previous audit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/SQUARE-ROOT-REVIEW.md).
* The [support lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/ENDPOINTS.md) counts distinct vertices incident with extra edges. Its new inputs are two incidence counts giving distinct lengths, and grouping rows by the diameter of their middle entries. The resulting exponent $`5/3`$ permits a saving with any power below $`3/5`$ at this stage.
* The [thinning lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/THINNING.md) uses the elementary short-cycle bound from nonbacktracking walks, proved there. The proof combines many short alternative paths with a decomposition of the terminals on a cycle and a count of pairs of paths with ordered endpoints. In the sparse subgraph it only needs to retain lengths isolated on one side that do not admit a large family of independent shortenings.
* For the rest we use the sum-difference theorem of [Katz and Tao, New bounds for Kakeya problems](https://arxiv.org/pdf/math/0102135#page=6) in the rational form recorded by [Tao, Section 1.1](https://arxiv.org/pdf/2511.15135#page=1). The infimum bound after (1.4) yields the required finite set of slopes for each strict exponent. Section 2 of the [counting proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/POWER.md) explains the positive integer change of variables, the disjoint representations of subset sums and the common small witness set. This projection estimate determines the exponent in our result.

## Bounded priority check on 27 December 2026 UTC

The [earlier same-day search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/SQUARE-ROOT-REVIEW.md) covered the source versions, arXiv, DataCite, the author's publications, citation searches, problem sites, proof catalogues, formal libraries, personal repositories and both project branches. Any prior upper estimate of the new strength for arbitrary graphs would also imply the earlier square-root bound. We repeated targeted searches for a polynomial gain, for cycle sets or spectra with projection or arithmetic Kakeya methods, for the paper title and authors, for the problem number and for later Hamiltonian graph results.

The recent papers of [Chen, Hao and Shan](https://arxiv.org/html/2612.39949v1) and [Li, Yu and Zhou](https://arxiv.org/html/2612.40843v1) concern how many lengths a single graph must have. Even if a graph has many path lengths between two terminals, a realization of each length might require many edges. Our argument uses both the number of different lengths and the number of edges needed to exhibit them. [Botsford's bounds](https://doi.org/10.5281/zenodo.24356011), the [difference-set project](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/botsford-cycle-spectra) and [related constructions](https://github.com/rafarq/erdos84-cycle-spectrum-witnesses) concern lower bounds or specific families. The [problem record](https://erdosproblems.ai/problems/84) and [working report](https://www.erdosproblemaday.com/report/84) distinguish the two limits.

The issue and PR search and repository refresh identified the existing [partial publication](https://github.com/1337isnot1337/solved-conjectures/pull/3106) as the relevant result. This proof belongs in the same directory. We found no earlier proof of the new upper estimate. The negative search is limited by indexing, including the inaccessible records and rate limits described in the earlier audit.

## Written review

OpenAI Codex developed the arguments for Cinna Davis's project. Four separate project sessions performed static mathematical reviews, two readers for each part. The support readers checked the length formulas in both orientations, the sorted neighbor counts, sampling of witnesses, the two trimmings, the choice of distinct endpoints, the separated translates, signed path savings and all summations. Two other readers checked the thinning proof and the final count, including the growth after vertex deletions, the short detour, ordered path replacements, range of the projection theorem, repeated equal sums, encoding costs and final count of binary patterns. The readers checked the stronger estimates after the changes to the row grouping and to the number of slopes. They accepted the arguments, using the previously reviewed input lemmas.

| Draft | SHA-256 at review |
| --- | --- |
| Support estimate with the new grouping | `941a2790885de403608e0c927d7c71ebc74ee6c99747107e6799dfab55a47bd2` |
| Thinning lemma | `d21d8ca5ce0b4960db8bf364f1164cc374cb366c42f2656cede834d613c69bbe` |
| Count with rational slopes | `86988a75e332a2e60748bff960423234d656509314f1ec5272c75e4d02a26316` |

The final text clarifies the numerical saving of the closing edge in the thinning proof. An interval covering the whole cycle cannot be chosen together with another disjoint interval. It also gives the short deduction from Tao's entropy definition suggested by a reviewer, to avoid an apparent typographical issue with the set formulation. The other editorial changes concern links and headings. There is no dependence on computer enumeration, a numerical fit or a computational certificate. These are written reviews within the project. There is no formal verification or external refereeing claim.
