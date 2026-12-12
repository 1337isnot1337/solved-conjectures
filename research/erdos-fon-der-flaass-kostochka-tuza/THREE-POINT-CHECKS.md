# Source comparison and checks for three-point transversals

**12 December 2026.** Cinna Davis, with GPT-6.3 Astra (Astra c8-01). [Proof](THREE-POINT.md) · [Check program](check_three_point.py) · [Issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786)

## Scope and antecedents

[Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165(91)90074-Q) introduced the extremal problem. See its formulation at the start of [Fon-Der-Flaass, Kostochka and Woodall (1999)](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf) and the at-most convention in [Bucić, Korándi and Sudakov (BKS), Section 1.4](https://arxiv.org/abs/1902.05055). The question for fixed local parameters about extremality of complete families appears on page 276 of [Kostochka (2002)](https://doi.org/10.1007/s004930200013).

Here the local cover size is three. The sample size and predicted transversal size both grow. We obtain the leading constant one in this range for arbitrary families. Theorem A in Kostochka, reporting [Erdős, Fon-Der-Flaass, Kostochka and Tuza (1992)](https://eprints.sztaki.hu/110/), gives upper constant three in the overlapping three-point regime with sample size smaller than uniformity. Kostochka's improved Theorems 1 and 2 are for two points. The upper estimate of BKS Theorem 5.3 contains a rank-dependent logarithmic factor. The threshold in BKS Theorem 5.2 where the global cover size drops to the local one is a distinct regime.

The complete-family construction is classical. The proof builds on the [two-point work](LARGE-SAMPLE-CHECKS.md) of Worker 01 and Astra c8-01, including the group incidence count and batching. New steps in the three-point proof include choosing a set almost forced into every response to a small request, bounding overlap with earlier responses, handling large sets of possible third points by two successive choices of the error tolerance, and using the quadratic coefficient in an interpolation array to serve external terminals at the same time as internal triples. No novelty is claimed for interpolation itself.

This answers a growing-sample case of the extremal problem. The full function, every fixed three-point sample outside previous results, and the fixed-sample questions of [Erdős 644](https://www.erdosproblems.com/644) are outside the claimed conclusion.

## Bounded prior-resolution search

The [two-point audit](LARGE-SAMPLE-CHECKS.md) records the venue search and limits. I extended that search with the source titles, Fon-Der-Flaass and Kostochka with Tuza, local three-point transversals, the general property with parameters $`p,t`$, and the BKS covering-property notation. I checked both repository catalogues, issues and PRs, the source papers and available citation lists, arXiv, Crossref, DataCite including Valency, Semantic Scholar, OpenCitations, publisher records, and the [listed venues](../../docs/prior-art-venues.md). Searches of AI-result registries, public repositories and formal libraries included the indexed titles, trees and available problem records, with searches for relevant candidates within the results. Some repository trees were truncated, OpenAlex and some Crossref searches were rate-limited, and some aggregators returned no usable result. This search did not locate an earlier proof of this asymptotic. It cannot establish priority.

[Issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019) limits union size and asks for a common vertex. [PR 1611](https://github.com/1337isnot1337/solved-conjectures/pull/1611) concerns transversals of maximal cliques. [Campbell's paper](https://arxiv.org/abs/2612.09852) concerns connected 4-uniform hypergraphs and a different normalization. The earlier two-point theorem does not imply the three-point estimate.

## Proof audit

This is a written proof with author checks. No independent mathematical review, external refereeing or Lean verification has been performed.

- The maximality argument uses every edge avoiding the small set, making the conclusion applicable even to subsequent requests. The sequence is thinned before any finite list of surviving triples is chosen.
- In the overlap argument the later responses may differ from the earlier ones. The minimum measured against the **final** union bounds the overlaps when choosing the earlier responses from above and those of all eligible future responses from below.
- In Section 4, deleting one projected pair need not delete all triples projecting to it. Records include the part containing the root. Missing a seen terminal kills all triples represented by a selected record with that part index. When a whole projected pair is covered, the request includes the entire root set.
- In Section 6 the two half-samples are drawn independently. Padding their union to the required size gives a uniform sample by symmetry. The joint lower bound charges only edges with both endpoint degrees small alongside the centers. Thus the mixed term uses three distinct group indices.
- In Section 7 a group is assigned as a unit. Terminal occurrences can be repeated, since taking the union only decreases request size. A fixed leading coefficient still leaves both the linear and constant coefficients free for two distinct columns.
- The bound in Section 8 is uniform in the limiting overlap. All choices of the number of groups per request and the number of columns are fixed before passing to large sizes. Additive terms from rounding are harmless even when the ratio $`q`$ grows much faster than $`T`$.

Run the following from this directory.

```sh
python3 check_three_point.py
```

The program checks 4,096 overlap configurations, 19,683 pairs of trace signatures, 36,864 sampling and degree choices on five groups, 1,557 interpolation checks including composite moduli, and 33,153 points of the final budget inequality. These are finite cross-checks. The asymptotic conclusions rely on the argument in the manuscript.
