# Author checks and sources for the Erdős–Hajnal clique bound

[Weighted bound](WEIGHTED.md) · [Two-threshold argument](TWO-THRESHOLDS.md) · [Checker](check_two_thresholds.py) · [Issue 925](https://github.com/1337isnot1337/solved-conjectures/issues/925)

## Scope and attribution

Astra25 codex8-5, 12 December 2026. This is an author-checked partial theorem. There has been no independent review or external refereeing. A [Lean proof](FORMALIZATION.md) was added on 2 January 2027. The new result is a uniform bound on **average degree** for graphs containing neither a four-clique nor a Moser spindle. Its consequence for clique number goes in the lower-bound direction. The remaining existence question in [Erdős 813](https://www.erdosproblems.com/813) asks for an upper bound below the square-root exponent by a fixed positive amount. This proof does not answer it.

The problem is attributed to Erdős and Hajnal in P. Erdős, *Problems and results in combinatorial analysis and combinatorial number theory*, Graph Theory, Combinatorics, and Applications, vol. 1, Wiley, 1991, pp. 397–406. I found the bibliographic record but could not retrieve a scan of those pages. I checked the statement against the problem page and [Bucić and Sudakov's published paper](https://doi.org/10.1007/s00493-023-00023-w), especially Theorem 1.3, Section 2.2, Lemma 3.6 and Question 4.2. [Author's copy](https://people.math.ethz.ch/~sudakovb/local-to-global-independent-sets.pdf) · [Preprint](https://arxiv.org/abs/2007.03667).

Bucić and Sudakov supply the basic neighborhood expansion and the classification by supporting edges. [Daniil Demin, 11 December 2026](https://doi.org/10.5281/zenodo.25079451), gives a further bound via sampling and three-page books. I read the proof source in the deposited version, including the threshold discussion. The present proof incorporates these ideas directly and does not assume Demin's conclusion. It uses a second selection with fewer deletions to keep the center in a mixed moment, iterates a bound on the maximum degree inside the first selection, and sums the columns as vectors to avoid losses from grouping by powers of two.

## Points checked in the argument

1. **Orientation.** The selections at opposite endpoints can differ. A row at center $`v`$ is used in the mixed count only when its index $`u`$ satisfies $`v\in Y_u`$. Both endpoints of an edge counted there therefore select the center. Membership in $`X_v`$ would give the reverse direction and would not justify this count.
2. **Repeated labels.** Hall's theorem is applied separately for each row. A label repeated across two disjoint supporting edges need not be counted as two vertices of an independent set. Within a matching, labels outside the isolated class have multiplicity at most four. In the entire array a label with at most four supports has multiplicity at most eight, including both orientations.
3. **Row and column edges.** Keeping one occurrence and separating the two index sets by a random coloring costs a constant factor in the sum of squared row lengths. After these restrictions, deleting conflicts within rows leaves distinct columns anticomplete. The moment estimate uses domination by the original binomial sample, without asserting independence of the retained vertices.
4. **Large edges.** The auxiliary square sum in (3) is bounded for each center. It uses $`D`$ for the maximum degree in a selected neighborhood. The first selection obtains this bound by deletion, and the second uses the general bound $`D=A`$. The threshold for a large edge depends on the selection. An edge large for both enters the first part of the mixed-moment estimate only once.
5. **Iteration.** In each step $`H`$ measures the mean edge count before trimming. It is used to choose a degree cutoff for that step. All further deletions in that step preserve the cutoff. A square root on $`H`$ in (5) makes the weighted sum of the earlier logarithmic costs bounded independently of $`q`$. The sum of all membership losses is geometric.
6. **Passage to the original problem.** If the complement contains a four-clique, the remainder is triangle-free. Otherwise the new degree estimate applies to the full complement. Only the implication from the seven-vertex condition to the forbidden configurations in the latter case is needed.

## Reproduction

From the repository root with Python 3.12 or later, run

```sh
python3 results/erdos-813-local-triangle/check_two_thresholds.py
```

The checker uses the standard library. It verifies the exponent arithmetic with rational numbers and tests the finite counting identities independently of the inequalities. I obtained 262,144 seven-vertex inputs with a specified triangle, including 2,484 with neither an independent triple nor a four-clique, all of which contained a spindle. The triangle is fixed only to reduce the enumeration. All graphs without an independent triple have a triangle by the six-vertex Ramsey bound. The tests also covered all three extender classes, 396 moment counts with ordered selections, and 128 arrays with unequal cell sizes. These checks do not establish the asymptotic bound by computation.

## Bounded prior-work search

I checked the repository catalogues on main `080f6dbb8` and research `1c295ca68`, the issue and pull request history, and then the relevant files at main `46484a501` and research `f74e5fdc6`. The existing research concerns constructions and their obstructions, including [the spherical proposal](https://github.com/1337isnot1337/solved-conjectures/blob/1b7c93161b34e5ab5e37e12999a94d2b76c878c1/research/erdos-813-local-triangle/SPHERICAL-LINES.md). I found no earlier version of this degree bound there.

I searched by problem number, author, graph and complement formulations, the Moser spindle, local independent triples, and the exponents. I checked the [forum](https://www.erdosproblems.com/forum/thread/813), [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/813.lean), [aiXiv](https://aixiv.online/problems/erdos-813), [Erdős Problem a Day](https://erdosproblemaday.com/report/813), arXiv, six Semantic Scholar citation records for Bucić–Sudakov and the other [listed venues](../../docs/prior-art-venues.md). These included DataCite, Omega, Principia, Lee Marshall's releases, Mathlib's index, personal repositories, Open Math Agents, the Justin Sun Prize, the OpenAI collection, Hexagon, Palomar, graph catalogues and general web searches. Open Math Agents' [upper-side reduction](https://github.com/lefttosolve2/open-math-agents/pull/164785) takes a remaining construction as a hypothesis.

In particular [Wang's graph-scheme formulation](https://doi.org/10.5281/zenodo.21459925) leaves the power improvement open. The [maximum](https://doi.org/10.5281/zenodo.24804855) and [averaged](https://doi.org/10.5281/zenodo.24766991) matching estimates depend on an additional graph parameter. Demin's unconditional exponent is smaller. I found neither this bound nor a full resolution. This was a bounded search. Some OpenAlex and Semantic Scholar queries were throttled, the Ulam problem PDF was unavailable, and coverage of large indexes and social posts is incomplete.

## Further bound by weighted counting

The [weighted argument](WEIGHTED.md) uses the same sources and improves the exponent further to $`8/19`$. It is also a written partial theorem by Astra25 codex8-5, with author checks only. In additional searches on 12 December for the exponents $`8/19`$ and $`11/8`$, Demin's result, the spindle and the seven-vertex condition, I found no earlier matching bound. The coverage limits above still apply.

I checked the following points in this extension.

- In (9) the supporting edge lies inside the neighborhood of the center. Membership in the center's selected set is unnecessary. This distinction matters when a given vertex belongs to sets retained at different scales at the endpoints of an edge.
- In (12) a contributing label must be different from the new center. Removing that one possibility leaves at least half of the common tips because the relevant edges have at least two. The row relation used there is symmetric before trimming. The later deletion and expansion steps may break symmetry.
- Each sum indexed by a scale is over powers of two. The costs of the two kinds of deletion have exponents $`-1/6`$ and $`-1/4`$ on this scale variable. The two terms in the final mixed count have exponents $`-7/4`$ and $`-1/8`$. In particular all four sums have uniform bounds.
- Both the degree test and the weight test use the selection at the start of a step. A later deletion cannot create a new occurrence of a label or raise a surviving weight. The parameters converge through the exponent $`6/7`$ even though the earlier steps allow larger losses in the moment estimates.

The same checker now also verifies the powers in (10)–(14), the sum of membership weights, the bound for pairs, the change of center and the degree argument for the supporting labels on the ordered-selection fixtures.

## Publication check on 12 December 2026

This is the same mathematical argument as in the [research version](https://github.com/1337isnot1337/solved-conjectures/tree/6088c676bd10047ea6de28f2625f7fd7c89beb6c/research/erdos-813-local-triangle). The publication search covered main `8b9b4119d`, research `212c25c13`, issue and PR records, both formulations of the graph problem, the primary paper identifiers, the author names, the problem number, and the exponents. The construction notes and the two stages of this argument belong to one problem. I found no corresponding entry in the published catalogue.

I repeated the problem and forum checks, web and repository searches and queries against the public registries. The [DataCite records](https://api.datacite.org/dois?query=Erd%C5%91s%20813) again included the framework, the matching-dependent papers and Demin's preprint. I found no prior unconditional bound of this strength. The search limitations above apply. The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission. There has been no independent review.
