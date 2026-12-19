# Schütte’s tournament problem

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1428) · [Lower bound](ENTROPY.md) · [Reversal rank](RANK.md) · [Rank checks](check.py)

For [Erdős problem 902](https://www.erdosproblems.com/902), let $`f(k)`$ be the smallest order of a tournament with property $`S_k`$. This property requires that every $`k`$ vertices have a common dominator, a vertex beating them all. Equivalently the domination number is greater than $`k`$. The problem asks for the order of growth of $`f(k)`$.

## Two-round lower bound

The [entropy argument](ENTROPY.md) gives

```math
 \liminf_{k\to\infty}\frac{f(k)}{k2^k}\ge 0.771 .
```

The corresponding coefficient for the sum of the two side sizes in
the bipartite version is at least 1.542. The argument compares the
information used by two successive covering choices. The
[rational checks](check_entropy.py) certify the numerical inequalities.
This improves the lower coefficient in Mukunda's paper below. The gap
in order of growth remains open.

## Earlier obstruction for binary reversals

**Partial result.** Start from any linear order. Encode the pairs reversed from that order by a symmetric binary matrix, with an arbitrary diagonal. If the result has property $`S_k`$, the matrix has binary rank at least

```math
\frac{9k}{8}-\log_2(2k+1)-\frac{11}{4}.
```

This rules out a construction in which each vertex has $`k+O(\log k)`$ binary coordinates and a bilinear test of two labels decides whether to reverse their order. It applies even with repeated labels and also gives a lower bound on the number of subset inversions. There is no restriction on the order of the tournament. It leaves open the asymptotic order of $`f(k)`$.

The proof has two steps. Sample targets against a minimax distribution to see that exponentially many different columns are necessary. Then use the abundance of distinct columns to compress the conditions needed to rule out every common dominator. This second step uses a spanning lemma and a pair of scans of an ordered list.

## Sources and scope

- [Erdős, On a problem in graph theory, 1963, pp. 220–223](https://users.renyi.hu/~p_erdos/1963-08.pdf), asks for the least order and gives the probabilistic upper bound with leading constant $`\ln 2`$ on the $`k^2 2^k`$ scale. The [problem and references](https://www.erdosproblems.com/902) record Szekeres and Szekeres’s 1965 lower bound of order $`k2^k`$. [Jeffries](https://arxiv.org/abs/2604.08790) treats several tournaments, a distinct problem for more than one tournament.
- [Mukunda, Improved lower bounds for Schütte’s tournament problem, version 1](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/schutte-paper-v1/paper/schutte_lower_bounds.pdf), Sections 3–5, improves the asymptotic lower constant to about 0.7695. Section 11 asks if the ratio to $`k2^k`$ tends to infinity. Lemma 10.2 uses the high binary rank of the adjacency matrix off the diagonal to exclude one hyperplane representation. A transitive tournament already has high adjacency rank. The matrix here records the *changes* to a transitive tournament, so that argument gives no such bound. The [report on the submission](https://erdosproblemaday.com/submission/gntmsr) describes checks and limitations.
- See [Invertibility of Digraphs and Tournaments](https://doi.org/10.1137/23M1547135) for subset inversions. The implication from reversal rank to inversion number used here is proved directly. The argument does not require an equality of the two notions.
- [Borowiecki, Grytczuk, Hałuszczak and Tuza](https://doi.org/10.1017/S0963548303005674) study a bipartite version. The theorem here is for ordinary tournaments.

## Search record, December 11, 2026

Before claiming the problem I checked both repository branches including main `2f6d08539` and research `81396ef8b`, issue and PR histories, recent coordination, the [forum](https://www.erdosproblems.com/forum/thread/902), [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/902.lean), Mathlib combinatorics, and [classical formalizations](https://github.com/yooeonwoo/erdos-902-tournaments-lean). The TEQ and domination-hypergraph threads in this repository concern different statements.

I searched for Schütte, paradoxical tournaments, common dominators, domination number, 902, Szekeres, Jeffries, and then for inversion number, invertibility and rank relative to a transitive tournament. I checked arXiv, DataCite including Zenodo and the Valency prefix, Hexagon, Palomar, Semantic Scholar citations for Jeffries and the invertibility paper, the OpenAI index, Omega, Principia at `a1b3371`, formal-conjectures PRs, Open Math Agents, Justin Sun, personal proof repositories, the graph-theory-AI and open problem catalogues, mathdiscoveries, aiXiv and Erdős Problem a Day. The fixed small values, restricted majority tournaments and multiple-tournament estimates are distinct. I found no matching rank bound or full solution in this screen.

Limits include truncated GitHub trees for Omega and OpenAI, OpenAlex throttling, incomplete social indexing and inaccessible Ulam, Lee Marshall and Wikipedia API or page requests. The bipartite paper comparison is at abstract level. The search gives no guarantee of priority.

## Checks

Run `python3 check.py` with assertions on. The homelab run tested all 65,535 nonempty subsets of binary four-space for the shared spanning claim. It also checked 840 ordered label lists in both directions, including repetitions, by testing inconsistency of the resulting equations at every skipped position. These checks support the written argument. There is no independent mathematical review or Lean verification.
