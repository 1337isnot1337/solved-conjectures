# Review of the two answers to Erdős #611

[First question](LINEAR-TRANSVERSALS.md) · [Probability lemma](PIN-PROBABILITY.md) ·
[Forest input](PHASE-SEED.md) · [Second question](THRESHOLD.md) ·
[Checks](check_linear_transversals.py) ·
[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/830)

**Verification status, 11 December 2026.** Written proofs with
author-side review and small computational tests. There has been
no independent mathematical review, external refereeing or Lean
verification of the two new arguments. Previous independent reviews
of earlier partial bounds do not cover these results.

## Statements and conventions

The [Erdős problem page](https://www.erdosproblems.com/611) attributes
the two questions to [Erdős, Gallai and Tuza, 1992, Problem 2](https://doi.org/10.1016/0012-365X(92)90681-5).
In this table $q$ denotes the least size of a maximal clique and
$T$ the smallest size of a set meeting all maximal cliques. Complements
preserve inclusion, so these are $i$ and $\tau$ of the complement
in the proofs. In each row $0<c<1$ is fixed and $n$ is sufficiently
large depending on it.

| Question | Answer |
|---|---|
| Does $q\ge cn$ force $T=o_c(n)$? | No. There are examples at every large order with $q\ge cn$ and $T\ge\delta_c n$ for some $\delta_c>0$. |
| What is the order of the least $k_c(n)$ such that $q\ge k_c(n)$ forces $T<(1-c)n$? | $\Theta_c(n)$. There are examples with $q\ge\epsilon_c n$ and $T>(1-c)n$ for some $\epsilon_c>0$. |

The examples in the two rows can be different. The strict inequality
in the second row is retained even after rounding and padding.
The question asks for an estimate. The
[formal-conjectures statement, parts i and ii](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/611.lean)
also uses order of growth. Neither an asymptotic leading constant nor
existence of a limiting ratio is claimed.

* [Cooper and Hollars, arXiv:2607.15486v1, p. 2](https://arxiv.org/pdf/2607.15486v1#page=2)
  state the first question as the 1991 Bollobás–Erdős–Tuza conjecture.
  The first construction refutes both their Conjecture 1.1 and their
  stronger [Conjecture 7.2](https://arxiv.org/html/2607.15486v1#S7.SS2),
  since every maximal independent set in the example is large.
  Their Conjecture 1.2 concerns **maximum** sets. We have no conclusion
  for it.
* [Tuza, 2001, Problem 78](https://www.brics.dk/LS/01/1/BRICS-LS-01-1.pdf#page=37)
  asks in particular if a sublinear threshold can force a saving of
  any fixed positive fraction in the transversal. The second result
  rules this out, even with a non-strict upper bound. Section 16 there
  ignores isolated vertices. All our maximal cliques have at least two
  vertices. We found the reference via
  [Andrei, Corollary 4](https://github.com/IulianRobert94/erdos611-clique-transversal/blob/2402980520128d898350793c5f72aad9d25d52e6/clique-transversal-kc.tex).
* Both bounds proposed in [21ybv, Question 11.1](https://zenodo.org/records/24820859/files/erdos611_progress.pdf#page=36)
  are false, as already shown by our [intermediate construction](TWO-MEASURES.md).
  The second theorem here settles the growth-rate alternative of
  Question 11.3 in that preprint, leaving its limit question open.

## Dependence on previous work

The starting point is [21ybv, *Hitting all large maximal cliques*](https://doi.org/10.5281/zenodo.24820859),
created 4 December 2026, and its
[public proof files](https://github.com/21ybv/erdos-clique-transversals/tree/50f9ec5c3e6e93190800a8d1a999897003d31e40/proofs/611).
This AI-assisted preprint gives an $\Omega_c(n/\log n)$
lower bound in the first question, an $\Omega_c(\sqrt{n/\log n})$
lower bound in the second, and a negative answer to a 3-uniform
hypergraph analogue of the first question.

* The slot lists, ancestor repair and doubling idea in the
  [forest lemma](PHASE-SEED.md) come from the constructions leading to
  Theorem 5.11 there. Our input uses many colors and gives an
  exponentially small upper bound on the probability of a transversal
  at fixed pin density.
* Section 10 of that preprint selects between different graphs with
  hyperedges. To do the selection in an ordinary graph we use a grid
  adapted from [Fischer, Lehman, Newman, Raskhodnikova, Rubinfeld and Samorodnitsky, Theorem 16](https://people.csail.mit.edu/ronitt/papers/genmon.pdf#page=6).
  The grid allows a part of one block to be shared with blocks in other
  placements while keeping each placement induced. The extra conflicts
  control independent sets that use several placements at once.
* The word tuples, agreement estimate and cyclic shift are adapted
  from [21ybv, Theorem 9.3(b)](https://zenodo.org/records/24820859/files/erdos611_progress.pdf#page=32).
  The input there is a collection of disjoint copies of a graph. Here
  the copies overlap across placements. The two probability estimates
  allow the multiplicities to fit. We color all choices and control
  arbitrary partial selections in each color to keep the output
  multipartite and the minimum fraction close to one.
* Independently permuting roles at incidences also occurs in Section 3
  of the preprint. In our [amplification](THRESHOLD.md) the incidence
  structure has fixed size, each edge carries an entire graph from
  the first construction after padding and replication, and the absence
  of Berge triangles transfers maximality.

The proofs give all construction details, including the finite
hypergraph existence argument. No computational result or unproved
hypothesis in the cited papers is required.

## Review of the main risks

1. **Two uses of the forest.** At a level the robust matching bound
   has base at most a constant times $b^{-11}(j+1)^{-16}$. Damage
   probabilities use disjoint guard vertices even at nodes sharing
   slot labels. Each kept ancestor has an unavailable child, so the
   demand is within the matching bound. Root failure is estimated
   separately. At the index scale the argument uses the original
   graph, before taking copies. A transversal of size $d$ would be
   contained in independent $p$-pins with probability $p^d$. This is
   why a probability upper bound gives the required deterministic
   lower bound there.
2. **Induced placements.** The guard address records the starting bin.
   In a different placement an edge's endpoints have sums too close
   to occupy two distinct required bins. For an extra conflict between
   guards of different placements, check both of those placements at
   the common leaf position and every third placement. Two uses of
   the same physical guard are allowed. The permutation of leaves
   preserves each color separately, so one guard color across many
   placements still affects just one color of leaves.
3. **Partial color selections.** In the inner construction only one
   placement can contain selected private names if two colors occur.
   At a designated leaf index the relevant names within that placement
   form a clique. Repeated colors on different selected names cannot
   be charged to unrelated index sets. The names selected in multiple
   colors project to one independent set of the index graph. At the
   outer step a side with many different selected names uses only
   one color, regardless of how far apart its words are. Distance
   comparisons are used only between sides carrying multiple colors.
4. **Order of random choices.** The inner argument first bounds
   concentration within a placement for independent physical pins.
   Heavy positions across placements need no independence. Given
   all the physical pins, the remaining randomness comes from separate
   permutations. A bad event defined using a local graph then uses
   only its own permutations. Averaging fixes the inner graph. In
   the outer argument one fixes an arbitrary physical pin set first
   and takes the union bound before fixing the permutations. The
   construction never resamples a pin because a vertex was reused.
5. **Exponents and budgets.** At the inner scale, writing $v=\log\log X$,
   the number of placements beats $(\log X)^{12}$, while the logarithm
   of the block count is $O_b(v^3)$. The loss of a twelfth power on
   the block indices thus costs at most $O_b(v^{36})$. At the outer
   scale $t/v^{36}$ diverges while $t\ell^r=X^{o(1)}$. These are
   separate requirements. All constants, including the final pin
   fraction, are fixed before taking the order large.
6. **Global maximality.** In each avoiding set the chosen names are
   taken in all colors. A name thus sees every copy of an intended
   neighbor. In the threshold graph every pair of parts occurs in
   at most one hyperedge. Two used fibres force the support onto that
   edge, and the two halves of the copies guarantee two used fibres.
   For the lower bound on the minimum size, a set confined to one
   fibre can be maximal only if it takes the whole fibre.

## Prior-resolution check on 11 December 2026

I repeated the [earlier search](PHASE-AUDIT.md#bounded-prior-resolution-search-on-11-december-2026)
for the full little-oh and threshold questions. Terms included the
authors, source numbers and titles, all and large maximal cliques,
independent domination, $c$-hollow graphs, clique-transversal threshold,
hitting maximal independent sets, #611, Problem 78 and the recent
lower bounds. I checked the following.

* The [problem page](https://www.erdosproblems.com/611),
  [forum](https://www.erdosproblems.com/forum/thread/611),
  [proof claims](https://www.erdosproblems.com/forum/thread/611/proof-claims),
  the UCSD graph problem list, the Cooper–Hollars source and version
  record, Tuza's problem collection, author and preprint searches,
  the December preprint and its version and proof records.
* DataCite, including Zenodo, figshare, ResearchGate and Valency,
  arXiv, Crossref, OpenAlex and Semantic Scholar. The Semantic Scholar
  refresh returned 74 citing records for the 1992 paper and one for
  Cooper–Hollars. I screened the titles and available abstracts.
  The latter record, [Bai, Chang and Yan](https://arxiv.org/abs/2608.18963),
  concerned maximum sets and was withdrawn.
* [Andrei, version 3](https://github.com/IulianRobert94/erdos611-clique-transversal/tree/2402980520128d898350793c5f72aad9d25d52e6),
  gives an $\Omega_c(\sqrt n/\log n)$ bound in the second question.
  [21ybv's 2 December deposit](https://doi.org/10.5281/zenodo.24752051)
  gives $\Omega_c(\sqrt{n/\log n})$.
  [Demin's 10 December deposit](https://doi.org/10.5281/zenodo.25068865)
  gives a deterministic $n^{1-o(1)}$ bound in the first question
  with a sublinear right hand side. The
  [one-vertex threshold](https://github.com/liuhua3251/erdos-611-clique-transversal)
  concerns much larger cliques.
* I compared the project branches, open and closed issues and PRs,
  including #71, #830, #871 and the existing publication PR #1611.
  The earlier recursive and induced-matching bounds have a factor
  tending to zero. The restricted upper bounds have graph-class
  assumptions. The same result directory houses these older results.
* The search included the Omega tracker, its problem files and PRs,
  Principia Math statements and site solutions through commit
  `a1b33719539381f690f2658716ce496d796bd7c9`, Lee Marshall's results
  and releases, formal-conjectures and linked proofs, Mathlib, Open
  Math Agents, personal repositories, the OpenAI manuscript index,
  Palomar, Hexagon, the Justin Sun Prize tracker, other Erdős trackers,
  mathdiscoveries, the graph-theory-AI catalogues, open-problems-catalog,
  count-ex-machina, indexed social and preprint results and Wikipedia's
  solved list. The [integer reformulation](https://github.com/lefttosolve2/open-math-agents/pull/230979)
  required an outstanding hypothesis.

**Correction on 28 December 2026.** The original search missed
[Adam Henriksson’s 8 December deposit](https://zenodo.org/records/24988604).
[Theorem 1 of the companion paper](https://zenodo.org/records/24988604/files/Erdos-611dense-every-density.pdf#page=1)
and [Theorem 2 of the main paper](https://zenodo.org/records/24988604/files/Erdos-611full-linear-transversals.pdf#page=1)
state both conclusions. See the [file dates and comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/second-catalogue-review-20261228.md#clique-transversals).
We have removed this entry from the ranking pending review.

The following limitations apply to the original search.
Some sources were screened only through indexed text, repository trees
or metadata. The older Rényi scan and the proposed Ulam PDF were
inaccessible. Several discovery and citation requests were rate limited,
including the OpenAlex forward lists. These failures are gaps in coverage.

## Reproducible checks

From this directory, with Python 3.10 or newer and assertions enabled,
run

```text
python3 check_phase_construction.py
python3 check_linear_transversals.py
```

The [earlier checker](check_phase_construction.py) reproduced the
[forest and grid checks](PHASE-AUDIT.md#review-and-finite-tests).
The [new checker](check_linear_transversals.py) gave the following
counts.

| Check | Count |
|---|---:|
| Private traces and charged sites | 514 and 216 |
| Inner full-color lifts checked for maximality | 21,840 |
| Word traces and lifted tuples | 1,649 and 100 |
| Local subsets and successful dense-set lifts under the tested condition | 17,408 and 128 |
| Global maximal sets and transfers from a local edge using at least two fibres | 312 and 288 |
| Exact hypergeometric inequalities | 8,990 |

These tests use small local graphs and a loose four-cycle of hyperedges
to exercise the rules. They do not instantiate the asymptotic parameters
or establish the probabilistic existence arguments.
