# Scope, sources and checks for large transversals via induced matchings

[Proof](TWO-MEASURES.md) · [Input lemma](PHASE-SEED.md) ·
[Finite checks](check_phase_construction.py) ·
[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/830)

## Which question is answered?

[21ybv, *Hitting all large maximal cliques*, Question 11.1, p. 36](https://zenodo.org/records/24820859/files/erdos611_progress.pdf#page=36)
asks two universal questions. Both estimates fail.

| Proposed upper bound | Range of counterexamples here |
|---|---|
| $O_c(n/\log n)$ vertices meeting the maximal independent sets of size at least $cn$ in an arbitrary graph | Every fixed $0<c<1$ |
| $O_c(n/\log n)$ vertices meeting all maximal independent sets if every such set has size at least $cn$ | Every fixed $0<c<1$ |

The same examples refute both estimates. The minimum size is
$(1-o(1))n$, and the conclusion is uniform over every sufficiently large
order. The extra conflicts between different guard colors are needed
for the argument when no selector is present.

[The deposit](https://doi.org/10.5281/zenodo.24820859) was created on
4 December 2026. I checked the PDF, the version endpoint and the
[associated ledger](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/LEDGER.md).
The authors report using AI systems and say the work has not undergone peer review.
Its Theorem 5.11 gives the lower bound $\Omega_c(n/\log n)$, and Theorem 7.1
gives that order as an upper bound for the strong problem with an induced
biclique forbidden. The graphs in our result have no such exclusion.

The original [Erdős problem](https://www.erdosproblems.com/611) concerns
a little-oh upper bound. The first question is equivalent by complementation
to [Cooper and Hollars, arXiv:2607.15486v1, Conjecture 1.1](https://arxiv.org/pdf/2607.15486v1#page=2).
See also [Erdős, Gallai and Tuza, Problem 2](https://doi.org/10.1016/0012-365X(92)90681-5).
The strong little-oh form is [Cooper and Hollars, Conjecture 7.2](https://arxiv.org/html/2607.15486v1#S7.SS2).
The later [linear construction](LINEAR-TRANSVERSALS.md) refutes these little-oh assertions. The proof concerns
**maximal** sets, with maximality by inclusion. It makes no claim for
sets restricted to **maximum** cardinality.

## Dependence on previous work

* The forest, conflict slots, robust lists and ancestor repair in the input
  lemma use [21ybv's single-pool construction](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/proofs/611/A2_Q1_lower_tree_banks/GLOBAL_TREE_GUARDS.md).
  See also Lemmas 5.12 and 5.13 in the deposited paper. The argument that
  two missing copies force a common ancestor guard adapts the double in
  [the shared-pool construction](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/proofs/611/A2_Q1_lower_tree_banks/SHARED_TREE_BANKS.md).
  The multipartite version concentrates almost all vertices in one independent
  part. The separate probability estimate is uniform in the number of levels.
* The random phases are motivated by Theorem 1.9 and Section 10 of the same
  preprint. In that construction one guard switches on the edges of one
  graph using triples. The graph proof here needs edges that can be installed
  simultaneously, so it cannot use that switch. The [two-label reduction](https://github.com/21ybv/erdos-clique-transversals/blob/50f9ec5c3e6e93190800a8d1a999897003d31e40/proofs/611/A9_reductions/TWO_LABEL_NORMAL_FORM.md)
  was useful for thinking about how to discard spoiled blocks.
* [Fischer, Lehman, Newman, Raskhodnikova, Rubinfeld and Samorodnitsky, Theorem 16, §6](https://people.csail.mit.edu/ronitt/papers/genmon.pdf#page=6)
  place induced matchings in a grid by separating coordinate sums for sets
  with small intersections. We use cyclic sums, unequal bin populations across
  the parts, and a separate address for the starting bin. This allows most
  of the large parts to be used in each placement while separating all
  cross-part edges. No bound on induced matchings is assumed.
* The recursion operates on the **indices** of whole blocks. A maximal set
  on these indices supplies the blocks to retain, independently of which
  permutations make those blocks usable. The two distributions and the
  depth bound are what permit iteration with loss depending on $`\log^* n`$.

## Bounded prior-resolution search on 11 December 2026

I checked the source numbering, both formulations, the forum and proof-claim
pages for #611, the title and DOI of the December preprint, the authors,
the phrases *clique transversal*, *maximal independent set transversal*
and *c-hollow*, and the proposed logarithmic rate. The searches included
the complement formulation, large sets, induced matchings and later work
on independent domination. I checked the results and research trees,
open and closed project issues and pull requests, including #71, #830
and #871, and current coordination. The existing recursive lower bound
and the later restricted upper bounds in this package concern the same
broad problem.

* The DataCite searches included Zenodo, figshare, ResearchGate and Valency
  records. [Demin's December deposit](https://doi.org/10.5281/zenodo.25068865)
  gives a lower bound with a loss exponential in
  $\sqrt{\log n\log\log n}$. The [other 21ybv deposit](https://doi.org/10.5281/zenodo.24752051)
  and [Andrei's work](https://github.com/IulianRobert94/erdos611-clique-transversal)
  address the threshold in the second question of #611. The
  [Bai–Chang–Yan manuscript](https://arxiv.org/abs/2608.18963) concerned
  maximum sets and was withdrawn in v2. No claim here relies on it.
* I screened arXiv and discovery records, author pages, Crossref, OpenAlex,
  Semantic Scholar, Omega issues, PRs and problem records, Principia Math
  problem files and site solutions, Lee Marshall's releases and result
  folders, Mathlib, formal-conjectures and personal repositories. The
  [threshold results](https://github.com/liuhua3251/erdos-611-clique-transversal)
  and the formal-conjectures links about the sharp one-vertex regime
  concern almost spanning cliques. [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/230979)
  included a reformulation using integer parameters with an outstanding
  hypothesis.
* I also checked the OpenAI manuscript index, Palomar, Hexagon, the Justin
  Sun Prize tracker, mathdiscoveries, the graph-theory-AI catalogues,
  open-problems-catalog, count-ex-machina, the other Erdős trackers,
  indexed social mentions and the solved-problems list on Wikipedia.

**Correction, 28 December.** This search missed the [8 December papers](https://zenodo.org/records/24988604)
claiming both conclusions. See the [statement comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/second-catalogue-review-20261228.md#clique-transversals).

The main claims were
checked against the source PDFs above. Some sources could be screened
only by metadata, repository trees or indexed results. The older Rényi
scan was inaccessible. OpenAlex listed no citations for the December
deposit and one for Cooper–Hollars, but the forward-list requests were
rate limited. At this stage Semantic Scholar did not yield a usable
citation list. See the [later review](LINEAR-REVIEW.md) for the successful
citation search. An inaccessible source is no evidence of absence.

## Review and finite tests

Author-side mathematical review only. There has been no independent
mathematical review or Lean verification of this argument. The checks
below concern the written proof and finite models. Particular points of
the review follow.

* The old guard graph has all ancestor conflicts, including between
  different guards above a given leaf. The lift keeps different indices
  across a guard conflict and equal indices across a guard-leaf edge.
  Reversing either convention would break the counting argument.
* The last tree level is controlled separately. Its union bound uses
  an **upper** bound on the number of roots. The minimum number of roots
  is used for the list estimates.
* Separation is required between any two different parts, not just
  between a large part and a small one. The circular separation of the
  small-part bins checks this. The extra address in the grid prevents
  collisions within a placement. The second separation checks two different
  placements using the same grid point against a third placement, and against
  each of those first two. It justifies the additional edges. The permutations
  preserve each leaf color separately, so guards of one color acting on a
  common grid point cannot between them cover more than one color of leaves.
* The permutations are independent before choosing the physical graph.
  For any one fixed pin set, the membership of every physical vertex
  in it is already fixed. The union bound ranges over all such sets
  before fixing the permutations. It would be invalid to treat the same
  vertex as independently pinned in different placements.
* The smaller graph is asked to avoid both the bad block indices and
  the entirely pinned cliques. Partial choices of its vertices also leave
  enough live blocks, by extension in the smaller graph. Replacing the
  selected indices by an arbitrary maximal extension is used only for
  the size estimate.
* Two successive steps reduce the order to at most its logarithm. The
  same $b$ is kept throughout the recursion. The selector clique at each
  step needs only one kind of vertex per placement. Its size does not
  depend on the number of maximal independent sets inside a placement.

Run from this directory with Python 3.10 or newer.

```text
python3 check_phase_construction.py
```

The script enumerated 932 maximal sets in small lifted forests and checked
56 lifts and 3,241 pin queries. It checked 836 bin placements, 35,844 cases
for the first separation, 3,444 residues for the second, three subset-tail
inequalities, six physical placements and 36 maximal guard traces at grid
points. On overlapping examples with all eight graphs on three controlling
sites it verified 17,580 successful transfers. It enumerated 362,016 final
maximal sets, including 333,696 without a selector, and checked the leaf
lower bound in both cases. The parameters are deliberately small to test
the individual mechanisms. The tail estimates and asymptotic recursion use
the proof, without any extrapolation from these runs.
